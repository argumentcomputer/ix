import IxCC.Cfg.Rc.Proof.Array.BasicHelpers
import IxCC.Rt.Rc.Array.Proof.FreeLeaf

/-! # Certified RC Array Action Steps (`IxCC.Cfg.Rc.Proof.Array.BasicActions`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 2: Unified `inc`, `dec`, `dropSlot`, and Rejected `reset` / `reuse` -/

/-- Execute `marker _ dummy (.inc x 1)` under `LowerRaw`:
* when `(arrLayoutOf F).varWidth source.fn x = none`, runs `incrementWrapper` → `Procs.inc`;
* when `(arrLayoutOf F).varWidth source.fn x = some sw`, runs the elided `.bind dummy (.fir (.arg (.lit (.nat 0))))`
  in 0 clock steps with zero heap or memory change! -/
theorem arr_inc_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.inc x 1) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value) (permission : CanDup H value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' cost after,
      after.dsts = [] ∧
      Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (fun k => external k + refsIn k [value])
        context base bump limit slots lists ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  by_cases helide : ((arrLayoutOf F).varWidth source.fn x).isSome = true ∨
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = true
  · -- Raw scalar or guaranteed-immediate register: `inc` marker elided to `.bind dummy (.lit 0)`!
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases helide with hsome | himm
      · obtain ⟨sw, hwx⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨_, _, hraw⟩ := raws.word frameLookup hwx
        obtain ⟨n, rfl, _, _⟩ := RawValW.lit hraw
        intro l h; cases h
      · exact himmNoLoc himm
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.inc x 1)) uniqSets = .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
      arrConsume_inc_elided P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true helide
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg (.lit (.nat 0)))) = .ok (.lit (.nat 0), H) := rfl
    rcases CursorRaw.step_arg
        (source := { source with rest := .bind dummy (.fir (.arg (.lit (.nat 0)))) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt heff hfit0
        mem context callers with
      ⟨_, ⟨after, hafterRun, hstar, hcurAfter, hWafter, hRafter⟩ | hfail⟩
    · have hWres : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          bound source.env after.env :=
        ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
      have hincEq : Own.Rc.inc H value 1 = some H := by
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => rfl
      have hextEq : (fun k => external k + refsIn k [value]) = external := by
        funext k
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      refine .inl ⟨H, mem, 0, after, hafterRun, hincEq, ready.congr_external hextEq.symm,
        ArrKindsPreserved.refl H addresses mem, LiveBack.refl H,
        by rw [hinit, arr_state_eq (mem := mem) (context := context) (callers := callers) hafterRun]; exact hstar,
        ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
        hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
        arrConsumed_nonCmp_done sourceLookup cursor head hcons (fun _ _ h => by cases h) source.env⟩
    · exact .inr (by rw [hinit]; exact hfail)
  · have hwx : (arrLayoutOf F).varWidth source.fn x = none := by
      cases h : (arrLayoutOf F).varWidth source.fn x with
      | none => rfl
      | some w => exact absurd (.inl (by simp [h])) helide
    have hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert
        (((arrLayoutOf F).cert.fn source.fn).var x) = false := by
      cases h : ArrayNative.isImmShape P (arrLayoutOf F).cert
          (((arrLayoutOf F).cert.fn source.fn).var x) with
      | false => rfl
      | true => exact absurd (.inr h) helide
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.inc x 1)) uniqSets =
        .ok (.bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
      arrConsume_inc_tagged P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hwx hnotImm
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have habi := arrRawTablesOf_inc_abi F P pairs
    have hvs : Own.evalArgs source.env [.var x, .lit (.nat 1)] = some [value, .lit (.nat 1)] := by
      simp [Own.evalArgs, Own.evalArg, frameLookup]
    have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths P.base.size 0)
        [value, .lit (.nat 1)] := by
      rw [habi.1]; exact .cons trivial (.cons trivial (.nil []))
    rcases CursorRaw.step_call
        (source := { source with rest := .bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)])) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
        mem context callers with
      ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | hfail
    · cases hslots with
      | cons hslot0 hslots1 =>
        cases hslots1 with
        | cons hslot1 hslots2 =>
          cases hslots2
          rename_i word w1
          have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
          have hlen := arr_source_stage_len P sourceFn
          have hwrap : lp.funcs[(layoutOf P).incWrapper]? = some (incrementWrapper (layoutOf P).incProc) :=
            arrRaw_inc_wrapper hlen main ll
          have hproc : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc :=
            arrRaw_inc_proc hlen main ll
          have hwrapId : (layoutOf P).incWrapper = P.base.size := rfl
          rw [hwrapId] at hwrap
          let wEnv : Lir.Env := (({} : Lir.Env).insert 0 word).insert 1 w1
          have henterWrap : Lir.enter lp P.base.size [word, w1] =
              some { fn := P.base.size, label := 0, pos := 0, env := wEnv } := by
            simp [Lir.enter, hwrap, incrementWrapper, Lir.bindParams, wEnv]
          have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
              .next
                { mem, ctx := context,
                  stack := { fn := P.base.size, label := 0, pos := 0, env := wEnv } ::
                    { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
                true :=
            Lir.step_call (mem := mem) (ctx := context) (rest := callers)
              hfnObj hblk hppos hstmt hevalArgs henterWrap
          have henterProc : Lir.enter lp (layoutOf P).incProc [word] =
              some { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } := by
            simp [Lir.enter, hproc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv]
          have hw0 : wEnv[0]? = some word := by
            show ((({} : Lir.Env).insert 0 word).insert 1 w1)[0]? = some word
            rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_self]
          have hcall2 := increment_wrapper_call (p := lp) (mem := mem) (ctx := context)
            (rest := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
            hwrap hw0 henterProc
          rcases ready.inc_or_fails hproc hvw permission with
            ⟨H', mem', hincH, hincStep, hready', _, hret0⟩ | hfailInc
          · have hprocStar := hret0 { fn := P.base.size, label := 0, pos := 1, env := wEnv, dsts := [] }
              ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers) rfl
            have hretWrap := marker_return (p := lp) (g := P.base.size) (callee := (layoutOf P).incProc)
              (dummy := dst) (env := wEnv)
              (caller := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] })
              (rest := callers) (mem := mem') (ctx := context) hwrap rfl rfl
            have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth P.base.size)
                (.lit (.nat 0)) 1 := by
              rw [habi.2]; rfl
            have hW1 : FusedWords addresses
                (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                (Rt.Proof.supOf function) source.env ρl₁ :=
              hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
            have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
              raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
            rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
                hslotRet hfit0 hW1 hR1 with
              ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
            · have hstar : Sem.Star (Lir.semStep lp)
                  { mem, ctx := context, stack := target :: callers } (0 + (1 + 1 + (0 + 0)) + 0)
                  { mem := mem', ctx := context, stack := after :: callers } := by
                rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
                have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
                  (Sem.Star.single (Lir.semStep_next.mpr hcall2))
                have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
                exact (hpreStar.trans (h12.trans h34)).trans hpostStar
              have htag : LiveTagPreserved H' addresses mem mem' :=
                ready.incAll_liveTagPreserved (vs := [value]) (ys := [word])
                  (.cons hvw .nil) (by intro u hu; simp at hu; subst hu; exact permission)
                  (.cons hincStep (.nil mem')) hHok (by simp [Own.Plain.incList, hincH])
              have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
                TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
              have hWres : FusedWords addresses
                  (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                  bound source.env after.env :=
                ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
              refine .inl ⟨H', mem', _, after, hafterRun, hincH, hready', hak,
                LiveBack.of_inc hincH, hstar,
                ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
                hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
                arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
            · refine .inr ?_
              rw [hinit]
              have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
                (Sem.Star.single (Lir.semStep_next.mpr hcall2))
              have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
              exact fails_prefix (hpreStar.trans (h12.trans h34)) hfailPost
          · refine .inr ?_
            rw [hinit]
            have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
              (Sem.Star.single (Lir.semStep_next.mpr hcall2))
            exact reaches_resource_fails (Sem.Reaches.star (hpreStar.trans h12) (hfailInc _ 0))
    · exact .inr (by rw [hinit]; exact hfail)

/-- Execute `marker _ dummy (.dec x)` under `LowerRaw`:
* when `(arrLayoutOf F).varWidth source.fn x = none` and not `isImmShape`, runs `decrementWrapper` → `Gen.decArr`;
* otherwise, runs the elided `.bind dummy (.fir (.arg (.lit (.nat 0))))`
  in 0 clock steps with zero heap or memory change! -/
theorem arr_dec_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    (hkeep : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false →
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = false)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  by_cases helide : ((arrLayoutOf F).varWidth source.fn x).isSome = true ∨
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = true
  · -- Raw scalar or guaranteed-immediate register: `dec` marker elided to `.bind dummy (.lit 0)`!
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases helide with hsome | himm
      · obtain ⟨sw, hwx⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨_, _, hraw⟩ := raws.word frameLookup hwx
        obtain ⟨n, rfl, _, _⟩ := RawValW.lit hraw
        intro l h; cases h
      · exact himmNoLoc himm
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.dec x)) uniqSets = .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
      arrConsume_dec_elided P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true helide
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg (.lit (.nat 0)))) = .ok (.lit (.nat 0), H) := rfl
    rcases CursorRaw.step_arg
        (source := { source with rest := .bind dummy (.fir (.arg (.lit (.nat 0)))) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt heff hfit0
        mem context callers with
      ⟨_, ⟨after, hafterRun, hstar, hcurAfter, hWafter, hRafter⟩ | hfail⟩
    · have hWres : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          bound source.env after.env :=
        ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
      have hdropEq : Own.Rc.dropAll H [value] = some H := by
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [Own.Rc.dropAll, Own.Rc.releaseOne]
      have hextEq : (fun k => external k + refsIn k [value]) = external := by
        funext k
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      refine .inl ⟨H, mem, slots, lists, 0, after, hafterRun,
        hdropEq, ready.congr_external hextEq,
        ArrKindsPreserved.refl H addresses mem, LiveBack.refl H,
        by rw [hinit, arr_state_eq (mem := mem) (context := context) (callers := callers) hafterRun]; exact hstar,
        ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
        hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
        arrConsumed_nonCmp_done sourceLookup cursor head hcons (fun _ _ h => by cases h) source.env⟩
    · exact .inr (by rw [hinit]; exact hfail)
  · have hwx : (arrLayoutOf F).varWidth source.fn x = none := by
      cases h : (arrLayoutOf F).varWidth source.fn x with
      | none => rfl
      | some w => exact absurd (.inl (by simp [h])) helide
    have hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert
        (((arrLayoutOf F).cert.fn source.fn).var x) = false := by
      cases h : ArrayNative.isImmShape P (arrLayoutOf F).cert
          (((arrLayoutOf F).cert.fn source.fn).var x) with
      | false => rfl
      | true => exact absurd (.inr h) helide
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.dec x)) uniqSets =
        .ok (.bind dummy (.fir (.call (P.base.size + 1) [.var x]))) :=
      arrConsume_dec_tagged P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hwx hnotImm
        (hkeep hwx hnotImm)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have habi := arrRawTablesOf_dec_abi F P pairs
    have hvs : Own.evalArgs source.env [.var x] = some [value] := by
      simp [Own.evalArgs, Own.evalArg, frameLookup]
    have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths (P.base.size + 1) 0) [value] := by
      rw [habi.1]; exact .cons trivial (.nil [])
    rcases CursorRaw.step_call
        (source := { source with rest := .bind dummy (.fir (.call (P.base.size + 1) [.var x])) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
        mem context callers with
      ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | hfail
    · cases hslots with
      | cons hslot0 hslots1 =>
        cases hslots1
        rename_i word
        have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
        have hlen := arr_source_stage_len P sourceFn
        have hwrap : lp.funcs[(layoutOf P).decWrapper]? = some (decrementWrapper (layoutOf P).decProc) :=
          arrRaw_dec_wrapper hlen main ll
        have hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
          arrRaw_dec_proc hlen main ll
        have hwrapId : (layoutOf P).decWrapper = P.base.size + 1 := rfl
        rw [hwrapId] at hwrap
        let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
        have henterWrap : Lir.enter lp (P.base.size + 1) [word] =
            some { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } := by
          simp [Lir.enter, hwrap, decrementWrapper, Lir.bindParams, wEnv]
        have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
            .next
              { mem, ctx := context,
                stack := { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } ::
                  { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
              true :=
          Lir.step_call (mem := mem) (ctx := context) (rest := callers)
            hfnObj hblk hppos hstmt hevalArgs henterWrap
        have henterProc : Lir.enter lp (layoutOf P).decProc [word] =
            some { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word } := by
          simp [Lir.enter, hproc, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
        have hw0 : wEnv[0]? = some word := by simp [wEnv]
        have hcall2 := decrement_wrapper_call (p := lp) (mem := mem) (ctx := context)
          (rest := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
          hwrap hw0 henterProc
        obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, htag, hret0⟩ :=
          decArr_release_unified_tags hproc ready hvw
        have hprocStar := hret0 { fn := P.base.size + 1, label := 0, pos := 1, env := wEnv, dsts := [] }
          ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers) rfl
        have hretWrap := marker_return (p := lp) (g := P.base.size + 1) (callee := (layoutOf P).decProc)
          (dummy := dst) (env := wEnv)
          (caller := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] })
          (rest := callers) (mem := mem') (ctx := context) hwrap rfl rfl
        have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth (P.base.size + 1))
            (.lit (.nat 0)) 1 := by
          rw [habi.2]; rfl
        have hW1 : FusedWords addresses
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            (Rt.Proof.supOf function) source.env ρl₁ :=
          hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
        have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
          raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
        rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
            hslotRet hfit0 hW1 hR1 with
          ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
        · have hstar : Sem.Star (Lir.semStep lp)
              { mem, ctx := context, stack := target :: callers } (0 + (1 + 1 + (charges + 0)) + 0)
              { mem := mem', ctx := context, stack := after :: callers } := by
            rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
            have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
              (Sem.Star.single (Lir.semStep_next.mpr hcall2))
            have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
            exact (hpreStar.trans (h12.trans h34)).trans hpostStar
          have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
            TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
          have hWres : FusedWords addresses
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              bound source.env after.env :=
            ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
          refine .inl ⟨H', mem', slots', lists', _, after, hafterRun, hdrop, hready', hak,
            LiveBack.of_dropAll H [value] hdrop, hstar,
            ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
            hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
            arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
        · refine .inr ?_
          rw [hinit]
          have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
            (Sem.Star.single (Lir.semStep_next.mpr hcall2))
          have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
          exact fails_prefix (hpreStar.trans (h12.trans h34)) hfailPost
    · exact .inr (by rw [hinit]; exact hfail)

/-! ### The static drop (lane D)

A release that `ArrayNative.staticDrop` classifies is lowered to a call of `Rt.Rc.Gen.freeLeaf`
(`arrConsume_dec_free`). `arr_free_marker_step` is the counterpart of `arr_dec_marker_step`'s tagged
case for that call, with the same conclusion; its extra hypothesis `hleaf` (the value is an
immediate or the only reference to a cell without references) is what the classification and the
value's packed array shape give (`arr_physical_dec`), or the reset slot's invariant
(`arr_physical_dropSlot`). -/

theorem arrRawTablesOf_freeLeaf_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayNative.freeLeafId (layoutOf P)) 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayNative.freeLeafId (layoutOf P)) = none := by
  have hge : P.base.size ≤ ArrayNative.freeLeafId (layoutOf P) := by
    simp [ArrayNative.freeLeafId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  simp [ArrayNative.freeLeafId, ArrayUniq.setUniqBase, ArrayNative.arrBase,
    ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths]
  simp only [show ¬ ((layoutOf P).init + 3 + 117 < (layoutOf P).init + 3 + 67 + 40) by omega,
    show ¬ ((layoutOf P).init + 3 + 117 < (layoutOf P).init + 110 + 5) by omega,
    decide_false, Bool.false_eq_true, ↓reduceIte]

/-- A live cell bound to a value of packed array shape holds no reference: its elements are raw
words (lane D; from the shape's representation invariant and the cell's header kind). -/
theorem ValRepOk_packed_noRefs {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    {e : Shape.Shape} {len : Option Nat} {v : Own.RVal}
    (hrep : ValRepOk cert (arrRepModel H addresses mem) (.arr e len) v)
    (hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false) :
    ∀ l r b, v = .loc l → H.cell? l = some (.live r .dyn b) → ∀ k, refsIn k b.fields = 0 := by
  intro l r b hv hc
  have hK := ValRepOk_liveArrKind hready hHok hrep l hv
  subst hv
  obtain ⟨_, _, hasArr, _, _⟩ := RawW.valRepOk_arr_elemKind hrep
  simp only [arrRepModel] at hasArr
  simp only [hc] at hasArr
  split at hasArr
  · rename_i hctor
    have hctorEq : b.ctor = Fir.arrInfo b.fields.length := by simpa using hctor
    have hkey : b.ctor.key = .arr := by rw [hctorEq]; rfl
    obtain ⟨_, slot, _, _, ha, _, _, k', cap, xs, _, hac, hwords⟩ := hready.idle.live_arr hc hctorEq
    have hk' : k' = Raw.shapeElemKindToRt e.elemKind := LiveArrKind.eq_of_arrCell ha hac hK
    cases hkk : Raw.shapeElemKindToRt e.elemKind with
    | boxed => rw [hkk] at hpk; cases hpk
    | packed pw =>
      rw [hkk] at hk'; subst hk'
      exact arrElemRel_packed_refsIn hwords
  · cases hasArr

/-- **A static drop's marker step** (lane D): the classified release `dec x`, lowered to a call of
`Rt.Rc.Gen.freeLeaf`, performs `dropAll H [value]` with the same conclusion as
`arr_dec_marker_step`. -/
theorem arr_free_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    (hnone : (arrLayoutOf F).varWidth source.fn x = none)
    (hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false)
    (hdrop : ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (hleaf : ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, refsIn k body.fields = 0)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
      (marker P.base.size dummy (.dec x)) uniqSets =
      .ok (.bind dummy (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x]))) :=
    arrConsume_dec_free P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hnone hnotImm hdrop
  obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
  rw [hcons] at hcons'; cases hcons'
  have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
  have hwordsSup : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      (Rt.Proof.supOf function) source.env target.env :=
    ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
  have habi := arrRawTablesOf_freeLeaf_abi F P pairs
  have hvs : Own.evalArgs source.env [.var x] = some [value] := by
    simp [Own.evalArgs, Own.evalArg, frameLookup]
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths
      (ArrayNative.freeLeafId (layoutOf P)) 0) [value] := by
    rw [habi.1]; exact .cons trivial (.nil [])
  rcases CursorRaw.step_call
      (source := { source with
        rest := .bind dummy (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x])) :: rest })
      sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
      mem context callers with
    ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | hfail
  · cases hslots with
    | cons hslot0 hslots1 =>
      cases hslots1
      rename_i word
      have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
      have hlen := arr_source_stage_len P sourceFn
      have hproc : lp.funcs[ArrayNative.freeLeafId (layoutOf P)]? = some Rt.Rc.Gen.freeLeaf :=
        arrRaw_freeLeaf hlen main ll
      have henter : Lir.enter lp (ArrayNative.freeLeafId (layoutOf P)) [word] =
          some { fn := ArrayNative.freeLeafId (layoutOf P), label := 0, pos := 0,
                 env := decArrEnv word } := by
        simp [Lir.enter, hproc, Rt.Rc.Gen.freeLeaf, Lir.bindParams, decArrEnv]
      have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem, ctx := context,
              stack := { fn := ArrayNative.freeLeafId (layoutOf P), label := 0, pos := 0,
                         env := decArrEnv word } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := mem) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      obtain ⟨H', mem', slots', lists', hdrop', hready', _, htag, hret⟩ :=
        freeLeaf_release_unified hproc ready hvw hleaf
      have hprocStar := hret
        { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } callers dst rfl
      have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth
          (ArrayNative.freeLeafId (layoutOf P))) (.lit (.nat 0)) 1 := by
        rw [habi.2]; rfl
      have hW1 : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (Rt.Proof.supOf function) source.env ρl₁ :=
        hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
      rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
          hslotRet hfit0 hW1 hR1 with
        ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hstar : Sem.Star (Lir.semStep lp)
            { mem, ctx := context, stack := target :: callers } (0 + (1 + 0) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
          have h1 := Sem.Star.single (Lir.semStep_next.mpr hcall1)
          exact (hpreStar.trans (h1.trans hprocStar)).trans hpostStar
        have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
          TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
        have hWres : FusedWords addresses
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            bound source.env after.env :=
          ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
        refine .inl ⟨H', mem', slots', lists', _, after, hafterRun, hdrop', hready', hak,
          LiveBack.of_dropAll H [value] hdrop', hstar,
          ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
          hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
          arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
      · refine .inr ?_
        rw [hinit]
        have h1 := Sem.Star.single (Lir.semStep_next.mpr hcall1)
        exact fails_prefix (hpreStar.trans (h1.trans hprocStar)) hfailPost
  · exact .inr (by rw [hinit]; exact hfail)

/-- **A release marker's step, counted or static** (lane D): `arr_dec_marker_step` when the
lowering kept the release, `arr_free_marker_step` when it is a static drop, which needs `hleafIf`. -/
theorem arr_release_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    (hleafIf : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  by_cases hdropC : (arrLayoutOf F).varWidth source.fn x = none ∧
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false ∧
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true
  · exact arr_free_marker_step sourceFn main cursor head hdropC.1 hdropC.2.1 hdropC.2.2
      sourceLookup frameLookup (hleafIf hdropC.1 hdropC.2.2) ready supply registers raws absent
      running callers
  · refine arr_dec_marker_step sourceFn main cursor head (fun hn hni => ?_) sourceLookup frameLookup
      himmNoLoc ready supply registers raws absent running callers
    cases h : ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x with
    | false => rfl
    | true => exact absurd ⟨hn, hni, h⟩ hdropC

private theorem refsIn_replicate_erased (k n : Nat) : refsIn k (List.replicate n RVal.erased) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, refsIn, ih]

section Actions
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}


/-- **`.act (.inc x n) k`** on the certified RC array route. -/
theorem arr_physical_inc
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkCode_inc before.typed
  obtain ⟨value, H', owned', rfl, ownLookup, permission, ownAction, state, preserved, hreach, refs, hpriv⟩ :=
    Own.Plain.inc_step_refs before.owned hinc
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa [encodePrefix] using head
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  have himmInc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l := by
    intro himm
    have hav : Γ.avail x = true := by
      unfold Own.Plain.Ctx.inc at hinc
      split at hinc
      · cases hinc
      · split at hinc
        · rename_i hi; simp [Own.Plain.Ctx.avail_eq, hi]
        · split at hinc
          · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
          · split at hinc
            · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
            · split at hinc
              · rename_i hb; simp [Own.Plain.Ctx.avail_eq, hb]
              · split at hinc <;> cases hinc
    obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x hav
    have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
    subst hveq
    exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.compatible
  rcases arr_inc_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup permission himmInc heap.ready heap.ordered supply
      before.frame.words before.frame.raws (absent first (Nat.le_refl _)) before.running callers with
    stepped | failed
  · obtain ⟨H₂, mem', cost, afterF, hafterRun, hincH, ready', hak, hlb, trace, cursor',
      words', raws', hfused'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.inc x 1] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
      intro l; have h1 := refs l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
    have hready'' : UnifiedAllocatorReady H' addresses mem' (holdRoots external (owned' ++ slotVals))
        context base bump limit slots lists := by
      refine ready'.congr_external ?_
      funext l; have h1 := refsAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
    have heap' : ArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots lists :=
      ⟨hready'', actions_heapOk heap.ordered hsingle, heap.compatible.changeCount hincH, heap.extent⟩
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          (arr_inc_avail_sub hinc)
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail } afterF borrows uniqs retUniq priv rslots slotVals
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        before.uok.inc hinc, before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk, before.joinsDecsOk,
        before.projNotIn.of_inc hinc,
        before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by rw [rset_inc hinc] at hs; exact hs)⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns (uniqVars.erase x) live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function { source with rest := tail }
        afterF mem' context base bump limit regionBytes slots lists callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.act (.dec x) k`** on the certified RC array route (via unified `Gen.decArr` or raw elision). -/
theorem arr_physical_dec
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkCode_dec before.typed
  obtain ⟨value, H', owned', ownLookup, refs, ownAction, state, preserved, hreach, hpriv⟩ :=
    Own.Plain.dec_step_refs before.owned hdec
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa [encodePrefix] using head
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  -- Lane D: at a static drop, the released value is an immediate or the only reference to a cell
  -- of packed array shape (the classification, `UOk`, `uniqOk`, and the value's shape).
  have hleafIf : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.staticDrop (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0 := by
    intro _ hsd l hl
    have hsd' := hsd
    simp only [ArrayNative.staticDrop, Bool.and_eq_true, Bool.not_eq_true'] at hsd'
    obtain ⟨⟨huniqDec, harr⟩, hnb⟩ := hsd'
    have hcls := DropUniq.isUniqDec_get? huniqDec
    rcases DropUniq.UniqDecsOkSome.classified before.uniqDecsOk before.uok hcls with himm | huniq
    · obtain ⟨v', hv', himmV⟩ := before.owned.immOk x himm
      have hvv : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
      rw [hvv] at himmV
      exact absurd hl (himmV l)
    · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk x huniq
      have hvv : v' = .loc l := Option.some.inj (hv'.symm.trans (ownLookup.trans (congrArg some hl)))
      rw [hvv] at hvu
      obtain ⟨b, hcb, _, _, _⟩ := hvu
      refine ⟨b, hcb, ?_⟩
      obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
      have hrep := before.shape.envRepOk x value (ctx_take_avail ht) ownLookup
      rw [hl] at hrep
      cases hs : ((arrLayoutOf F).cert.fn source.fn).var x with
      | arr e len =>
        rw [hs] at hrep
        have hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false := by
          simpa [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hs] using hnb
        exact ValRepOk_packed_noRefs heap.ready heap.ordered hrep hpk l 1 b rfl hcb
      | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at harr
  have himmDec : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l := by
    intro himm
    obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
    obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x (ctx_take_avail ht)
    have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
    subst hveq
    exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.compatible
  rcases arr_release_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup himmDec hleafIf hreadySplit supply before.frame.words before.frame.raws
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', cost, afterF, hafterRun, hdrop, ready', hak, hlb, trace,
      cursor', words', raws', hfused'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hdrop, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.dec x] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have heap' : ArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', actions_heapOk heap.ordered hsingle, heap.compatible.dropAll H [value] hdrop, heap.extent⟩
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          (arr_dec_avail_sub before.owned.pre.epochs hdec)
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail } afterF borrows uniqs retUniq priv rslots slotVals
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        before.uok.dec hdec,
        before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk.dec, before.joinsDecsOk,
        before.projNotIn.of_dec hdec,
        before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by rw [rset_dec hdec] at hs; exact hs)⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns (uniqVars.erase x) live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function { source with rest := tail }
        afterF mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.dropSlot s k`** releases slot `s` via unified `Gen.decArr`. -/
theorem arr_physical_dropSlot
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {s : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.dropSlot s k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s ∧
      (∀ z, Γ'.avail z = true → Γ.avail z = true) ∧ ArrayUniq.UOk Γ' uniqVars ∧
      ProjNotIn Γ' uniqVars := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false =>
      simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop
      exact ⟨rfl, rfl, fun z hz => ctx_release_avail_sub before.owned.pre.epochs hz, before.uok,
        before.projNotIn⟩
  obtain ⟨hscont, hΓ'rset, hΓ'avail, huok', hpnu'⟩ := hdropInv
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.dropSlot_step before.owned hdrop
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  have head : source.rest = marker P.base.size first (.dec (slotBase + s)) ::
      Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.dropSlot s k) F.ctors slotBase)) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds admission.scopedProgram range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec (slotBase + s)))
      (decode_marker P.base.size first (.dec (slotBase + s)))).1
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub s sv hsv
  have hdropH : Own.Rc.dropAll H [sv] = some H' := by
    unfold Own.Plain.evalDropVal at hev
    cases hd : Own.Rc.dropAll H [sv] with
    | none => simp [hd, Sem.Result.ofOption] at hev
    | some H₂ => simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev; rfl
  have hsrSlots := arr_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont hΓ'rset
  have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
    intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (roots ++ slotVals') l + refsIn l [sv])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := hsrAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  -- Lane D: whatever the lowering did with this release, a reset slot's value is erased or the only
  -- reference to a cell whose fields are erased (`rsetOk`), so a free of it is also sound.
  have hleafIf : (arrLayoutOf F).varWidth source.fn (slotBase + s) = none →
      ArrayNative.staticDrop (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) source.fn
        (slotBase + s) = true →
      ∀ l, sv = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0 := by
    intro _ _ l hl
    obtain ⟨cls, u, hget⟩ : ∃ cls u, Γ.rset.get? s = some (cls, u) := by
      cases h : Γ.rset.get? s with
      | none => simp [Src.NatMap.contains, h] at hscont
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨sv', hsv', hcases⟩ := before.owned.rsetOk s cls u hget
    have hsvEq : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
    rw [hsvEq, hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨l', b, hll, hcb, _, hfields, _, _, _⟩
    · cases hbad
    · cases hll
      exact ⟨b, hcb, fun k => by rw [hfields]; exact refsIn_replicate_erased k _⟩
  have himmSlot : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var (slotBase + s)) = true → ∀ l, sv ≠ .loc l := by
    intro himm
    have hslotGe : sourceFunction.vars ≤ slotBase := loSlot.2.1 sourceFunction sourceLookup
    have hany : (((arrLayoutOf F).cert.fn source.fn).var (slotBase + s)) = .any :=
      (arrLayoutOk_parts admission.arrLayoutOk).shapeVarsOk sourceLookup (by omega)
    rw [hany] at himm
    cases himm
  rcases arr_release_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head
      before.frame.lookup frameLookup himmSlot hleafIf hreadySplit supply before.frame.words before.frame.raws
      (before.frame.words.reserved_absent markerBound) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', cost, afterF, hafterRun, hdrop2, ready', hak, hlb, trace,
      cursor', words', raws', hfused'⟩ := stepped
    rw [hdropH] at hdrop2; cases hdrop2
    have hdropSize : H'.size = H.size := dropAll_size H [sv] hdropH
    have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
      balance_hold.mp (hsrAll.balance before.owned.counts)
    have hdropOk : Own.Rc.HeapOk H' := by
      obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.ordered
      rw [hdropH] at hda₃; cases hda₃; exact hok₃
    have heap' : ArrHeapState P pairs H' addresses mem' external (roots ++ slotVals')
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', hdropOk, heap.compatible.dropAll H [sv] hdropH, heap.extent⟩
    have afterLayout : At F P { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        ownedEnv ownedJoins k (rslots.erase s) :=
      ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc,
        nextB, first + 1, lo, slotBase, lookup, range, impl_after_dropSlot layout, rfl,
        sub, below, loSlot, slotSub.erase s, scopedNames, vb, rc, joins⟩
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          hΓ'avail
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        afterF borrows uniqs retUniq priv (rslots.erase s) slotVals'
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, afterLayout,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hdropSize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        huok', before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk.dropSlot, before.joinsDecsOk, hpnu',
        before.slotsNonArr.of_erase before.owned hlb (fun s' hne hs' => by
          rw [hΓ'rset, Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hne] at hs'; exact hs')⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns uniqVars live Γ' Δ
        sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        afterF mem' context base bump limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact ArrResultAt.of_fails failed

end Actions


end IxCC.Cfg.Rc.Proof.Array
