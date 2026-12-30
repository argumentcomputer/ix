import IxCC.Cfg.Rc.Proof.Array.ActivationCore
import IxCC.Cfg.Rc.Proof.Array.ReuseInlineLayout

/-! # Runtime Function Contracts for `rawPublicArrProgram` (`IxCC.Cfg.Rc.Proof.Array.InlineRuntime`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- `rawPublicArrProgram` satisfies `ArrayInline.ArrRuntimeFuncs` for all 5 static `ElemKind`s. -/
theorem rawPublicArrProgram_arrRuntimeFuncs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs l (rawPublicArrProgram l funcs main ll) where
  incWrap := arrRaw_inc_wrapper hlen main ll
  decWrap := arrRaw_dec_wrapper hlen main ll
  incProc := arrRaw_inc_proc hlen main ll
  decProc := arrRaw_dec_proc hlen main ll
  allocWrap := fun i c hc => arrRaw_alloc_wrapper hlen main i hc ll
  allocProc := fun i c hc => arrRaw_alloc_proc hlen main i hc ll
  wrapEmpty := (arrRaw_arrayProc hlen main 15 (by omega) ll).trans rfl
  wrapSize := (arrRaw_arrayProc hlen main 17 (by omega) ll).trans rfl
  opsSize := (arrRaw_arrayProc hlen main 5 (by omega) ll).trans rfl
  wrapGet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 18 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 68 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 98 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 78 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 88 (by omega) ll).trans rfl
  wrapSet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 19 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 69 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 99 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 79 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 89 (by omega) ll).trans rfl
  wrapPush := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 20 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 70 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 100 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 80 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 90 (by omega) ll).trans rfl
  opsGet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 6 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 29 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 59 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 39 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 49 (by omega) ll).trans rfl
  opsSet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 7 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 30 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 60 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 40 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 50 (by omega) ll).trans rfl
  opsPush := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 8 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 31 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 61 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 41 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 51 (by omega) ll).trans rfl
  wrapSetUniq := fun k => arrRaw_wrapSetUniq hlen main k ll
  wrapEnsureUniq := fun k => arrRaw_wrapEnsureUniq hlen main k ll
  wrapPushUniq := fun pw => arrRaw_wrapPushUniq hlen main pw ll
  opsPushUniq := fun pw => arrRaw_opsPushUniq hlen main pw ll
  sourceBound := by
    have h1 := rawPublicArrProgram_funcs l funcs main (ll := ll)
    have h2 : (rawPublicArrProgram l funcs main ll).funcs.size = funcs.length + (arrRuntimeFunctions l ll).length := by
      rw [← Array.length_toList, h1, List.length_append]
    omega

/-- `rawPublicArrProgram` satisfies `ArrayInline.ArrReuseRuntimeFuncs` for the constructor
`reset`/`reuse` fast-path inliner & fuser. -/
theorem rawPublicArrProgram_arrReuseRuntimeFuncs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrReuseRuntimeFuncs l (rawPublicArrProgram l funcs main ll) where
  incProc := arrRaw_inc_proc hlen main ll
  decProc := arrRaw_dec_proc hlen main ll
  allocProc := fun i c hc => arrRaw_alloc_proc hlen main i hc ll
  isUniqueProc := arrRaw_isUniqueProc hlen main ll
  resetWrap := fun i c cls hc hcls => by
    have h := arrRaw_resetWrapper hlen main i hc ll
    simpa [hcls] using h
  resetUWrap := fun i c cls hc hcls => by
    have h := arrRaw_resetUWrapper hlen main i hc ll
    simpa [hcls] using h
  reuseWrap := fun i c cls hc hcls => by
    have h := arrRaw_reuseWrapper hlen main i hc ll
    simpa [hcls] using h
  reuseUWrap := fun i c cls hc hcls => by
    have h := arrRaw_reuseUWrapper hlen main i hc ll
    simpa [hcls] using h
  sourceBound := by
    have h1 := rawPublicArrProgram_funcs l funcs main (ll := ll)
    have h2 : (rawPublicArrProgram l funcs main ll).funcs.size = funcs.length + (arrRuntimeFunctions l ll).length := by
      rw [← Array.length_toList, h1, List.length_append]
    omega


end IxCC.Cfg.Rc.Proof.Array
