import IxCC.Cfg.Rc.Proof.Deep.ArrStageSim
import IxCC.Cfg.Rc.Proof.Deep.Transport
import IxCC.Rt.Rc.Gen.Proof.FreeDeepArr
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease

/-! # Transport, `AllBoxedHeap`, and Count-Free Release Bridges (`ArrTransport.lean`)

Connects `arrSourceStage` / `arrMaskedStage` to `deepArrStage` (`StaticFree.rewriteArrProgram`
over `rawDeepArrPublicProgram`):
1. `arrMaskedStage` masks ONLY `l.decWrapper` and `≥ l.arrStaticFreeBase` with `emptyFunc`,
   leaving every source function and every runtime/array procedure (`inc`, `alloc`, `decArr`,
   `natPow`, `natGcd`, and all 126 `arrayProcs` including `wrapSetUniq`) untouched. Every
   non-stuck step/trace/failure on `arrMaskedStage` transports directly to `deepArrStage`.
2. `AllBoxedHeap` tracks that every live `.arr` cell on the unified heap carries the `.boxed`
   header tag, yielding `ArrInputsKindOk ... .boxed` on every array primitive and preserved
   across `inc`, `decArr`, `freeDeepArr`, constructor allocation, and all 12 boxed array ops.
3. `freeDeepArr_marker_step` and `decArr_marker_step` execute `.dec x` directly on `deepArrStage`
   through count-free `Rt.Rc.Gen.freeDeepArr` (when `sites.decKind f x = .freeDeep`) or
   dynamic `Rt.Rc.Gen.decArr` (otherwise), preserving `DeepArrHeapState`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc

/-! ## Section 1: `arrMaskedStage` → `deepArrStage` Transport -/

def isMaskedArr (l : Layout) (i : Nat) : Bool :=
  decide (i = l.decWrapper ∨ l.arrStaticFreeBase ≤ i)

def arrMaskedStage (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) : Lir.Program :=
  let base := ArrayNative.rawProgram (layoutOf P) ((List.range P.base.size).map source) main ll
  { base with
    funcs := base.funcs.mapIdx fun i F =>
      if isMaskedArr (layoutOf P) i then Public.Spec.emptyFunc else F }

def TopUnmaskedArr (l : Layout) (s : Lir.State) : Prop :=
  match s.stack with
  | [] => True
  | fr :: _ => isMaskedArr l fr.fn = false

theorem isMaskedArr_of_lt_source (l : Layout) {f : Nat} (hf : f < l.sourceCount) :
    isMaskedArr l f = false := by
  rw [isMaskedArr, decide_eq_false_iff_not]
  simp only [Layout.decWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
  omega

theorem isMaskedArr_of_ge_incProc_lt_sf (l : Layout) {f : Nat}
    (h1 : l.incProc ≤ f) (h2 : f < l.arrStaticFreeBase) :
    isMaskedArr l f = false := by
  rw [isMaskedArr, decide_eq_false_iff_not]
  simp only [Layout.decWrapper, Layout.incProc] at h1 ⊢
  omega

theorem arrMaskedStage_get_unmasked (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) {f : Nat} (hm : isMaskedArr (layoutOf P) f = false) :
    (arrMaskedStage P source main ll).funcs[f]? = (arrSourceStage P source main ll).funcs[f]? := by
  have hltSf : f < (layoutOf P).arrStaticFreeBase := by
    rw [isMaskedArr, decide_eq_false_iff_not] at hm
    exact Nat.lt_of_not_le (fun h => hm (.inr h))
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have hsz : f < (ArrayNative.rawProgram (layoutOf P) ((List.range P.base.size).map source) main ll).funcs.size := by
    have hlenA := rawArrPrefix_length (layoutOf P) hlen ll
    simp only [ArrayNative.rawProgram, List.size_toArray, List.length_append, hlenA]; omega
  have hsrc : (arrSourceStage P source main ll).funcs[f]? =
      (ArrayNative.rawProgram (layoutOf P) ((List.range P.base.size).map source) main ll).funcs[f]? := by
    unfold arrSourceStage rawPublicArrProgram
    rw [Array.getElem?_push_lt hsz, ← Array.getElem?_eq_getElem hsz]
  unfold arrMaskedStage
  rw [Array.getElem?_mapIdx, hsrc]
  cases (ArrayNative.rawProgram (layoutOf P) ((List.range P.base.size).map source) main ll).funcs[f]? with
  | none => rfl
  | some F => simp [hm]

theorem arrMaskedStage_get_lt (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) {f : Nat} (hf : f < P.base.size) :
    (arrMaskedStage P source main ll).funcs[f]? = (arrSourceStage P source main ll).funcs[f]? :=
  arrMaskedStage_get_unmasked P source main ll (isMaskedArr_of_lt_source (layoutOf P) hf)

theorem arrMaskedStage_get_masked (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) {f : Nat} (hm : isMaskedArr (layoutOf P) f = true) :
    (arrMaskedStage P source main ll).funcs[f]? = none ∨
    (arrMaskedStage P source main ll).funcs[f]? = some Public.Spec.emptyFunc := by
  unfold arrMaskedStage
  rw [Array.getElem?_mapIdx]
  cases (ArrayNative.rawProgram (layoutOf P) ((List.range P.base.size).map source) main ll).funcs[f]? with
  | none => exact .inl rfl
  | some _ => exact .inr (by simp [hm])

theorem arrMaskedStage_arrWrapperOk (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) :
    ArrWrapperOk (arrMaskedStage P source main ll) (staticFns (layoutOf P))
      (arrStaticOpId (layoutOf P)) ll := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  exact arrWrapperOk_of_runtimeEq (arrRaw_wrapperOk hlen main ll) fun i h1 h2 =>
    arrMaskedStage_get_unmasked P source main ll (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P) h1 h2)

theorem arrMaskedStage_wrapSetUniq (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) (k : ElemKind) :
    (arrMaskedStage P source main ll).funcs[ArrayUniq.setUniqId (layoutOf P) k]? =
      some (ArrayUniq.wrapSetUniqFunc (layoutOf P).decProc k) := by
  have hk := ArrayUniq.elemKindIndex_lt k
  have h1 : (layoutOf P).incProc ≤ ArrayUniq.setUniqId (layoutOf P) k := by
    change (layoutOf P).incProc ≤ (layoutOf P).init + 110 + ArrayUniq.elemKindIndex k
    simp only [Layout.init, Layout.incProc]; omega
  have h2 : ArrayUniq.setUniqId (layoutOf P) k < (layoutOf P).arrStaticFreeBase := by
    change (layoutOf P).init + 110 + ArrayUniq.elemKindIndex k < (layoutOf P).init + 3 + 128
    omega
  rw [arrMaskedStage_get_unmasked P source main ll (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P) h1 h2)]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  exact arrRaw_wrapSetUniq hlen main k ll

theorem arrMaskedStage_incWrapper (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) :
    (arrMaskedStage P source main ll).funcs[(layoutOf P).incWrapper]? =
      some (incrementWrapper (layoutOf P).incProc) := by
  have hm : isMaskedArr (layoutOf P) (layoutOf P).incWrapper = false := by
    rw [isMaskedArr, decide_eq_false_iff_not]
    simp only [Layout.incWrapper, Layout.decWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
    omega
  rw [arrMaskedStage_get_unmasked P source main ll hm]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_inc_wrapper hlen main ll

theorem arrMaskedStage_incProc (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) :
    (arrMaskedStage P source main ll).funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc := by
  rw [arrMaskedStage_get_unmasked P source main ll
    (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P) (Nat.le_refl _)
      (by simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega))]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_inc_proc hlen main ll

theorem arrMaskedStage_allocWrapper (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) {i : Nat} {c : Lam.CtorInfo} (hc : (layoutOf P).ctors[i]? = some c) :
    (arrMaskedStage P source main ll).funcs[(layoutOf P).allocWrapper i]? =
      some (allocationWrapper ((layoutOf P).allocProc i) c.arity) := by
  have hi : i < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hm : isMaskedArr (layoutOf P) ((layoutOf P).allocWrapper i) = false := by
    rw [isMaskedArr, decide_eq_false_iff_not]
    simp only [Layout.allocWrapper, Layout.decWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]
    omega
  rw [arrMaskedStage_get_unmasked P source main ll hm]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_alloc_wrapper hlen main i hc ll

theorem arrMaskedStage_allocProc (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) {i : Nat} {c : Lam.CtorInfo} (hc : (layoutOf P).ctors[i]? = some c) :
    (arrMaskedStage P source main ll).funcs[(layoutOf P).allocProc i]? =
      some (Rt.Rc.Gen.alloc (CellLayout.ofFields c.arity c.tag)) := by
  have hi : i < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  rw [arrMaskedStage_get_unmasked P source main ll
    (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P)
      (by simp only [Layout.allocProc, Layout.incProc]; omega)
      (by simp only [Layout.allocProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega))]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_alloc_proc hlen main i hc ll

theorem arrMaskedStage_natPow (P : Program) (pairs : List (Nat × Cfg.Fun))
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (arrMaskedStage P source main ll).funcs[(arrTablesOf P pairs).natPow]? = some Rt.Procs.natPow := by
  change (arrMaskedStage P source main ll).funcs[(layoutOf P).init + 1]? = some Rt.Procs.natPow
  rw [arrMaskedStage_get_unmasked P source main ll
    (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P)
      (by simp only [Layout.init, Layout.incProc]; omega)
      (by simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega))]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_natPow hlen main ll

theorem arrMaskedStage_natGcd (P : Program) (pairs : List (Nat × Cfg.Fun))
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (arrMaskedStage P source main ll).funcs[(arrTablesOf P pairs).natGcd]? = some Rt.Procs.natGcd := by
  change (arrMaskedStage P source main ll).funcs[(layoutOf P).init + 2]? = some Rt.Procs.natGcd
  rw [arrMaskedStage_get_unmasked P source main ll
    (isMaskedArr_of_ge_incProc_lt_sf (layoutOf P)
      (by simp only [Layout.init, Layout.incProc]; omega)
      (by simp only [Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega))]
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact arrRaw_natGcd hlen main ll

theorem deepArrStage_get_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) {f : Nat}
    (hge : P.base.size ≤ f) (hlt : f < (layoutOf P).arrStaticFreeBase) :
    (deepArrStage P sites source main ll).funcs[f]? = (arrSourceStage P source main ll).funcs[f]? := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact rawDeepArrPublic_get_arrRuntime (layoutOf P) sites hlen main ll hge hlt

theorem deepArrStage_freeDeepArrProc (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (deepArrStage P sites source main ll).funcs[(layoutOf P).freeDeepArrProc]? =
      some Rt.Rc.Gen.freeDeepArr := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact rawDeepArrPublic_get_freeDeepArrProc (layoutOf P) sites hlen main ll

theorem deepArrStage_freeDeepArrWrapper (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (deepArrStage P sites source main ll).funcs[(layoutOf P).freeDeepArrWrapper]? =
      some (freeDeepArrWrapperFunc (layoutOf P).freeDeepArrProc) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  exact rawDeepArrPublic_get_freeDeepArrWrapper (layoutOf P) sites hlen main ll

theorem deepArrStage_decWrapper (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (deepArrStage P sites source main ll).funcs[(layoutOf P).decWrapper]? =
      some (decrementWrapper (layoutOf P).decProc) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  rw [deepArrStage_get_runtime P sites source main ll
    (by simp only [layoutOf, Layout.decWrapper]; omega)
    (by simp only [Layout.decWrapper, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)]
  exact arrRaw_dec_wrapper hlen main ll

theorem deepArrStage_decProc (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    (deepArrStage P sites source main ll).funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by simp [layoutOf]
  rw [deepArrStage_get_runtime P sites source main ll
    (by simp only [layoutOf, Layout.decProc, Layout.incProc]; omega)
    (by simp only [Layout.decProc, Layout.arrStaticFreeBase, ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)]
  exact arrRaw_dec_proc hlen main ll

theorem deepArrStage_source_stmt {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {f lbl pos : Nat}
    {F : Lir.Func} {B : Lir.Block} {s : Lir.Stmt} (hf : f < P.base.size)
    (hF : (arrSourceStage P source main ll).funcs[f]? = some F)
    (hB : F.blocks[lbl]? = some B) (hpos : pos < B.body.size) (hs : B.body[pos] = s) :
    let fs := sites.getD f {}
    let F' := StaticFree.rewriteArrFunc (layoutOf P) fs F
    let B' := StaticFree.rewriteArrBlock (layoutOf P) fs B
    (deepArrStage P sites source main ll).funcs[f]? = some F' ∧
    F'.blocks[lbl]? = some B' ∧
    ∃ hpos' : pos < B'.body.size,
      B'.body[pos]'hpos' = StaticFree.rewriteArrStmt (layoutOf P) fs s := by
  have hsrc : F = source f := by
    rw [arrSourceStage_get] at hF
    simp only [hf, ↓reduceIte, Option.some.injEq] at hF
    exact hF.symm
  subst hsrc
  refine ⟨deepArrStage_get_lt P sites source main ll hf, ?_, ?_, ?_⟩
  · simp [StaticFree.rewriteArrFunc, hB]
  · simpa [StaticFree.rewriteArrBlock] using hpos
  · simp [StaticFree.rewriteArrBlock, hs]

theorem deepArrStage_retAt_iff {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {fr : Lir.Frame} {w : Lir.Word}
    (hf : fr.fn < P.base.size) :
    Rt.Proof.RetAt (deepArrStage P sites source main ll) fr w ↔
      Rt.Proof.RetAt (arrSourceStage P source main ll) fr w := by
  constructor
  · rintro ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
    rw [deepArrStage_get_lt P sites source main ll hf] at hF'
    cases hF'
    simp only [StaticFree.rewriteArrFunc, List.getElem?_toArray, List.getElem?_map,
      Array.getElem?_toList] at hB'
    cases hB : (source fr.fn).blocks[fr.label]? with
    | none => simp [hB] at hB'
    | some B =>
      simp only [hB, Option.map_some, Option.some.injEq] at hB'
      subst B'
      refine ⟨hdst, source fr.fn, B, la, by rw [arrSourceStage_get]; simp [hf],
        hB, ?_, hterm, heval⟩
      simpa [StaticFree.rewriteArrBlock] using hpos
  · rintro ⟨hdst, F, B, la, hF, hB, hpos, hterm, heval⟩
    rw [arrSourceStage_get] at hF
    simp only [hf, ↓reduceIte, Option.some.injEq] at hF
    subst F
    refine ⟨hdst, StaticFree.rewriteArrFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn),
      StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B, la,
      deepArrStage_get_lt P sites source main ll hf, ?_, ?_, hterm, heval⟩
    · simp [StaticFree.rewriteArrFunc, hB]
    · simpa [StaticFree.rewriteArrBlock] using hpos

theorem arrMasked_enter_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main g : Nat} {ll : ListLayout} {vs : List Lir.Word}
    {callee : Lir.Frame}
    (hm : isMaskedArr (layoutOf P) g = false)
    (h : Lir.enter (arrMaskedStage P source main ll) g vs = some callee) :
    Lir.enter (deepArrStage P sites source main ll) g vs = some callee := by
  unfold Lir.enter at h ⊢
  rw [arrMaskedStage_get_unmasked P source main ll hm] at h
  by_cases hlt : g < P.base.size
  · rw [arrSourceStage_get] at h
    simp only [hlt, ↓reduceIte] at h
    rw [deepArrStage_get_lt P sites source main ll hlt]
    simpa [StaticFree.rewriteArrFunc] using h
  · have hge : P.base.size ≤ g := Nat.le_of_not_lt hlt
    have hltSf : g < (layoutOf P).arrStaticFreeBase := by
      rw [isMaskedArr, decide_eq_false_iff_not] at hm
      exact Nat.lt_of_not_le (fun h' => hm (.inr h'))
    rw [deepArrStage_get_runtime P sites source main ll hge hltSf]
    exact h

private theorem rewriteArrStmt_eq_of_unmasked (l : Layout) (fs : DropDeep.FunSites)
    {rs : List Lir.VReg} {g : Lir.FunId} {as : List Lir.Arg}
    (hm : isMaskedArr l g = false) :
    StaticFree.rewriteArrStmt l fs (.call rs g as) = .call rs g as := by
  rw [isMaskedArr, decide_eq_false_iff_not] at hm
  unfold StaticFree.rewriteArrStmt
  cases rs with
  | nil => rfl
  | cons dst rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      cases as with
      | nil => rfl
      | cons a1 as1 =>
        cases a1 with
        | imm _ => rfl
        | v x =>
          cases as1 with
          | cons _ _ => rfl
          | nil =>
            have hne : g ≠ l.decWrapper := fun h => hm (.inl h)
            simp [hne]

private theorem arrMasked_step_stuck_of_masked {P : Program} {source : Nat → Lir.Func}
    {main : Nat} {ll : ListLayout} {mem : X86.Memory} {ctx : Lir.Word}
    {fr : Lir.Frame} {rest : List Lir.Frame}
    (hm : isMaskedArr (layoutOf P) fr.fn = true) :
    Lir.step (arrMaskedStage P source main ll) { mem, ctx, stack := fr :: rest } = .stuck := by
  rcases arrMaskedStage_get_masked P source main ll hm with hnone | hsome
  · simp [Lir.step, hnone]
  · simp [Lir.step, hsome, Public.Spec.emptyFunc]

private theorem enter_fn_eq' {p : Lir.Program} {g : Lir.FunId} {vs : List Lir.Word}
    {callee : Lir.Frame} (h : Lir.enter p g vs = some callee) : callee.fn = g := by
  unfold Lir.enter at h
  cases hf : p.funcs[g]? with
  | none => simp [hf] at h
  | some F =>
    simp only [hf] at h
    cases hb : Lir.bindParams {} F.params vs with
    | none => simp [hb] at h
    | some ρ => simp [hb] at h; subst h; rfl

theorem arrMasked_step_eq {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {s : Lir.State}
    (hne : Lir.step (arrMaskedStage P source main ll) s ≠ .stuck)
    (hnext : ∀ s' b, Lir.step (arrMaskedStage P source main ll) s = .next s' b →
      TopUnmaskedArr (layoutOf P) s') :
    TopUnmaskedArr (layoutOf P) s ∧
    Lir.step (deepArrStage P sites source main ll) s =
      Lir.step (arrMaskedStage P source main ll) s := by
  cases s with | mk mem ctx stack =>
  cases stack with
  | nil => simp [Lir.step] at hne
  | cons fr rest =>
    cases hm : isMaskedArr (layoutOf P) fr.fn with
    | true => exact absurd (arrMasked_step_stuck_of_masked hm) hne
    | false =>
      refine ⟨hm, ?_⟩
      by_cases hlt : fr.fn < P.base.size
      · have hF1 : (arrMaskedStage P source main ll).funcs[fr.fn]? = some (source fr.fn) := by
          rw [arrMaskedStage_get_lt P source main ll hlt, arrSourceStage_get]; simp [hlt]
        have hF2 : (deepArrStage P sites source main ll).funcs[fr.fn]? =
            some (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn)) :=
          deepArrStage_get_lt P sites source main ll hlt
        cases hB : (source fr.fn).blocks[fr.label]? with
        | none => exact absurd (by simp [Lir.step, hF1, hB]) hne
        | some B =>
          have hB2 : (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn)).blocks[fr.label]? =
              some (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B) := by
            simp [StaticFree.rewriteArrFunc, hB]
          have hsz : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size = B.body.size := by
            simp [StaticFree.rewriteArrBlock]
          by_cases hpos : fr.pos < B.body.size
          · have hpos2 : fr.pos < (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size := by
              rw [hsz]; exact hpos
            have hstmt2 : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B).body[fr.pos]'hpos2 =
                StaticFree.rewriteArrStmt (layoutOf P) (sites.getD fr.fn {}) (B.body[fr.pos]'hpos) := by
              simp [StaticFree.rewriteArrBlock]
            cases hs : B.body[fr.pos]'hpos with
            | call rs g as =>
              cases hargs : Lir.evalArgs fr.env as with
              | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs]) hne
              | some vs =>
                cases hent : Lir.enter (arrMaskedStage P source main ll) g vs with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs, hent]) hne
                | some callee =>
                  have hstep1 := Lir.step_call (mem := mem) (ctx := ctx) (rest := rest) hF1 hB hpos hs hargs hent
                  have htop := hnext _ _ hstep1
                  have hgm : isMaskedArr (layoutOf P) g = false := by
                    simpa [TopUnmaskedArr, enter_fn_eq' hent] using htop
                  have hent2 := arrMasked_enter_to_deepArr (sites := sites) hgm hent
                  have hrew := rewriteArrStmt_eq_of_unmasked (layoutOf P) (sites.getD fr.fn {}) (rs := rs) (as := as) hgm
                  rw [Lir.step_call hF2 hB2 hpos2 (by rw [hstmt2, hs, hrew]) hargs hent2, hstep1]
            | assign dst rhs =>
              have hrew : StaticFree.rewriteArrStmt (layoutOf P) (sites.getD fr.fn {}) (.assign dst rhs) = .assign dst rhs := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
            | limb op lo hi =>
              have hrew : StaticFree.rewriteArrStmt (layoutOf P) (sites.getD fr.fn {}) (.limb op lo hi) = .limb op lo hi := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
            | store w ea v =>
              have hrew : StaticFree.rewriteArrStmt (layoutOf P) (sites.getD fr.fn {}) (.store w ea v) = .store w ea v := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
          · have hpos2 : ¬ fr.pos < (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size := by
              rw [hsz]; exact hpos
            have htake : ∀ ρ e,
                Lir.takeEdge (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn))
                  { mem, ctx, stack := fr :: rest } fr rest ρ e =
                Lir.takeEdge (source fr.fn) { mem, ctx, stack := fr :: rest } fr rest ρ e := by
              intro ρ e
              unfold Lir.takeEdge
              cases Lir.evalArgs ρ e.args with
              | none => rfl
              | some vals =>
                simp only [StaticFree.rewriteArrFunc, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList]
                cases (source fr.fn).blocks[e.target]? <;> rfl
            have hterm2 : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD fr.fn {}) B).term = B.term := rfl
            cases ht : B.term with
            | jump e =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]; exact htake fr.env e
            | br c w a b tE fE =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
              cases a.eval fr.env <;> cases b.eval fr.env <;> try rfl
              exact htake fr.env _
            | brOvf op dst a b okE ovfE =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
              cases a.eval fr.env <;> cases b.eval fr.env <;> try rfl
              exact htake _ _
            | ret as =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
            | tail g as =>
              cases hargs : Lir.evalArgs fr.env as with
              | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs]) hne
              | some vs =>
                cases hent : Lir.enter (arrMaskedStage P source main ll) g vs with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]) hne
                | some callee =>
                  have hstep1 : Lir.step (arrMaskedStage P source main ll) { mem, ctx, stack := fr :: rest } =
                      .next { mem, ctx, stack := callee :: rest } true := by
                    simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]
                  have htop := hnext _ _ hstep1
                  have hgm : isMaskedArr (layoutOf P) g = false := by
                    simpa [TopUnmaskedArr, enter_fn_eq' hent] using htop
                  have hent2 := arrMasked_enter_to_deepArr (sites := sites) hgm hent
                  rw [hstep1]
                  simp [Lir.step, hF2, hB2, hpos2, hterm2, ht, hargs, hent2]
            | fail r =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
            | trap =>
              unfold Lir.step; simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
      · have hge : P.base.size ≤ fr.fn := Nat.le_of_not_lt hlt
        have hltSf : fr.fn < (layoutOf P).arrStaticFreeBase := by
          rw [isMaskedArr, decide_eq_false_iff_not] at hm
          exact Nat.lt_of_not_le (fun h' => hm (.inr h'))
        have hFeq : (deepArrStage P sites source main ll).funcs[fr.fn]? =
            (arrMaskedStage P source main ll).funcs[fr.fn]? := by
          rw [arrMaskedStage_get_unmasked P source main ll hm,
            deepArrStage_get_runtime P sites source main ll hge hltSf]
        cases hF : (arrMaskedStage P source main ll).funcs[fr.fn]? with
        | none => exact absurd (by simp [Lir.step, hF]) hne
        | some F =>
          have hF2 : (deepArrStage P sites source main ll).funcs[fr.fn]? = some F := hFeq.trans hF
          cases hB : F.blocks[fr.label]? with
          | none => exact absurd (by simp [Lir.step, hF, hB]) hne
          | some B =>
            by_cases hpos : fr.pos < B.body.size
            · cases hs : B.body[fr.pos]'hpos with
              | call rs g as =>
                cases hargs : Lir.evalArgs fr.env as with
                | none => exact absurd (by simp [Lir.step, hF, hB, hpos, hs, hargs]) hne
                | some vs =>
                  cases hent : Lir.enter (arrMaskedStage P source main ll) g vs with
                  | none => exact absurd (by simp [Lir.step, hF, hB, hpos, hs, hargs, hent]) hne
                  | some callee =>
                    have hstep1 := Lir.step_call (mem := mem) (ctx := ctx) (rest := rest) hF hB hpos hs hargs hent
                    have htop := hnext _ _ hstep1
                    have hgm : isMaskedArr (layoutOf P) g = false := by
                      simpa [TopUnmaskedArr, enter_fn_eq' hent] using htop
                    have hent2 := arrMasked_enter_to_deepArr (sites := sites) hgm hent
                    rw [Lir.step_call hF2 hB hpos hs hargs hent2, hstep1]
              | assign _ _ | limb _ _ _ | store _ _ _ =>
                unfold Lir.step; simp only [hF, hF2, hB, hpos, ↓reduceDIte, hs]
            · cases ht : B.term with
              | jump _ | br _ _ _ _ _ _ | brOvf _ _ _ _ _ _ | ret _ | fail _ | trap =>
                unfold Lir.step; simp only [hF, hF2, hB, hpos, ↓reduceDIte, ht]
              | tail g as =>
                cases hargs : Lir.evalArgs fr.env as with
                | none => exact absurd (by simp [Lir.step, hF, hB, hpos, ht, hargs]) hne
                | some vs =>
                  cases hent : Lir.enter (arrMaskedStage P source main ll) g vs with
                  | none => exact absurd (by simp [Lir.step, hF, hB, hpos, ht, hargs, hent]) hne
                  | some callee =>
                    have hstep1 : Lir.step (arrMaskedStage P source main ll) { mem, ctx, stack := fr :: rest } =
                        .next { mem, ctx, stack := callee :: rest } true := by
                      simp [Lir.step, hF, hB, hpos, ht, hargs, hent]
                    have htop := hnext _ _ hstep1
                    have hgm : isMaskedArr (layoutOf P) g = false := by
                      simpa [TopUnmaskedArr, enter_fn_eq' hent] using htop
                    have hent2 := arrMasked_enter_to_deepArr (sites := sites) hgm hent
                    rw [hstep1]
                    simp [Lir.step, hF2, hB, hpos, ht, hargs, hent2]

private theorem arrMasked_semStep_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {s s' : Lir.State} {b : Bool}
    (hs : Lir.semStep (arrMaskedStage P source main ll) s = .next s' b)
    (htop : TopUnmaskedArr (layoutOf P) s') :
    TopUnmaskedArr (layoutOf P) s ∧
    Lir.semStep (deepArrStage P sites source main ll) s = .next s' b := by
  have hstep : Lir.step (arrMaskedStage P source main ll) s = .next s' b := Lir.semStep_next.mp hs
  have hne : Lir.step (arrMaskedStage P source main ll) s ≠ .stuck := by rw [hstep]; intro h; cases h
  obtain ⟨ht, heq⟩ := arrMasked_step_eq (sites := sites) hne (fun s'' b'' h'' => by
    rw [hstep] at h''; cases h''; exact htop)
  exact ⟨ht, Lir.semStep_next.mpr (heq.trans hstep)⟩

theorem arrMasked_star_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} :
    ∀ {s s' : Lir.State} {c : Nat},
      Sem.Star (Lir.semStep (arrMaskedStage P source main ll)) s c s' →
      TopUnmaskedArr (layoutOf P) s' →
      TopUnmaskedArr (layoutOf P) s ∧
      Sem.Star (Lir.semStep (deepArrStage P sites source main ll)) s c s'
  | _, _, _, .refl _, htop => ⟨htop, .refl _⟩
  | _, _, _, .free hs htail, htop => by
    obtain ⟨ht1, htail'⟩ := arrMasked_star_to_deepArr htail htop
    obtain ⟨ht0, hs'⟩ := arrMasked_semStep_to_deepArr hs ht1
    exact ⟨ht0, .free hs' htail'⟩
  | _, _, _, .charge hs htail, htop => by
    obtain ⟨ht1, htail'⟩ := arrMasked_star_to_deepArr htail htop
    obtain ⟨ht0, hs'⟩ := arrMasked_semStep_to_deepArr hs ht1
    exact ⟨ht0, .charge hs' htail'⟩

private theorem arrMasked_reaches_to_deepArr_aux {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {r : Sem.Result (List Lir.Word × X86.Memory)} (hne : r ≠ .stuck) (hnto : r ≠ .timeout) :
    ∀ {s : Lir.State} {c : Nat},
      Sem.Reaches (Lir.semStep (arrMaskedStage P source main ll)) s c r →
      TopUnmaskedArr (layoutOf P) s ∧
      Sem.Reaches (Lir.semStep (deepArrStage P sites source main ll)) s c r
  | s, _, .final hf => by
    have hns : Lir.step (arrMaskedStage P source main ll) s ≠ .stuck := by
      intro hst
      have : Lir.semStep (arrMaskedStage P source main ll) s = .stuck := by
        simp [Lir.semStep, hst, Lir.Step.toSem]
      rw [this] at hf; cases hf; exact hne rfl
    obtain ⟨ht, heq⟩ := arrMasked_step_eq (sites := sites) hns (fun s' b h' => by
      have : Lir.semStep (arrMaskedStage P source main ll) s = .next s' b := Lir.semStep_next.mpr h'
      rw [this] at hf; cases hf)
    refine ⟨ht, .final ?_⟩
    simpa [Lir.semStep, heq] using hf
  | _, _, .free hs htail => by
    obtain ⟨ht1, htail'⟩ := arrMasked_reaches_to_deepArr_aux hne hnto htail
    obtain ⟨ht0, hs'⟩ := arrMasked_semStep_to_deepArr hs ht1
    exact ⟨ht0, .free hs' htail'⟩
  | _, _, .charge hs htail => by
    obtain ⟨ht1, htail'⟩ := arrMasked_reaches_to_deepArr_aux hne hnto htail
    obtain ⟨ht0, hs'⟩ := arrMasked_semStep_to_deepArr hs ht1
    exact ⟨ht0, .charge hs' htail'⟩
  | _, _, .timeout _ => by exact absurd rfl hnto

theorem arrMasked_reaches_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {s : Lir.State} {c : Nat} {r : Sem.Result (List Lir.Word × X86.Memory)}
    (hr : Sem.Reaches (Lir.semStep (arrMaskedStage P source main ll)) s c r)
    (hne : r ≠ .stuck) (hnto : r ≠ .timeout) :
    Sem.Reaches (Lir.semStep (deepArrStage P sites source main ll)) s c r :=
  (arrMasked_reaches_to_deepArr_aux hne hnto hr).2

/-! ## Section 2: `AllBoxedHeap` & `DeepArrHeapState` -/

/-- Every live array cell on the unified heap carries the `.boxed` header tag. -/
def AllBoxedHeap (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory) : Prop :=
  ∀ l r m b, H.cell? l = some (.live r m b) → b.ctor.key = .arr → LiveArrKind addresses mem l .boxed

theorem AllBoxedHeap.of_empty {mem : X86.Memory} :
    AllBoxedHeap ({} : Own.Heap) (fun _ => none) mem := by
  intro l r m b hc _
  simp [Own.Heap.cell?] at hc

theorem AllBoxedHeap.of_liveTagPreserved {H H' : Own.Heap} {addresses : AddressMap}
    {mem mem' : X86.Memory}
    (h : AllBoxedHeap H addresses mem)
    (hsz : H'.size = H.size)
    (hlb : LiveBack H H')
    (htag : LiveTagPreserved H' addresses mem mem') :
    AllBoxedHeap H' addresses mem' := by
  intro l r m b hc' hkey
  have hlt : l < H.size := hsz ▸ Own.Proof.cell?_some hc'
  obtain ⟨r0, hc0⟩ := hlb.2 l r m b hlt hc'
  obtain ⟨addr, ha, hload⟩ := h l r0 m b hc0 hkey
  exact ⟨addr, ha, (htag l r m b addr hc' ha).trans hload⟩

theorem AllBoxedHeap.of_alloc_nonArr {H : Own.Heap} {addresses : AddressMap}
    {mem mem' : X86.Memory} {ctor : Fir.CtorInfo} {fields : List Own.RVal} {addr : Lir.Word}
    (h : AllBoxedHeap H addresses mem)
    (hne : ctor.key ≠ .arr)
    (hak : ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses
      (placeAddr addresses H.size addr) mem mem') :
    AllBoxedHeap (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size addr) mem' := by
  intro l r m b hc' hkey
  have hltS : l < (H.alloc .rc { ctor, fields }).2.size := Own.Proof.cell?_some hc'
  have hsz : (H.alloc .rc { ctor, fields }).2.size = H.size + 1 := by simp [Own.Heap.alloc, Own.Heap.size]
  by_cases hlt : l < H.size
  · obtain ⟨r0, hc0⟩ := (LiveBack.of_alloc H .rc { ctor, fields }).2 l r m b hlt hc'
    exact hak l r m b .boxed hlt hc' (h l r0 m b hc0 hkey)
  · have heq : l = H.size := by omega
    subst heq
    have hnew : (H.alloc .rc { ctor, fields }).2.cell? H.size =
        some (.live 1 .dyn { ctor, fields }) := by
      simp [Own.Heap.alloc, Own.Heap.cell?, Own.Heap.size, Own.AllocPol.mode]
    rw [hnew] at hc'
    have hb : b = { ctor, fields } := (Own.Cell.live.inj (Option.some.inj hc'.symm)).2.2
    subst hb
    exact absurd hkey hne

private theorem inc_size {H H' : Own.Heap} {v : Own.RVal} {n : Nat}
    (hi : Own.Rc.inc H v n = some H') : H'.size = H.size := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp [Own.Rc.inc, Own.Rc.changeCount] at hi; rw [← hi]
  | loc l =>
    unfold Own.Rc.inc Own.Rc.changeCount at hi
    cases hc : H.cell? l with
    | none => simp [hc] at hi
    | some c =>
      cases c with
      | dead => simp [hc] at hi
      | live r m b =>
        cases m with
        | static => simp [hc] at hi; rw [← hi]
        | dyn => simp [hc] at hi; rw [← hi.2.2]; simp [Own.Rc.setCell, Own.Heap.size]

private theorem dropAll_size {H H' : Own.Heap} {ps : List Own.RVal}
    (h : Own.Rc.dropAll H ps = some H') : H'.size = H.size := by
  match ps with
  | [] => rw [Own.Rc.dropAll] at h; simp only [Option.some.injEq] at h; rw [← h]
  | v :: rest =>
    rw [Own.Rc.dropAll] at h
    cases hr : Own.Rc.releaseOne H v rest with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      have h1 : p.1.size = H.size := by
        cases v with
        | lit _ | ctor0 _ | erased => simp [Own.Rc.releaseOne] at hr; rw [← congrArg Prod.fst hr]
        | loc l =>
          unfold Own.Rc.releaseOne at hr
          cases hc : H.cell? l with
          | none => simp [hc] at hr
          | some c =>
            cases c with
            | dead => simp [hc] at hr
            | live r m b =>
              cases m with
              | static => simp [hc] at hr; rw [← congrArg Prod.fst hr]
              | dyn =>
                cases r with
                | zero => simp [hc] at hr
                | succ r' =>
                  cases r' with
                  | zero => simp [hc] at hr; rw [← congrArg Prod.fst hr]; simp [Own.Rc.setCell, Own.Heap.size]
                  | succ r'' => simp [hc] at hr; rw [← congrArg Prod.fst hr]; simp [Own.Rc.setCell, Own.Heap.size]
      exact (dropAll_size h).trans h1
termination_by (Own.Rc.mass H, ps.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

private theorem incList_size : ∀ {H H' : Own.Heap} {vs : List Own.RVal},
    Own.Plain.incList H vs = some H' → H'.size = H.size
  | _, _, [], h => by simp only [Own.Plain.incList, Option.some.injEq] at h; rw [← h]
  | H, H', v :: vs, h => by
    simp only [Own.Plain.incList] at h
    cases hi : Own.Rc.inc H v 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact (incList_size h).trans (inc_size hi)

private theorem allocListStep_noArr {consC : Fir.CtorInfo} (hne : consC.key ≠ .arr) :
    ∀ {H H' : Own.Heap} {acc res : Own.RVal} {xs : List Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      ∀ l r m b, H.size ≤ l → H'.cell? l = some (.live r m b) → b.ctor.key ≠ .arr
  | H, H', _, _, [], h, l, r, m, b, hge, hc' => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hc'
    exact absurd (Own.Proof.cell?_some hc') (Nat.not_lt.mpr hge)
  | H, H', acc, res, x :: xs, h, l, r, m, b, hge, hc' => by
    simp only [Own.Plain.allocListStep] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      have hsz1 : H₁.size = H.size := inc_size hi
      let body : Own.Body := { ctor := consC, fields := [x, acc] }
      let H₂ := (H₁.alloc .rc body).2
      have hsz2 : H₂.size = H.size + 1 := by
        have : H₂.size = H₁.size + 1 := by simp [H₂, Own.Heap.alloc, Own.Heap.size]
        omega
      by_cases heq : l = H.size
      · subst heq
        have hlt2 : H.size < H₂.size := by omega
        obtain ⟨r2, hc2⟩ := (LiveBack.of_allocListStep h).2 H.size r m b hlt2 hc'
        have hnew : H₂.cell? H.size = some (.live 1 .dyn body) := by
          rw [← hsz1]; simp [H₂, Own.Heap.alloc, Own.Heap.cell?, Own.Heap.size, Own.AllocPol.mode]
        rw [hnew] at hc2
        have hb : b = body := (Own.Cell.live.inj (Option.some.inj hc2.symm)).2.2
        subst hb; exact hne
      · have hge2 : H₂.size ≤ l := by omega
        exact allocListStep_noArr hne h l r m b hge2 hc'

private theorem dropAll_live_back {H H' : Own.Heap} {ps : List Own.RVal}
    (hd : Own.Rc.dropAll H ps = some H') {l r m b}
    (hc' : H'.cell? l = some (.live r m b)) :
    ∃ r0, H.cell? l = some (.live r0 m b) :=
  (LiveBack.of_dropAll H ps hd).2 l r m b (dropAll_size hd ▸ Own.Proof.cell?_some hc') hc'

theorem AllBoxedHeap.of_evalArr {H H' : Own.Heap} {addresses addresses' : AddressMap}
    {mem mem' : X86.Memory} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {res : Own.RVal}
    (h : AllBoxedHeap H addresses mem)
    (hsup : supportedArrOp op = true)
    (hconsNoArr : ∀ nc, lc = some nc → nc.2.key ≠ .arr)
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H'))
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hres : ArrResKindOk op .boxed addresses' mem' res) :
    AllBoxedHeap H' addresses' mem' := by
  intro l r m b hc' hkey
  by_cases hlt : l < H.size
  · obtain ⟨r0, hc0⟩ := (LiveBack.of_evalArr he).2 l r m b hlt hc'
    exact hak l r m b .boxed hlt hc' (h l r0 m b hc0 hkey)
  · have hge : H.size ≤ l := Nat.le_of_not_lt hlt
    unfold Own.Plain.evalArr at he
    cases hop : op.eval (Own.pmodel H lc) (vs.map .val) with
    | trap | stuck | timeout | resource _ => simp [hop] at he
    | ok pv =>
      simp only [hop] at he
      cases pv with
      | val u =>
        dsimp only at he
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
        | none => simp [hd, Sem.Result.ofOption] at he
        | some H₁ =>
          simp only [hd, Option.map_some, Sem.Result.ofOption,
            Own.Plain.placeVal_false, Sem.Result.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨_, rfl⟩ := he
          exact absurd (dropAll_size hd ▸ Own.Proof.cell?_some hc') (Nat.not_lt.mpr hge)
      | list ps =>
        cases hlc : lc with
        | none => simp [hlc] at he
        | some nc =>
          simp only [hlc] at he
          cases hpv : Own.Plain.pvals ps with
          | none => simp [hpv] at he
          | some us =>
            simp only [hpv] at he
            cases hal : Own.Plain.allocList nc.1 nc.2 H us with
            | none => simp [hal] at he
            | some q =>
              simp only [hal] at he
              cases hd : Own.Rc.dropAll q.2 (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
              | none => simp [hd, Sem.Result.ofOption] at he
              | some H₂ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                obtain ⟨_, rfl⟩ := he
                obtain ⟨r1, hc1⟩ := dropAll_live_back hd hc'
                exact absurd hkey (allocListStep_noArr (hconsNoArr nc hlc) hal l r1 m b hge hc1)
      | arr ps =>
        cases hpv : Own.Plain.pvals ps with
        | none => simp [hpv] at he
        | some us =>
          simp only [hpv, Own.Plain.placeArr] at he
          cases us with
          | nil =>
            cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
            | none => simp [hd, Sem.Result.ofOption] at he
            | some H₂ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
              obtain ⟨_, rfl⟩ := he
              exact absurd (dropAll_size hd ▸ Own.Proof.cell?_some hc') (Nat.not_lt.mpr hge)
          | cons u us' =>
            have hresLoc : res = .loc l := by
              cases hin : Own.Plain.inPlace H op vs with
              | some p =>
                simp only [hin, Own.Plain.placeInPlace] at he
                cases hre : Own.Rc.reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
                | none => simp [hre] at he
                | some q =>
                  simp only [hre] at he
                  cases hd : Own.Rc.dropAll q.2 p.2 with
                  | none => simp [hd, Sem.Result.ofOption] at he
                  | some H₂ =>
                    simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                    obtain ⟨rfl, rfl⟩ := he
                    unfold Own.Rc.reuseCell at hre
                    cases hcp : H.cell? p.1 with
                    | none => simp [hcp] at hre
                    | some c =>
                      cases c with
                      | dead => simp [hcp] at hre
                      | live rc md bd =>
                        cases md with
                        | static => simp [hcp] at hre
                        | dyn =>
                          cases rc with
                          | zero => simp [hcp] at hre
                          | succ rc' =>
                            cases rc' with
                            | zero =>
                              simp only [hcp, Option.some.injEq] at hre
                              have hq1 : q.1 = .loc H.size := by
                                have := congrArg Prod.fst hre
                                simp [Own.Heap.alloc, Own.Rc.setCell] at this
                                exact this.symm
                              have hq2 : q.2.size = H.size + 1 := by
                                have := congrArg Prod.snd hre
                                rw [← this]; simp [Own.Heap.alloc, Own.Rc.setCell, Own.Heap.size]
                              have hlLt : l < H.size + 1 := by
                                rw [← hq2, ← dropAll_size hd]; exact Own.Proof.cell?_some hc'
                              have hlEq : l = H.size := by omega
                              rw [hq1, hlEq]
                            | succ _ => simp [hcp] at hre
              | none =>
                simp only [hin, Own.Plain.placeCopy] at he
                cases hi : Own.Plain.incList H (u :: us') with
                | none => simp [hi] at he
                | some H₁ =>
                  simp only [hi] at he
                  cases hd : Own.Rc.dropAll (H₁.alloc .rc (Own.Plain.arrBody (u :: us'))).2
                      (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
                  | none => simp [hd, Sem.Result.ofOption] at he
                  | some H₂ =>
                    simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                    obtain ⟨rfl, rfl⟩ := he
                    have hsz1 : H₁.size = H.size := incList_size hi
                    have hlLt : l < H.size + 1 := by
                      have hlt := Own.Proof.cell?_some hc'
                      rw [dropAll_size hd] at hlt
                      have hszA : (H₁.alloc .rc (Own.Plain.arrBody (u :: us'))).2.size = H₁.size + 1 := by
                        simp [Own.Heap.alloc, Own.Heap.size]
                      omega
                    have hlEq : l = H.size := by omega
                    have hfst : (H₁.alloc .rc (Own.Plain.arrBody (u :: us'))).1 = .loc H₁.size := rfl
                    rw [hfst, hsz1, hlEq]
            have hopArr : op = .replicate ∨ op = .set ∨ op = .push ∨ op = .pop ∨
                op = .append ∨ op = .extract ∨ op = .copySlice ∨ op = .ofList := by
              cases op with
              | replicate | set | push | pop | append | extract | copySlice | ofList => simp
              | toLimbs | ofLimbs => simp [supportedArrOp] at hsup
              | empty =>
                cases vs with
                | nil => simp [Src.ArrOp.eval] at hop
                | cons c r1 =>
                  cases r1 with
                  | cons _ _ => simp [Src.ArrOp.eval] at hop
                  | nil =>
                    simp only [List.map, Src.ArrOp.eval, Own.pmodel] at hop
                    cases hN : Own.PVal.asNat H (.val c) with
                    | none => simp [hN] at hop
                    | some _ => simp [hN] at hop; subst hop; simp [Own.Plain.pvals] at hpv
              | size =>
                cases vs with
                | nil => simp [Src.ArrOp.eval] at hop
                | cons a r1 =>
                  cases r1 with
                  | cons _ _ => simp [Src.ArrOp.eval] at hop
                  | nil =>
                    simp only [List.map, Src.ArrOp.eval, Own.pmodel] at hop
                    cases hA : Own.PVal.asArr H (.val a) <;> simp [hA] at hop
              | get =>
                cases vs with
                | nil => simp [Src.ArrOp.eval] at hop
                | cons a r1 =>
                  cases r1 with
                  | nil => simp [Src.ArrOp.eval] at hop
                  | cons i r2 =>
                    cases r2 with
                    | cons _ _ => simp [Src.ArrOp.eval] at hop
                    | nil =>
                      simp only [List.map, Src.ArrOp.eval] at hop
                      cases hA : (Own.pmodel H lc).asArr (.val a) with
                      | none => simp [hA] at hop
                      | some xs =>
                        cases hN : (Own.pmodel H lc).asNat (.val i) with
                        | none => simp [hA, hN] at hop
                        | some idx =>
                          simp only [hA, hN] at hop
                          cases hG : xs[idx]? with
                          | none => simp [hG] at hop
                          | some v =>
                            simp only [hG, Sem.Result.ok.injEq] at hop
                            have hv : v ∈ xs := List.mem_of_getElem? hG
                            have hval : ∃ rv, v = .val rv := by
                              cases a with
                              | lit _ | erased => simp [Own.pmodel, Own.PVal.asArr, Own.RVal.asArr] at hA
                              | ctor0 c =>
                                simp only [Own.pmodel, Own.PVal.asArr, Own.RVal.asArr] at hA
                                split at hA
                                · cases hA; cases hv
                                · cases hA
                              | loc k =>
                                simp only [Own.pmodel, Own.PVal.asArr, Own.RVal.asArr] at hA
                                cases hc : H.cell? k with
                                | none => simp [hc] at hA
                                | some c =>
                                  cases c with
                                  | dead => simp [hc] at hA
                                  | live _ _ bd =>
                                    simp only [hc] at hA
                                    split at hA
                                    · cases hA; obtain ⟨rv, _, rfl⟩ := List.mem_map.mp hv; exact ⟨rv, rfl⟩
                                    · cases hA
                            obtain ⟨rv, rfl⟩ := hval; cases hop
              | toList =>
                cases vs with
                | nil => simp [Src.ArrOp.eval] at hop
                | cons a r1 =>
                  cases r1 with
                  | cons _ _ => simp [Src.ArrOp.eval] at hop
                  | nil =>
                    simp only [List.map, Src.ArrOp.eval, Own.pmodel] at hop
                    cases hA : Own.PVal.asArr H (.val a) <;> cases lc <;> simp [hA] at hop
            rcases hopArr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rw [hresLoc] at hres; exact hres)

private theorem pmodel_asArr_loc {H : Own.Heap} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {l : Nat} {fs : List Own.PVal}
    (h : (Own.pmodel H lc).asArr (.val (.loc l)) = some fs) :
    ∃ r m b, H.cell? l = some (.live r m b) ∧ b.ctor.key = .arr := by
  simp only [Own.pmodel, Own.PVal.asArr, Own.RVal.asArr] at h
  cases hc : H.cell? l with
  | none => simp [hc] at h
  | some c =>
    cases c with
    | dead => simp [hc] at h
    | live r m b =>
      simp only [hc] at h
      split at h
      · exact ⟨r, m, b, rfl, by simpa using ‹_›⟩
      · cases h

theorem AllBoxedHeap.to_arrInputsKindOk {H : Own.Heap}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {addresses : AddressMap} {mem : X86.Memory}
    {op : Src.ArrOp} {vs : List Own.RVal}
    (h : AllBoxedHeap H addresses mem)
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    ArrInputsKindOk H lc addresses mem .boxed op vs := by
  cases op with
  | empty | replicate | size | toLimbs | ofLimbs => trivial
  | ofList =>
    cases vs with
    | nil => trivial
    | cons vL rest =>
      cases rest with
      | nil => intro pw hbox; cases hbox
      | cons _ _ => trivial
  | get | set | push | pop | extract | toList =>
    cases vs with
    | nil => trivial
    | cons a rest =>
      intro l ha; subst ha
      have hsome : ∃ fs, (Own.pmodel H lc).asArr (.val (.loc l)) = some fs := by
        cases hA : (Own.pmodel H lc).asArr (.val (.loc l)) with
        | some fs => exact ⟨fs, rfl⟩
        | none =>
          exfalso; apply hne
          cases rest with
          | nil => simp [Src.ArrOp.eval, hA]
          | cons b r2 =>
            cases r2 with
            | nil => simp [Src.ArrOp.eval, hA]
            | cons c r3 =>
              cases r3 with
              | nil => simp [Src.ArrOp.eval, hA]
              | cons _ _ => simp [Src.ArrOp.eval]
      obtain ⟨fs, hfs⟩ := hsome
      obtain ⟨r, m, b, hc, hk⟩ := pmodel_asArr_loc hfs
      exact h l r m b hc hk
  | append =>
    cases vs with
    | nil => trivial
    | cons a r1 =>
      cases r1 with
      | nil => trivial
      | cons b r2 =>
        cases r2 with
        | cons _ _ => trivial
        | nil =>
          constructor
          · intro l ha; subst ha
            cases hA : (Own.pmodel H lc).asArr (.val (.loc l)) with
            | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA])
            | some fs => obtain ⟨r, m, bd, hc, hk⟩ := pmodel_asArr_loc hA; exact h l r m bd hc hk
          · intro l hb; subst hb
            cases hA : (Own.pmodel H lc).asArr (.val a) with
            | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA])
            | some _ =>
              cases hB : (Own.pmodel H lc).asArr (.val (.loc l)) with
              | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA, hB])
              | some fs => obtain ⟨r, m, bd, hc, hk⟩ := pmodel_asArr_loc hB; exact h l r m bd hc hk
  | copySlice =>
    cases vs with
    | nil => trivial
    | cons src r1 =>
      cases r1 with
      | nil => trivial
      | cons i1 r2 =>
        cases r2 with
        | nil => trivial
        | cons dst r3 =>
          cases r3 with
          | nil => trivial
          | cons i2 r4 =>
            cases r4 with
            | nil => trivial
            | cons len r5 =>
              cases r5 with
              | cons _ _ => trivial
              | nil =>
                constructor
                · intro l hs; subst hs
                  cases hA : (Own.pmodel H lc).asArr (.val (.loc l)) with
                  | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA])
                  | some fs => obtain ⟨r, m, bd, hc, hk⟩ := pmodel_asArr_loc hA; exact h l r m bd hc hk
                · intro l hd; subst hd
                  cases hA : (Own.pmodel H lc).asArr (.val src) with
                  | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA])
                  | some _ =>
                    cases h1 : (Own.pmodel H lc).asNat (.val i1) with
                    | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA, h1])
                    | some _ =>
                      cases hB : (Own.pmodel H lc).asArr (.val (.loc l)) with
                      | none => exfalso; exact hne (by simp [Src.ArrOp.eval, hA, h1, hB])
                      | some fs => obtain ⟨r, m, bd, hc, hk⟩ := pmodel_asArr_loc hB; exact h l r m bd hc hk

/-- Unified heap invariant for the boxed-array deep-uniqueness route (`ArrHeapState` + `AllBoxedHeap`). -/
structure DeepArrHeapState (P : Program) (pairs : List (Nat × Cfg.Fun))
    (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  arr : ArrHeapState P pairs H addresses mem external roots context base bump limit regionBytes slots lists
  boxed : AllBoxedHeap H addresses mem

/-! ## Section 3: Count-Free `freeDeepArr` & Dynamic `decArr` Marker Steps -/

/-- Execute `freeDeepArrWrapperFunc` + `Rt.Rc.Gen.freeDeepArr` in any program holding both at
`(layoutOf P)`'s indices, when the value being dropped satisfies `PureUniqueTokens H [value]`.
Needs only `ArrHeapState`: packed arrays have no children and are freed as leaves, so no heap-wide
array-kind assumption is involved. Live array cells keep their header tags (`LiveTagPreserved`). -/
theorem freeDeepArr_wrapper_step_local {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {value : Own.RVal} {rest : List Own.RVal}
    {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {dst : Lir.VReg} {caller : Lir.Frame} {callers : List Lir.Frame}
    (hwf : lp.funcs[(layoutOf P).freeDeepArrWrapper]? =
      some (freeDeepArrWrapperFunc (layoutOf P).freeDeepArrProc))
    (hpf : lp.funcs[(layoutOf P).freeDeepArrProc]? = some Rt.Rc.Gen.freeDeepArr)
    (hstate : ArrHeapState P pairs H addresses mem external (value :: rest)
      context base bump limit regionBytes slots lists)
    (hw : valueWord addresses value = some word)
    (hpu : Rt.Rc.Gen.PureUniqueTokens H [value])
    (hdst : caller.dsts = [dst]) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      ArrHeapState P pairs H' addresses mem' external rest
        context base bump limit regionBytes slots' lists' ∧
      LiveTagPreserved H' addresses mem mem' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context,
          stack := ({ fn := (layoutOf P).freeDeepArrWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word } : Lir.Frame) :: caller :: callers }
        charges
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers } := by
  have hreadyEq : UnifiedAllocatorReady H addresses mem
      (fun l => Own.Rc.holdRoots external rest l + refsIn l [value])
      context base bump limit slots lists := by
    have hr := hstate.ready
    have hext : Own.Rc.holdRoots external (value :: rest) =
        fun l => Own.Rc.holdRoots external rest l + refsIn l [value] := by
      funext l; simp [Own.Rc.holdRoots, refsIn]; omega
    rwa [hext] at hr
  let wrapEnv : Lir.Env := ({} : Lir.Env).insert 0 word
  let wrapFr0 : Lir.Frame := { fn := (layoutOf P).freeDeepArrWrapper, label := 0, pos := 0, env := wrapEnv }
  let wrapFr1 : Lir.Frame := { fn := (layoutOf P).freeDeepArrWrapper, label := 0, pos := 1, env := wrapEnv, dsts := [] }
  let procFr0 : Lir.Frame := { fn := (layoutOf P).freeDeepArrProc, label := 0, pos := 0, env := decArrEnv word }
  have hwb0 : (freeDeepArrWrapperFunc (layoutOf P).freeDeepArrProc).blocks[0]? =
      some { body := #[.call [] (layoutOf P).freeDeepArrProc [.v 0]], term := .ret [.imm 1] } := rfl
  have hcall : Lir.semStep lp { mem, ctx := context, stack := wrapFr0 :: caller :: callers } =
      .next { mem, ctx := context, stack := procFr0 :: wrapFr1 :: caller :: callers } true := by
    apply Lir.semStep_next.mpr
    have hpar : Rt.Rc.Gen.freeDeepArr.params = [0] := rfl
    exact Lir.step_call (vs := [word]) hwf hwb0 (by simp [wrapFr0]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, wrapFr0, wrapEnv])
      (by simp [Lir.enter, hpf, hpar, Lir.bindParams, procFr0, decArrEnv])
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', hstar, _, htag⟩ :=
    Rt.Rc.Gen.freeDeepArr_caller_complete_frame hreadyEq word hw hpu
      lp (layoutOf P).freeDeepArrProc hpf wrapFr1 (caller :: callers) rfl
  let caller' : Lir.Frame := { caller with env := caller.env.insert dst 1, dsts := [] }
  have hret : Lir.semStep lp { mem := mem', ctx := context, stack := wrapFr1 :: caller :: callers } =
      .next { mem := mem', ctx := context, stack := caller' :: callers } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term hwf hwb0 rfl]
    simp [Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams, caller']
  have hbalVal : Balance H (Own.Rc.holdRoots external rest) [value] := fun l => by
    have := hreadyEq.idle.balance l
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at this ⊢
    omega
  obtain ⟨H'', hdrop'', _, hHok''⟩ := Own.Rc.dropAll_heapOk H [value] hbalVal hstate.ordered
  have hHok' : Own.Rc.HeapOk H' := by
    have heq : H'' = H' := Option.some.inj (hdrop''.symm.trans hdrop)
    exact heq ▸ hHok''
  have hcomp' : ArrHeapCtorOk (arrTablesOf P pairs) H' := hstate.compatible.dropAll H [value] hdrop
  refine ⟨H', mem', slots', lists', 1 + charges, hdrop,
    ⟨hready', hHok', hcomp', hstate.extent⟩, htag, ?_⟩
  have htotal := (Sem.Star.charge hcall hstar).trans (Sem.Star.free hret (.refl _))
  simpa [Nat.add_comm] using htotal

/-- Execute `freeDeepArrWrapperFunc` + `Rt.Rc.Gen.freeDeepArr` on `deepArrStage` when the
value being dropped satisfies `PureUniqueTokens H [value]` (from `Own.Plain.DeepUniqVal`). -/
theorem freeDeepArr_wrapper_step {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {sites : DropDeep.ProgramSites} {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {value : Own.RVal} {rest : List Own.RVal}
    {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {dst : Lir.VReg} {caller : Lir.Frame} {callers : List Lir.Frame}
    (hstate : DeepArrHeapState P pairs H addresses mem external (value :: rest)
      context base bump limit regionBytes slots lists)
    (hw : valueWord addresses value = some word)
    (hpu : Rt.Rc.Gen.PureUniqueTokens H [value])
    (hdst : caller.dsts = [dst]) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      DeepArrHeapState P pairs H' addresses mem' external rest
        context base bump limit regionBytes slots' lists' ∧
      Sem.Star (Lir.semStep (deepArrStage P sites source main ll))
        { mem, ctx := context,
          stack := ({ fn := (layoutOf P).freeDeepArrWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word } : Lir.Frame) :: caller :: callers }
        charges
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers } := by
  obtain ⟨H', mem', slots', lists', charges, hdrop, harr', htag, hstar⟩ :=
    freeDeepArr_wrapper_step_local (deepArrStage_freeDeepArrWrapper P sites source main ll)
      (deepArrStage_freeDeepArrProc P sites source main ll) hstate.arr hw hpu hdst
  have hbox' : AllBoxedHeap H' addresses mem' :=
    hstate.boxed.of_liveTagPreserved (dropAll_size hdrop) (LiveBack.of_dropAll H [value] hdrop) htag
  exact ⟨H', mem', slots', lists', charges, hdrop, ⟨harr', hbox'⟩, hstar⟩

/-- Execute `decrementWrapper` + `Rt.Rc.Gen.decArr` on `deepArrStage` for any dynamic drop site. -/
theorem decArr_wrapper_step {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {sites : DropDeep.ProgramSites} {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {value : Own.RVal} {rest : List Own.RVal}
    {word context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {dst : Lir.VReg} {caller : Lir.Frame} {callers : List Lir.Frame}
    (hstate : DeepArrHeapState P pairs H addresses mem external (value :: rest)
      context base bump limit regionBytes slots lists)
    (hw : valueWord addresses value = some word)
    (hdst : caller.dsts = [dst]) :
    ∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      DeepArrHeapState P pairs H' addresses mem' external rest
        context base bump limit regionBytes slots' lists' ∧
      Sem.Star (Lir.semStep (deepArrStage P sites source main ll))
        { mem, ctx := context,
          stack := ({ fn := (layoutOf P).decWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word } : Lir.Frame) :: caller :: callers }
        charges
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers } := by
  let lp := deepArrStage P sites source main ll
  have hwf : lp.funcs[(layoutOf P).decWrapper]? =
      some (decrementWrapper (layoutOf P).decProc) :=
    deepArrStage_decWrapper P sites source main ll
  have hpf : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
    deepArrStage_decProc P sites source main ll
  have hreadyEq : UnifiedAllocatorReady H addresses mem
      (fun l => Own.Rc.holdRoots external rest l + refsIn l [value])
      context base bump limit slots lists := by
    have hr := hstate.arr.ready
    have hext : Own.Rc.holdRoots external (value :: rest) =
        fun l => Own.Rc.holdRoots external rest l + refsIn l [value] := by
      funext l; simp [Own.Rc.holdRoots, refsIn]; omega
    rwa [hext] at hr
  let wrapEnv : Lir.Env := ({} : Lir.Env).insert 0 word
  let wrapFr0 : Lir.Frame := { fn := (layoutOf P).decWrapper, label := 0, pos := 0, env := wrapEnv }
  let wrapFr1 : Lir.Frame := { fn := (layoutOf P).decWrapper, label := 0, pos := 1, env := wrapEnv, dsts := [] }
  let procFr0 : Lir.Frame := { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word }
  have hcall : Lir.semStep lp { mem, ctx := context, stack := wrapFr0 :: caller :: callers } =
      .next { mem, ctx := context, stack := procFr0 :: wrapFr1 :: caller :: callers } true := by
    apply Lir.semStep_next.mpr
    have hwb0 : (decrementWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    have hpar : Rt.Rc.Gen.decArr.params = [0] := rfl
    exact Lir.step_call (vs := [word]) hwf hwb0 (by simp [wrapFr0]) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, wrapFr0, wrapEnv])
      (by simp [Lir.enter, hpf, hpar, Lir.bindParams, procFr0, decArrEnv])
  obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, htag, hret0⟩ :=
    decArr_release_unified_tags hpf hreadyEq hw
  have hstar := hret0 wrapFr1 (caller :: callers) rfl
  let caller' : Lir.Frame := { caller with env := caller.env.insert dst 1, dsts := [] }
  have hret : Lir.semStep lp { mem := mem', ctx := context, stack := wrapFr1 :: caller :: callers } =
      .next { mem := mem', ctx := context, stack := caller' :: callers } false := by
    apply Lir.semStep_next.mpr
    have hwb0 : (decrementWrapper (layoutOf P).decProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
    rw [Lir.step_term hwf hwb0 rfl]
    simp [Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams, caller']
  have hbalVal : Balance H (Own.Rc.holdRoots external rest) [value] := fun l => by
    have := hreadyEq.idle.balance l
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at this ⊢
    omega
  obtain ⟨H'', hdrop'', _, hHok''⟩ := Own.Rc.dropAll_heapOk H [value] hbalVal hstate.arr.ordered
  have hHok' : Own.Rc.HeapOk H' := by
    have heq : H'' = H' := Option.some.inj (hdrop''.symm.trans hdrop)
    exact heq ▸ hHok''
  have hcomp' : ArrHeapCtorOk (arrTablesOf P pairs) H' := hstate.arr.compatible.dropAll H [value] hdrop
  have hbox' : AllBoxedHeap H' addresses mem' :=
    hstate.boxed.of_liveTagPreserved (dropAll_size hdrop) (LiveBack.of_dropAll H [value] hdrop) htag
  refine ⟨H', mem', slots', lists', 1 + charges, hdrop,
    ⟨⟨hready', hHok', hcomp', hstate.arr.extent⟩, hbox'⟩, ?_⟩
  have htotal := (Sem.Star.charge hcall hstar).trans (Sem.Star.free hret (.refl _))
  simpa [Nat.add_comm] using htotal

end IxCC.Cfg.Rc.Proof.Deep
