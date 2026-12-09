import Aiur.Generic.LawfulBEq
import IxCCAiur.BigNatWholeProof
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink

/-! # Certified 5-Linker Preservation (`hRunSub`) & Composed Backward Simulation (`H8` / `C2b-2`)

Closes Audit Gap `H8` (`C2b-2`) between the 5 post-lowering intrinsic linkers executed by
`Driver.applyTypedOptsCheckedWithTrace` (`CompressionIntrinsics` → `KernelPrimLink` →
`BytesPrimLink` → `CodecPrimLink` → `ContainerPrimLink`) and the `IxVMCertChain` soundness
headlines (`ixvmC_sound_inlineFuse` / `ixvmC_sound_inlineFuse_except`):

1. **Exact `inlineOps := false` Unbound-Function Preservation (`certifiedLinkFns_preserves_unbound`,
   `certifiedLinkFns_hRunSub`)**:
   With `inlineOps := true`, the linkers rewrite call sites inside *unbound* functions, which
   invalidates `hRunSub` (`∀ g ∈ lpOrig.program.functions, isUnboundFnName boundFids g.name →
   g ∈ lpRun.program.functions`). With `inlineOps := false` and `pruneRoots := none` (certified
   link mode, leaving inlining of `isInline := true` bound chips to `Aiur.Inlining`), every
   `lower*Expr` is the exact identity and every unbound function `g ∈ lpOrig.program.functions`
   is preserved verbatim in `lpRun.program.functions` across all 5 linkers.
2. **Decidable `checkRunSub` Checker & Soundness (`runSub_of_checkRunSub`)**:
   Executable Boolean checker verifying `hRunSub` directly between any `(lpOrig, lpRun)` pair
   (together with exact structural equality `fnEq` backed by `Aiur.Generic.LawfulBEq` and
   per-function diagnostics `missingUnboundFns`).
3. **Legacy 5-Linker Backward Simulation (`LinkPassesBundle`, DEPRECATED — `S5-15`)**:
   Retained only for historical axiom-fence compatibility; has zero external callers and
   depends on the legacy `cfg.enums = []` `*LowerBridge` interfaces superseded by
   `Sq5PrimLinkBridges`'s non-vacuous enum-preserving bridges (`S5-12`, `S5-13`, `S5-06`).
   The certified driver path in `Driver.applyTypedOptsCheckedWithTrace` executes
   `certifiedLinkFns` directly (Section 1) and discharges `hRunSub` via
   `certifiedLinkFns_preserves_unbound` / `certifiedLinkFns_hRunSub` / `checkRunSub` (Sections 1–2).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.LinkPasses

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (FunId)
open IxCC.AiurBackend.Lower (Expr Pat Fn qualified entryName funName)
open IxCC.AiurBackend.PtrEqReflect (slowFunName)
open IxCC.AiurBackend.BigNatWholeProof (isUnboundFnName)

/-! ## Section 1: Exact `inlineOps := false` Identity & Unbound-Function Preservation -/

section NoInlinePreservation

private theorem find?_eq_none_of_forall_false {α : Type} {xs : List α} {p : α → Bool}
    (h : ∀ x ∈ xs, p x = false) : xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, h a List.mem_cons_self]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem find?_filter_eq_none {α : Type} {xs : List α} {q p : α → Bool}
    (h : ∀ x ∈ xs, p x = false) : (xs.filter q).find? p = none :=
  find?_eq_none_of_forall_false fun x hx => h x (List.mem_of_mem_filter hx)

/-! ### 1.1 `CompressionIntrinsics` (`inlineOps = false`) -/

mutual

theorem lowerCompressionExpr_noInline (bindings : List CompressionIntrinsics.CompressionBinding) :
    ∀ (e : Expr), CompressionIntrinsics.lowerCompressionExpr bindings false e = e
  | .call nm targs xs => by
    simp only [CompressionIntrinsics.lowerCompressionExpr,
      CompressionIntrinsics.lowerCompressionCall, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [lowerCompressionExprList_noInline bindings xs]
  | .tuple xs => congrArg Aiur.Generic.Expr.tuple (lowerCompressionExprList_noInline bindings xs)
  | .array xs => congrArg Aiur.Generic.Expr.array (lowerCompressionExprList_noInline bindings xs)
  | .construct ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.construct ty targs nm) (lowerCompressionExprList_noInline bindings xs)
  | .constructAs ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.constructAs ty targs nm) (lowerCompressionExprList_noInline bindings xs)
  | .record ty fs => congrArg (Aiur.Generic.Expr.record ty) (lowerCompressionExprList_noInline bindings fs)
  | .update ty fs => congrArg (Aiur.Generic.Expr.update ty) (lowerCompressionExprList_noInline bindings fs)
  | .builtin op xs => congrArg (Aiur.Generic.Expr.builtin op) (lowerCompressionExprList_noInline bindings xs)
  | .repeat x n => congrArg (Aiur.Generic.Expr.repeat · n) (lowerCompressionExpr_noInline bindings x)
  | .index x i => congrArg (Aiur.Generic.Expr.index · i) (lowerCompressionExpr_noInline bindings x)
  | .slice x a b => congrArg (Aiur.Generic.Expr.slice · a b) (lowerCompressionExpr_noInline bindings x)
  | .member x f => congrArg (Aiur.Generic.Expr.member · f) (lowerCompressionExpr_noInline bindings x)
  | .project x i => congrArg (Aiur.Generic.Expr.project · i) (lowerCompressionExpr_noInline bindings x)
  | .store x => congrArg Aiur.Generic.Expr.store (lowerCompressionExpr_noInline bindings x)
  | .load x => congrArg Aiur.Generic.Expr.load (lowerCompressionExpr_noInline bindings x)
  | .hint ty x ch => congrArg (Aiur.Generic.Expr.hint ty · ch) (lowerCompressionExpr_noInline bindings x)
  | .neg x => congrArg Aiur.Generic.Expr.neg (lowerCompressionExpr_noInline bindings x)
  | .binary op x y => by
    simp only [CompressionIntrinsics.lowerCompressionExpr,
      lowerCompressionExpr_noInline bindings x, lowerCompressionExpr_noInline bindings y]
  | .letValue p x b => by
    simp only [CompressionIntrinsics.lowerCompressionExpr,
      lowerCompressionExpr_noInline bindings x, lowerCompressionExpr_noInline bindings b]
  | .matchValue s arms => by
    simp only [CompressionIntrinsics.lowerCompressionExpr,
      lowerCompressionExpr_noInline bindings s, lowerCompressionArms_noInline bindings arms]
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
termination_by e => sizeOf e

theorem lowerCompressionExprList_noInline
    (bindings : List CompressionIntrinsics.CompressionBinding) :
    ∀ (xs : List Expr), CompressionIntrinsics.lowerCompressionExprList bindings false xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [CompressionIntrinsics.lowerCompressionExprList,
      lowerCompressionExpr_noInline bindings x, lowerCompressionExprList_noInline bindings xs]
termination_by xs => sizeOf xs

theorem lowerCompressionArms_noInline
    (bindings : List CompressionIntrinsics.CompressionBinding) :
    ∀ (arms : List (Pat × Expr)),
      CompressionIntrinsics.lowerCompressionArms bindings false arms = arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [CompressionIntrinsics.lowerCompressionArms,
      lowerCompressionExpr_noInline bindings b, lowerCompressionArms_noInline bindings rest]
termination_by arms => sizeOf arms

end

theorem lowerCompressionFn_unbound_noInline
    (bindings : List CompressionIntrinsics.CompressionBinding) (g : Fn)
    (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc)
    (byteListAsStream : Bool)
    (hunb : bindings.find? (·.fnName == g.name) = none) :
    CompressionIntrinsics.lowerCompressionFn bindings false g enums objBL byteListAsStream = g := by
  unfold CompressionIntrinsics.lowerCompressionFn
  rw [hunb, lowerCompressionExpr_noInline]

theorem mem_lowerCompressionOps_unbound
    {cfg : CompressionIntrinsics.CompressionConfig} {fns : List Fn} {g : Fn}
    (hNoInl : cfg.inlineOps = false) (hNoPrune : cfg.pruneRoots = none)
    (hg : g ∈ fns) (hunb : ∀ b ∈ cfg.bindings, b.fnName ≠ g.name) :
    g ∈ CompressionIntrinsics.lowerCompressionOps cfg fns := by
  unfold CompressionIntrinsics.lowerCompressionOps CompressionIntrinsics.lowerCompressionOpsCore
  rw [hNoPrune, hNoInl]
  dsimp only
  split
  · exact hg
  · apply List.mem_append_left
    have hfind :
        (cfg.bindings.filter (fun b => CompressionIntrinsics.compressionOpEnabled cfg b.op)).find?
          (·.fnName == g.name) = none :=
      find?_filter_eq_none fun b hb => beq_false_of_ne (hunb b hb)
    have heq := lowerCompressionFn_unbound_noInline
      (cfg.bindings.filter (fun b => CompressionIntrinsics.compressionOpEnabled cfg b.op))
      g cfg.enums
      (CompressionIntrinsics.inferObjByteListDesc? cfg.enums fns
        ((cfg.bindings.filter (fun b => CompressionIntrinsics.compressionOpEnabled cfg b.op)).map
          fun b => (b.fnName, b.op)))
      false hfind
    exact List.mem_map.mpr ⟨g, hg, heq⟩

/-! ### 1.2 `KernelPrimLink` (`inlineOps = false`) -/

mutual

theorem lowerKernelPrimExpr_noInline (bindings : List KernelPrimLink.KernelPrimBinding) :
    ∀ (e : Expr), KernelPrimLink.lowerKernelPrimExpr bindings false e = e
  | .call nm targs xs => by
    simp only [KernelPrimLink.lowerKernelPrimExpr, KernelPrimLink.lowerKernelPrimCall,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [lowerKernelPrimExprList_noInline bindings xs]
  | .tuple xs => congrArg Aiur.Generic.Expr.tuple (lowerKernelPrimExprList_noInline bindings xs)
  | .array xs => congrArg Aiur.Generic.Expr.array (lowerKernelPrimExprList_noInline bindings xs)
  | .construct ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.construct ty targs nm) (lowerKernelPrimExprList_noInline bindings xs)
  | .constructAs ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.constructAs ty targs nm) (lowerKernelPrimExprList_noInline bindings xs)
  | .record ty fs => congrArg (Aiur.Generic.Expr.record ty) (lowerKernelPrimExprList_noInline bindings fs)
  | .update ty fs => congrArg (Aiur.Generic.Expr.update ty) (lowerKernelPrimExprList_noInline bindings fs)
  | .builtin op xs => congrArg (Aiur.Generic.Expr.builtin op) (lowerKernelPrimExprList_noInline bindings xs)
  | .repeat x n => congrArg (Aiur.Generic.Expr.repeat · n) (lowerKernelPrimExpr_noInline bindings x)
  | .index x i => congrArg (Aiur.Generic.Expr.index · i) (lowerKernelPrimExpr_noInline bindings x)
  | .slice x a b => congrArg (Aiur.Generic.Expr.slice · a b) (lowerKernelPrimExpr_noInline bindings x)
  | .member x f => congrArg (Aiur.Generic.Expr.member · f) (lowerKernelPrimExpr_noInline bindings x)
  | .project x i => congrArg (Aiur.Generic.Expr.project · i) (lowerKernelPrimExpr_noInline bindings x)
  | .store x => congrArg Aiur.Generic.Expr.store (lowerKernelPrimExpr_noInline bindings x)
  | .load x => congrArg Aiur.Generic.Expr.load (lowerKernelPrimExpr_noInline bindings x)
  | .hint ty x ch => congrArg (Aiur.Generic.Expr.hint ty · ch) (lowerKernelPrimExpr_noInline bindings x)
  | .neg x => congrArg Aiur.Generic.Expr.neg (lowerKernelPrimExpr_noInline bindings x)
  | .binary op x y => by
    simp only [KernelPrimLink.lowerKernelPrimExpr,
      lowerKernelPrimExpr_noInline bindings x, lowerKernelPrimExpr_noInline bindings y]
  | .letValue p x b => by
    simp only [KernelPrimLink.lowerKernelPrimExpr,
      lowerKernelPrimExpr_noInline bindings x, lowerKernelPrimExpr_noInline bindings b]
  | .matchValue s arms => by
    simp only [KernelPrimLink.lowerKernelPrimExpr,
      lowerKernelPrimExpr_noInline bindings s, lowerKernelPrimArms_noInline bindings arms]
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
termination_by e => sizeOf e

theorem lowerKernelPrimExprList_noInline (bindings : List KernelPrimLink.KernelPrimBinding) :
    ∀ (xs : List Expr), KernelPrimLink.lowerKernelPrimExprList bindings false xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [KernelPrimLink.lowerKernelPrimExprList,
      lowerKernelPrimExpr_noInline bindings x, lowerKernelPrimExprList_noInline bindings xs]
termination_by xs => sizeOf xs

theorem lowerKernelPrimArms_noInline (bindings : List KernelPrimLink.KernelPrimBinding) :
    ∀ (arms : List (Pat × Expr)),
      KernelPrimLink.lowerKernelPrimArms bindings false arms = arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [KernelPrimLink.lowerKernelPrimArms,
      lowerKernelPrimExpr_noInline bindings b, lowerKernelPrimArms_noInline bindings rest]
termination_by arms => sizeOf arms

end

theorem lowerKernelPrimFn_unbound_noInline
    (bindings : List KernelPrimLink.KernelPrimBinding) (g : Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (hunb : bindings.find? (·.fnName == g.name) = none) :
    KernelPrimLink.lowerKernelPrimFn bindings false g enums = g := by
  unfold KernelPrimLink.lowerKernelPrimFn
  rw [hunb, lowerKernelPrimExpr_noInline]

theorem mem_lowerKernelPrimOps_unbound
    {cfg : KernelPrimLink.KernelPrimConfig} {fns : List Fn} {g : Fn}
    (hNoInl : cfg.inlineOps = false) (hNoPrune : cfg.pruneRoots = none)
    (hg : g ∈ fns) (hunb : ∀ b ∈ cfg.bindings, b.fnName ≠ g.name) :
    g ∈ KernelPrimLink.lowerKernelPrimOps cfg fns := by
  unfold KernelPrimLink.lowerKernelPrimOps KernelPrimLink.lowerKernelPrimOpsCore
  rw [hNoPrune, hNoInl]
  dsimp only
  split
  · exact hg
  · apply List.mem_append_left
    have hfind :
        (KernelPrimLink.activeKernelPrimBindings cfg).find? (·.fnName == g.name) = none := by
      unfold KernelPrimLink.activeKernelPrimBindings
      exact find?_filter_eq_none fun b hb => beq_false_of_ne (hunb b hb)
    have heq := lowerKernelPrimFn_unbound_noInline
      (KernelPrimLink.activeKernelPrimBindings cfg) g cfg.enums hfind
    exact List.mem_map.mpr ⟨g, hg, heq⟩

/-! ### 1.3 `BytesPrimLink` (`inlineOps = false`) -/

mutual

theorem lowerBytesPrimExpr_noInline (bindings : List BytesPrimLink.BytesPrimBinding) :
    ∀ (e : Expr), BytesPrimLink.lowerBytesPrimExpr bindings false e = e
  | .call nm targs xs => by
    simp only [BytesPrimLink.lowerBytesPrimExpr, BytesPrimLink.lowerBytesPrimCall,
      Bool.false_eq_true, ↓reduceIte]
    rw [lowerBytesPrimExprList_noInline bindings xs]
  | .tuple xs => congrArg Aiur.Generic.Expr.tuple (lowerBytesPrimExprList_noInline bindings xs)
  | .array xs => congrArg Aiur.Generic.Expr.array (lowerBytesPrimExprList_noInline bindings xs)
  | .construct ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.construct ty targs nm) (lowerBytesPrimExprList_noInline bindings xs)
  | .constructAs ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.constructAs ty targs nm) (lowerBytesPrimExprList_noInline bindings xs)
  | .record ty fs => congrArg (Aiur.Generic.Expr.record ty) (lowerBytesPrimExprList_noInline bindings fs)
  | .update ty fs => congrArg (Aiur.Generic.Expr.update ty) (lowerBytesPrimExprList_noInline bindings fs)
  | .builtin op xs => congrArg (Aiur.Generic.Expr.builtin op) (lowerBytesPrimExprList_noInline bindings xs)
  | .repeat x n => congrArg (Aiur.Generic.Expr.repeat · n) (lowerBytesPrimExpr_noInline bindings x)
  | .index x i => congrArg (Aiur.Generic.Expr.index · i) (lowerBytesPrimExpr_noInline bindings x)
  | .slice x a b => congrArg (Aiur.Generic.Expr.slice · a b) (lowerBytesPrimExpr_noInline bindings x)
  | .member x f => congrArg (Aiur.Generic.Expr.member · f) (lowerBytesPrimExpr_noInline bindings x)
  | .project x i => congrArg (Aiur.Generic.Expr.project · i) (lowerBytesPrimExpr_noInline bindings x)
  | .store x => congrArg Aiur.Generic.Expr.store (lowerBytesPrimExpr_noInline bindings x)
  | .load x => congrArg Aiur.Generic.Expr.load (lowerBytesPrimExpr_noInline bindings x)
  | .hint ty x ch => congrArg (Aiur.Generic.Expr.hint ty · ch) (lowerBytesPrimExpr_noInline bindings x)
  | .neg x => congrArg Aiur.Generic.Expr.neg (lowerBytesPrimExpr_noInline bindings x)
  | .binary op x y => by
    simp only [BytesPrimLink.lowerBytesPrimExpr,
      lowerBytesPrimExpr_noInline bindings x, lowerBytesPrimExpr_noInline bindings y]
  | .letValue p x b => by
    simp only [BytesPrimLink.lowerBytesPrimExpr,
      lowerBytesPrimExpr_noInline bindings x, lowerBytesPrimExpr_noInline bindings b]
  | .matchValue s arms => by
    simp only [BytesPrimLink.lowerBytesPrimExpr,
      lowerBytesPrimExpr_noInline bindings s, lowerBytesPrimArms_noInline bindings arms]
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
termination_by e => sizeOf e

theorem lowerBytesPrimExprList_noInline (bindings : List BytesPrimLink.BytesPrimBinding) :
    ∀ (xs : List Expr), BytesPrimLink.lowerBytesPrimExprList bindings false xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [BytesPrimLink.lowerBytesPrimExprList,
      lowerBytesPrimExpr_noInline bindings x, lowerBytesPrimExprList_noInline bindings xs]
termination_by xs => sizeOf xs

theorem lowerBytesPrimArms_noInline (bindings : List BytesPrimLink.BytesPrimBinding) :
    ∀ (arms : List (Pat × Expr)),
      BytesPrimLink.lowerBytesPrimArms bindings false arms = arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [BytesPrimLink.lowerBytesPrimArms,
      lowerBytesPrimExpr_noInline bindings b, lowerBytesPrimArms_noInline bindings rest]
termination_by arms => sizeOf arms

end

theorem lowerBytesPrimFn_unbound_noInline
    (bindings : List BytesPrimLink.BytesPrimBinding) (g : Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (useIxvmStreamAdapters : Bool := false)
    (hunb : bindings.find? (·.fnName == g.name) = none) :
    BytesPrimLink.lowerBytesPrimFn bindings false g enums useIxvmStreamAdapters = g := by
  unfold BytesPrimLink.lowerBytesPrimFn
  rw [hunb, lowerBytesPrimExpr_noInline]

theorem mem_lowerBytesPrimOps_unbound
    {cfg : BytesPrimLink.BytesPrimConfig} {fns : List Fn} {g : Fn}
    (hNoInl : cfg.inlineOps = false) (hNoPrune : cfg.pruneRoots = none)
    (hg : g ∈ fns) (hunb : ∀ b ∈ cfg.bindings, b.fnName ≠ g.name) :
    g ∈ BytesPrimLink.lowerBytesPrimOps cfg fns := by
  unfold BytesPrimLink.lowerBytesPrimOps BytesPrimLink.lowerBytesPrimOpsCore
  rw [hNoPrune, hNoInl]
  dsimp only
  split
  · exact hg
  · have hfind :
        (BytesPrimLink.activeBytesPrimBindings cfg).find? (·.fnName == g.name) = none := by
      unfold BytesPrimLink.activeBytesPrimBindings
      exact find?_filter_eq_none fun b hb => beq_false_of_ne (hunb b hb)
    have heq := lowerBytesPrimFn_unbound_noInline
      (BytesPrimLink.activeBytesPrimBindings cfg) g cfg.enums cfg.useIxvmStreamAdapters hfind
    have hmem : g ∈ fns.map (fun f => BytesPrimLink.lowerBytesPrimFn
        (BytesPrimLink.activeBytesPrimBindings cfg) false f cfg.enums cfg.useIxvmStreamAdapters) :=
      List.mem_map.mpr ⟨g, hg, heq⟩
    split
    · exact List.mem_append_left _ hmem
    · exact hmem

/-! ### 1.4 `CodecPrimLink` (`inlineOps = false`) -/

mutual

theorem lowerCodecPrimExpr_noInline (bindings : List CodecPrimLink.CodecPrimBinding) :
    ∀ (e : Expr), CodecPrimLink.lowerCodecPrimExpr bindings false e = e
  | .call nm targs xs => by
    simp only [CodecPrimLink.lowerCodecPrimExpr, CodecPrimLink.lowerCodecPrimCall,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [lowerCodecPrimExprList_noInline bindings xs]
  | .tuple xs => congrArg Aiur.Generic.Expr.tuple (lowerCodecPrimExprList_noInline bindings xs)
  | .array xs => congrArg Aiur.Generic.Expr.array (lowerCodecPrimExprList_noInline bindings xs)
  | .construct ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.construct ty targs nm) (lowerCodecPrimExprList_noInline bindings xs)
  | .constructAs ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.constructAs ty targs nm) (lowerCodecPrimExprList_noInline bindings xs)
  | .record ty fs => congrArg (Aiur.Generic.Expr.record ty) (lowerCodecPrimExprList_noInline bindings fs)
  | .update ty fs => congrArg (Aiur.Generic.Expr.update ty) (lowerCodecPrimExprList_noInline bindings fs)
  | .builtin op xs => congrArg (Aiur.Generic.Expr.builtin op) (lowerCodecPrimExprList_noInline bindings xs)
  | .repeat x n => congrArg (Aiur.Generic.Expr.repeat · n) (lowerCodecPrimExpr_noInline bindings x)
  | .index x i => congrArg (Aiur.Generic.Expr.index · i) (lowerCodecPrimExpr_noInline bindings x)
  | .slice x a b => congrArg (Aiur.Generic.Expr.slice · a b) (lowerCodecPrimExpr_noInline bindings x)
  | .member x f => congrArg (Aiur.Generic.Expr.member · f) (lowerCodecPrimExpr_noInline bindings x)
  | .project x i => congrArg (Aiur.Generic.Expr.project · i) (lowerCodecPrimExpr_noInline bindings x)
  | .store x => congrArg Aiur.Generic.Expr.store (lowerCodecPrimExpr_noInline bindings x)
  | .load x => congrArg Aiur.Generic.Expr.load (lowerCodecPrimExpr_noInline bindings x)
  | .hint ty x ch => congrArg (Aiur.Generic.Expr.hint ty · ch) (lowerCodecPrimExpr_noInline bindings x)
  | .neg x => congrArg Aiur.Generic.Expr.neg (lowerCodecPrimExpr_noInline bindings x)
  | .binary op x y => by
    simp only [CodecPrimLink.lowerCodecPrimExpr,
      lowerCodecPrimExpr_noInline bindings x, lowerCodecPrimExpr_noInline bindings y]
  | .letValue p x b => by
    simp only [CodecPrimLink.lowerCodecPrimExpr,
      lowerCodecPrimExpr_noInline bindings x, lowerCodecPrimExpr_noInline bindings b]
  | .matchValue s arms => by
    simp only [CodecPrimLink.lowerCodecPrimExpr,
      lowerCodecPrimExpr_noInline bindings s, lowerCodecPrimArms_noInline bindings arms]
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
termination_by e => sizeOf e

theorem lowerCodecPrimExprList_noInline (bindings : List CodecPrimLink.CodecPrimBinding) :
    ∀ (xs : List Expr), CodecPrimLink.lowerCodecPrimExprList bindings false xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [CodecPrimLink.lowerCodecPrimExprList,
      lowerCodecPrimExpr_noInline bindings x, lowerCodecPrimExprList_noInline bindings xs]
termination_by xs => sizeOf xs

theorem lowerCodecPrimArms_noInline (bindings : List CodecPrimLink.CodecPrimBinding) :
    ∀ (arms : List (Pat × Expr)),
      CodecPrimLink.lowerCodecPrimArms bindings false arms = arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [CodecPrimLink.lowerCodecPrimArms,
      lowerCodecPrimExpr_noInline bindings b, lowerCodecPrimArms_noInline bindings rest]
termination_by arms => sizeOf arms

end

theorem lowerCodecPrimFn_unbound_noInline
    (bindings : List CodecPrimLink.CodecPrimBinding) (g : Fn)
    (enums : List Aiur.Generic.EnumDecl) (splitTagToU32 : Bool)
    (useIxvmStreamAdapters : Bool := false)
    (hunb : bindings.find? (·.fnName == g.name) = none) :
    CodecPrimLink.lowerCodecPrimFn bindings false g enums splitTagToU32 useIxvmStreamAdapters = g := by
  unfold CodecPrimLink.lowerCodecPrimFn
  rw [hunb, lowerCodecPrimExpr_noInline]

theorem mem_lowerCodecPrimOps_unbound
    {cfg : CodecPrimLink.CodecPrimConfig} {fns : List Fn} {g : Fn}
    (hNoInl : cfg.inlineOps = false) (hNoPrune : cfg.pruneRoots = none)
    (hg : g ∈ fns) (hunb : ∀ b ∈ cfg.bindings, b.fnName ≠ g.name) :
    g ∈ CodecPrimLink.lowerCodecPrimOps cfg fns := by
  unfold CodecPrimLink.lowerCodecPrimOps CodecPrimLink.lowerCodecPrimOpsCore
  rw [hNoPrune, hNoInl]
  dsimp only
  split
  · exact hg
  · apply List.mem_append_left
    have hfind :
        (CodecPrimLink.activeCodecPrimBindings cfg).find? (·.fnName == g.name) = none := by
      unfold CodecPrimLink.activeCodecPrimBindings
      exact find?_filter_eq_none fun b hb => beq_false_of_ne (hunb b hb)
    have heq := lowerCodecPrimFn_unbound_noInline
      (CodecPrimLink.activeCodecPrimBindings cfg) g cfg.enums cfg.splitTagToU32
      cfg.useIxvmStreamAdapters hfind
    exact List.mem_map.mpr ⟨g, hg, heq⟩

/-! ### 1.5 `ContainerPrimLink` (`inlineOps = false`) -/

mutual

theorem lowerContainerPrimExpr_noInline (bindings : List ContainerPrimLink.ContainerPrimBinding) :
    ∀ (e : Expr), ContainerPrimLink.lowerContainerPrimExpr bindings false e = e
  | .call nm targs xs => by
    simp only [ContainerPrimLink.lowerContainerPrimExpr, ContainerPrimLink.lowerContainerPrimCall,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [lowerContainerPrimExprList_noInline bindings xs]
  | .tuple xs => congrArg Aiur.Generic.Expr.tuple (lowerContainerPrimExprList_noInline bindings xs)
  | .array xs => congrArg Aiur.Generic.Expr.array (lowerContainerPrimExprList_noInline bindings xs)
  | .construct ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.construct ty targs nm) (lowerContainerPrimExprList_noInline bindings xs)
  | .constructAs ty targs nm xs =>
    congrArg (Aiur.Generic.Expr.constructAs ty targs nm) (lowerContainerPrimExprList_noInline bindings xs)
  | .record ty fs => congrArg (Aiur.Generic.Expr.record ty) (lowerContainerPrimExprList_noInline bindings fs)
  | .update ty fs => congrArg (Aiur.Generic.Expr.update ty) (lowerContainerPrimExprList_noInline bindings fs)
  | .builtin op xs => congrArg (Aiur.Generic.Expr.builtin op) (lowerContainerPrimExprList_noInline bindings xs)
  | .repeat x n => congrArg (Aiur.Generic.Expr.repeat · n) (lowerContainerPrimExpr_noInline bindings x)
  | .index x i => congrArg (Aiur.Generic.Expr.index · i) (lowerContainerPrimExpr_noInline bindings x)
  | .slice x a b => congrArg (Aiur.Generic.Expr.slice · a b) (lowerContainerPrimExpr_noInline bindings x)
  | .member x f => congrArg (Aiur.Generic.Expr.member · f) (lowerContainerPrimExpr_noInline bindings x)
  | .project x i => congrArg (Aiur.Generic.Expr.project · i) (lowerContainerPrimExpr_noInline bindings x)
  | .store x => congrArg Aiur.Generic.Expr.store (lowerContainerPrimExpr_noInline bindings x)
  | .load x => congrArg Aiur.Generic.Expr.load (lowerContainerPrimExpr_noInline bindings x)
  | .hint ty x ch => congrArg (Aiur.Generic.Expr.hint ty · ch) (lowerContainerPrimExpr_noInline bindings x)
  | .neg x => congrArg Aiur.Generic.Expr.neg (lowerContainerPrimExpr_noInline bindings x)
  | .binary op x y => by
    simp only [ContainerPrimLink.lowerContainerPrimExpr,
      lowerContainerPrimExpr_noInline bindings x, lowerContainerPrimExpr_noInline bindings y]
  | .letValue p x b => by
    simp only [ContainerPrimLink.lowerContainerPrimExpr,
      lowerContainerPrimExpr_noInline bindings x, lowerContainerPrimExpr_noInline bindings b]
  | .matchValue s arms => by
    simp only [ContainerPrimLink.lowerContainerPrimExpr,
      lowerContainerPrimExpr_noInline bindings s, lowerContainerPrimArms_noInline bindings arms]
  | .literal _ | .var _ | .global _ _ | .control _ _ => rfl
termination_by e => sizeOf e

theorem lowerContainerPrimExprList_noInline
    (bindings : List ContainerPrimLink.ContainerPrimBinding) :
    ∀ (xs : List Expr), ContainerPrimLink.lowerContainerPrimExprList bindings false xs = xs
  | [] => rfl
  | x :: xs => by
    simp only [ContainerPrimLink.lowerContainerPrimExprList,
      lowerContainerPrimExpr_noInline bindings x, lowerContainerPrimExprList_noInline bindings xs]
termination_by xs => sizeOf xs

theorem lowerContainerPrimArms_noInline
    (bindings : List ContainerPrimLink.ContainerPrimBinding) :
    ∀ (arms : List (Pat × Expr)),
      ContainerPrimLink.lowerContainerPrimArms bindings false arms = arms
  | [] => rfl
  | (p, b) :: rest => by
    simp only [ContainerPrimLink.lowerContainerPrimArms,
      lowerContainerPrimExpr_noInline bindings b, lowerContainerPrimArms_noInline bindings rest]
termination_by arms => sizeOf arms

end

theorem lowerContainerPrimFn_unbound_noInline
    (bindings : List ContainerPrimLink.ContainerPrimBinding) (g : Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (hunb : bindings.find? (·.fnName == g.name) = none) :
    ContainerPrimLink.lowerContainerPrimFn bindings false g enums = g := by
  unfold ContainerPrimLink.lowerContainerPrimFn
  rw [hunb, lowerContainerPrimExpr_noInline]

theorem mem_lowerContainerPrimOps_unbound
    {cfg : ContainerPrimLink.ContainerPrimConfig} {fns : List Fn} {g : Fn}
    (hNoInl : cfg.inlineOps = false) (hNoPrune : cfg.pruneRoots = none)
    (hg : g ∈ fns) (hunb : ∀ b ∈ cfg.bindings, b.fnName ≠ g.name) :
    g ∈ ContainerPrimLink.lowerContainerPrimOps cfg fns := by
  unfold ContainerPrimLink.lowerContainerPrimOps ContainerPrimLink.lowerContainerPrimOpsCore
  rw [hNoPrune, hNoInl]
  dsimp only
  split
  · exact hg
  · apply List.mem_append_left
    have hfind :
        (ContainerPrimLink.activeContainerPrimBindings cfg).find? (·.fnName == g.name) = none := by
      unfold ContainerPrimLink.activeContainerPrimBindings
      exact find?_filter_eq_none fun b hb => beq_false_of_ne (hunb b hb)
    have heq := lowerContainerPrimFn_unbound_noInline
      (ContainerPrimLink.activeContainerPrimBindings cfg) g cfg.enums hfind
    exact List.mem_map.mpr ⟨g, hg, heq⟩

/-! ### 1.6 Composed 5-Pass Certified Linker (`certifiedLinkFns`) & `hRunSub` Theorem -/

/-- Pure 5-pass certified linker composition (`CompressionIntrinsics` → `KernelPrimLink` →
`BytesPrimLink` → `CodecPrimLink` → `ContainerPrimLink`), forcing `inlineOps := false` and
`pruneRoots := none` on every stage and omitting whole-program `ByteList`/`OpaqueContainer`
type-elimination rewrites so every unbound lowered function is preserved verbatim. -/
def certifiedLinkFns
    (cCfg : CompressionIntrinsics.CompressionConfig)
    (kCfg : KernelPrimLink.KernelPrimConfig)
    (bCfg : BytesPrimLink.BytesPrimConfig)
    (codCfg : CodecPrimLink.CodecPrimConfig)
    (contCfg : ContainerPrimLink.ContainerPrimConfig)
    (fns : List Fn) : List Fn :=
  let f1 := CompressionIntrinsics.lowerCompressionOps
    { cCfg with inlineOps := false, pruneRoots := none } fns
  let f2 := KernelPrimLink.lowerKernelPrimOps
    { kCfg with inlineOps := false, pruneRoots := none } f1
  let f3 := BytesPrimLink.lowerBytesPrimOps
    { bCfg with inlineOps := false, pruneRoots := none } f2
  let f4 := CodecPrimLink.lowerCodecPrimOps
    { codCfg with inlineOps := false, pruneRoots := none } f3
  ContainerPrimLink.lowerContainerPrimOps
    { contCfg with inlineOps := false, pruneRoots := none } f4

/-- **5-pass unbound-function preservation (`certifiedLinkFns_preserves_unbound`)**:
every function `g ∈ fns` whose name is not bound by any of the 5 linkers survives verbatim
in `certifiedLinkFns`. -/
theorem certifiedLinkFns_preserves_unbound
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {fns : List Fn} {g : Fn} (hg : g ∈ fns)
    (hComp : ∀ b ∈ cCfg.bindings, b.fnName ≠ g.name)
    (hKern : ∀ b ∈ kCfg.bindings, b.fnName ≠ g.name)
    (hBytes : ∀ b ∈ bCfg.bindings, b.fnName ≠ g.name)
    (hCodec : ∀ b ∈ codCfg.bindings, b.fnName ≠ g.name)
    (hCont : ∀ b ∈ contCfg.bindings, b.fnName ≠ g.name) :
    g ∈ certifiedLinkFns cCfg kCfg bCfg codCfg contCfg fns := by
  unfold certifiedLinkFns
  have h1 := mem_lowerCompressionOps_unbound (cfg := { cCfg with inlineOps := false, pruneRoots := none })
    rfl rfl hg hComp
  have h2 := mem_lowerKernelPrimOps_unbound (cfg := { kCfg with inlineOps := false, pruneRoots := none })
    rfl rfl h1 hKern
  have h3 := mem_lowerBytesPrimOps_unbound (cfg := { bCfg with inlineOps := false, pruneRoots := none })
    rfl rfl h2 hBytes
  have h4 := mem_lowerCodecPrimOps_unbound (cfg := { codCfg with inlineOps := false, pruneRoots := none })
    rfl rfl h3 hCodec
  exact mem_lowerContainerPrimOps_unbound (cfg := { contCfg with inlineOps := false, pruneRoots := none })
    rfl rfl h4 hCont

/-- **Direct `hRunSub` discharge (`certifiedLinkFns_hRunSub`)**: when every binding across the 5
linkers names `funName fid` for some `fid ∈ boundFids`, `certifiedLinkFns` discharges the exact
`hRunSub` hypothesis consumed by `IxVMCertChain.ixvmC_sound_inlineFuse` and
`ixvmC_sound_inlineFuse_except`. -/
theorem certifiedLinkFns_hRunSub
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId} {fns : List Fn}
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid) :
    ∀ g ∈ fns, isUnboundFnName boundFids g.name →
      g ∈ certifiedLinkFns cCfg kCfg bCfg codCfg contCfg fns := by
  intro g hg hunb
  refine certifiedLinkFns_preserves_unbound hg ?_ ?_ ?_ ?_ ?_
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hComp b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hKern b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hBytes b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCodec b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCont b hb
    exact (hunb fid hfid).1 (heq.symm.trans hbn)

/-- **Stage-A `hRunSubStream` discharge (`certifiedLinkFns_hRunSubStream`)**: when every binding
across the 5 linkers names `funName fid` for some `fid ∈ boundFids`, applying `certifiedLinkFns`
to `fns.map (CompressionIntrinsics.rewriteByteListFn d)` preserves every unbound rewritten function
`CompressionIntrinsics.rewriteByteListFn d g` verbatim. -/
theorem certifiedLinkFns_hRunSubStream
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId} {d : WitnessIO.DataByteListDesc} {fns : List Fn}
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid) :
    ∀ g ∈ fns, g.name ∉ boundFids.map funName →
      CompressionIntrinsics.rewriteByteListFn d g ∈
        certifiedLinkFns cCfg kCfg bCfg codCfg contCfg
          (fns.map (CompressionIntrinsics.rewriteByteListFn d)) := by
  intro g hg hunb
  refine certifiedLinkFns_preserves_unbound (List.mem_map.mpr ⟨g, hg, rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hComp b hb
    exact hunb (List.mem_map.mpr ⟨fid, hfid, hbn.symm.trans heq⟩)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hKern b hb
    exact hunb (List.mem_map.mpr ⟨fid, hfid, hbn.symm.trans heq⟩)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hBytes b hb
    exact hunb (List.mem_map.mpr ⟨fid, hfid, hbn.symm.trans heq⟩)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCodec b hb
    exact hunb (List.mem_map.mpr ⟨fid, hfid, hbn.symm.trans heq⟩)
  · intro b hb heq
    obtain ⟨fid, hfid, hbn⟩ := hCont b hb
    exact hunb (List.mem_map.mpr ⟨fid, hfid, hbn.symm.trans heq⟩)

end NoInlinePreservation

/-! ## Section 2: Decidable `checkRunSub` Checker, Soundness & Diagnostics -/

section CheckRunSub

/-- Proved-injective structural equality on `Lower.Fn` (`Aiur.Generic.Function Nat`),
backed by `Aiur.Generic.LawfulBEq`. -/
def fnEq (f1 f2 : Fn) : Bool :=
  (f1.name == f2.name) &&
  (f1.typeParams == f2.typeParams) &&
  (f1.params == f2.params) &&
  (f1.result == f2.result) &&
  (f1.body == f2.body) &&
  (f1.isInline == f2.isInline)

theorem fnEq_eq {f1 f2 : Fn} (h : fnEq f1 f2 = true) : f1 = f2 := by
  cases f1; cases f2
  simp only [fnEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- Computable membership test in `List Fn` using `fnEq`. -/
def fnMemB (g : Fn) (fns : List Fn) : Bool :=
  fns.any (fnEq g)

theorem mem_of_fnMemB {g : Fn} {fns : List Fn} (h : fnMemB g fns = true) : g ∈ fns := by
  unfold fnMemB at h
  obtain ⟨f, hf, heq⟩ := List.any_eq_true.mp h
  rw [fnEq_eq heq]
  exact hf

/-- Boolean mirror of `BigNatWholeProof.isUnboundFnName`. -/
def isUnboundFnNameB (boundFids : List FunId) (nm : String) : Bool :=
  boundFids.all fun fid => nm != funName fid && nm != slowFunName fid

theorem isUnboundFnName_of_bool {boundFids : List FunId} {nm : String}
    (h : isUnboundFnNameB boundFids nm = true) : isUnboundFnName boundFids nm := by
  intro fid hfid
  have h1 := List.all_eq_true.mp h fid hfid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  exact h1

theorem isUnboundFnNameB_of_prop {boundFids : List FunId} {nm : String}
    (h : isUnboundFnName boundFids nm) : isUnboundFnNameB boundFids nm = true := by
  apply List.all_eq_true.mpr
  intro fid hfid
  obtain ⟨h1, h2⟩ := h fid hfid
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨h1, h2⟩

/-- Decidable check for `IxVMCertChain`'s `hRunSub` hypothesis: every unbound function of raw
lowering `lpOrig` appears verbatim in post-linker `lpRun`. -/
def checkRunSub (lpOrig lpRun : TypedLower.LoweredProgram) (boundFids : List FunId) : Bool :=
  lpOrig.program.functions.all fun g =>
    !isUnboundFnNameB boundFids g.name || fnMemB g lpRun.program.functions

/-- **Soundness of `checkRunSub`**: passing `checkRunSub` formally discharges `hRunSub`. -/
theorem runSub_of_checkRunSub {lpOrig lpRun : TypedLower.LoweredProgram}
    {boundFids : List FunId} (h : checkRunSub lpOrig lpRun boundFids = true) :
    ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName boundFids g.name → g ∈ lpRun.program.functions := by
  intro g hg hunb
  have h1 := List.all_eq_true.mp h g hg
  rw [isUnboundFnNameB_of_prop hunb] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact mem_of_fnMemB h1

/-- Diagnostic list of unbound functions from `lpOrig` that were mutated or dropped in `lpRun`. -/
def missingUnboundFns (lpOrig lpRun : TypedLower.LoweredProgram)
    (boundFids : List FunId) : List String :=
  (lpOrig.program.functions.filter fun g =>
    isUnboundFnNameB boundFids g.name && !fnMemB g lpRun.program.functions).map (·.name)

/-- Decidable Stage-A check for `hRunSubStream`: every unbound function `g` of raw lowering
`lpOrig` appears in post-linker `lpRun` as `CompressionIntrinsics.rewriteByteListFn d g`. -/
def checkRunSubStream (lpOrig lpRun : TypedLower.LoweredProgram)
    (d : WitnessIO.DataByteListDesc) (boundFids : List FunId) : Bool :=
  let boundNames := boundFids.map funName
  lpOrig.program.functions.all fun g =>
    boundNames.contains g.name ||
      fnMemB (CompressionIntrinsics.rewriteByteListFn d g) lpRun.program.functions

/-- **Soundness of `checkRunSubStream`**: passing `checkRunSubStream` formally discharges
Stage-A `hRunSubStream`. -/
theorem runSubStream_of_checkRunSubStream {lpOrig lpRun : TypedLower.LoweredProgram}
    {d : WitnessIO.DataByteListDesc} {boundFids : List FunId}
    (h : checkRunSubStream lpOrig lpRun d boundFids = true) :
    ∀ g ∈ lpOrig.program.functions,
      g.name ∉ boundFids.map funName →
      CompressionIntrinsics.rewriteByteListFn d g ∈ lpRun.program.functions := by
  intro g hg hunb
  have h1 := List.all_eq_true.mp h g hg
  have hnot : (boundFids.map funName).contains g.name = false := by
    cases hc : (boundFids.map funName).contains g.name with
    | false => rfl
    | true => exact False.elim (hunb (List.contains_iff_mem.mp hc))
  simp only [hnot, Bool.false_or] at h1
  exact mem_of_fnMemB h1

/-- Diagnostic list of unbound functions from `lpOrig` whose `rewriteByteListFn d` image was
mutated or dropped in `lpRun`. -/
def missingUnboundFnsStream (lpOrig lpRun : TypedLower.LoweredProgram)
    (d : WitnessIO.DataByteListDesc) (boundFids : List FunId) : List String :=
  let boundNames := boundFids.map funName
  (lpOrig.program.functions.filter fun g =>
    !boundNames.contains g.name &&
      !fnMemB (CompressionIntrinsics.rewriteByteListFn d g) lpRun.program.functions).map (·.name)

end CheckRunSub

/-! ## Section 3: Legacy 5-Linker Backward Simulation (DEPRECATED — `S5-15`)

**DEPRECATED (`S5-15`):** `LinkPassesBundle` and the `linkPasses_backward*` wrappers in this
section have zero external callers across `IxCCAiur` and wrap the legacy `cfg.enums = []`
`*LowerBridge` interfaces. For non-vacuous enum-preserving 5-linker backward simulation, use
`IxCCAiur.Sq5PrimLinkBridges` (`S5-12`, `S5-13`, `S5-06`); for the certified driver path,
`Driver.applyTypedOptsCheckedWithTrace` invokes `certifiedLinkFns` directly and discharges
unbound-function preservation via `certifiedLinkFns_preserves_unbound` / `certifiedLinkFns_hRunSub`
and `checkRunSub` (Sections 1–2). Retained solely to preserve existing `#guard_msgs` axiom fences. -/

section ComposedLinkPasses

variable {F : Type} [Field F] [DecidableEq F]

/-- **DEPRECATED (`S5-15`)** legacy stage-wise backward bridge bundle (zero external callers).
Wraps the legacy `cfg.enums = []` `*LowerBridge` interfaces; superseded by
`Sq5PrimLinkBridges` for backward simulation and by `certifiedLinkFns` (executed directly by
`Driver.applyTypedOptsCheckedWithTrace`) for the certified build path. -/
structure LinkPassesBundle (wFinal wOrig : World F) where
  wComp : World F
  wKern : World F
  wBytes : World F
  wCodec : World F
  /-- Stage 1 (`CompressionIntrinsics`): direct backward bridge `wComp → wOrig`
  (with optional `notAdapterCall` guard at call sites). -/
  compCfg : CompressionIntrinsics.CompressionConfig
  compFns : List Fn
  compBridge : CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp compCfg compFns wOrig
  /-- Stage 2 (`KernelPrimLink`): `wKern → wComp` (or identity). -/
  kernStep :
    (wKern = wComp) ∨
    ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
      Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp)
  /-- Stage 3 (`BytesPrimLink`): `wBytes → wKern` (or identity). -/
  bytesStep :
    (wBytes = wKern) ∨
    ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
      Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern)
  /-- Stage 4 (`CodecPrimLink`): `wCodec → wBytes` (or identity). -/
  codecStep :
    (wCodec = wBytes) ∨
    ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
      Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes)
  /-- Stage 5 (`ContainerPrimLink`): `wFinal → wCodec` (or identity). -/
  containerStep :
    (wFinal = wCodec) ∨
    ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
      Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec)

/-- **DEPRECATED (`S5-15`)** legacy helper lifting `EvalFn` backward across the 4 legacy
`cfg.enums = []` downstream primitive linkers (`ContainerPrim` → `CodecPrim` → `BytesPrim` →
`KernelPrim`); superseded by `Sq5PrimLinkBridges.downstreamPrimLinks_gen_backward`. -/
theorem downstreamLinkPasses_backward
    {wFinal wCodec wBytes wKern wComp : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wComp nm args h r h' := by
  have evCodec : EvalFn wCodec nm args h r h' := by
    rcases hCont with rfl | ⟨_, _, ⟨b⟩⟩
    · exact ev
    · exact b.backward ev
  have evBytes : EvalFn wBytes nm args h r h' := by
    rcases hCodec with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evCodec
    · exact b.backward evCodec
  have evKern : EvalFn wKern nm args h r h' := by
    rcases hBytes with rfl | ⟨_, _, ⟨b⟩⟩
    · exact evBytes
    · exact b.backward evBytes
  rcases hKern with rfl | ⟨_, _, ⟨b⟩⟩
  · exact evKern
  · exact b.backward evKern

/-- **DEPRECATED (`S5-15`)** legacy composed 5-linker backward simulation over `LinkPassesBundle`
(zero external callers; superseded by `Sq5PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_gen {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    {nm : String}
    (hNotAdap : CompressionIntrinsicsProof.notAdapterCall
      (CompressionIntrinsicsProof.compressionAdapters bundle.compCfg bundle.compFns) nm = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evComp : EvalFn bundle.wComp nm args h r h' :=
    downstreamLinkPasses_backward bundle.kernStep bundle.bytesStep
      bundle.codecStep bundle.containerStep ev
  exact bundle.compBridge.backward hNotAdap evComp

/-- **DEPRECATED (`S5-15`)** legacy arbitrary-entry 5-linker backward simulation over
`LinkPassesBundle` (zero external callers; superseded by `Sq5PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_any_entry {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    (i : Nat) {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wFinal (qualified (entryName i)) args h r h') :
    EvalFn wOrig (qualified (entryName i)) args h r h' := by
  have evComp : EvalFn bundle.wComp (qualified (entryName i)) args h r h' :=
    downstreamLinkPasses_backward bundle.kernStep bundle.bytesStep
      bundle.codecStep bundle.containerStep ev
  exact bundle.compBridge.backward_entry i evComp

/-- **DEPRECATED (`S5-15`)** legacy `paramsEntryFn`-specialized 5-linker backward simulation
over `LinkPassesBundle` (zero external callers; superseded by `Sq5PrimLinkBridges` and `certifiedLinkFns`). -/
theorem linkPasses_backward_paramsEntry {wFinal wOrig : World F}
    (bundle : LinkPassesBundle wFinal wOrig)
    (i : Nat) {d0 d1 d2 d3 d4 d5 d6 d7 : F} {h h' : Heap F}
    (ev : EvalFn wFinal (qualified (entryName i))
      ([d0, d1, d2, d3, d4, d5, d6, d7].map Value.field) h (.tuple []) h') :
    EvalFn wOrig (qualified (entryName i))
      ([d0, d1, d2, d3, d4, d5, d6, d7].map Value.field) h (.tuple []) h' :=
  linkPasses_backward_any_entry bundle i ev

/-- **DEPRECATED (`S5-15`)** legacy two-branch 5-linker backward simulation for field-returning
entries (zero external callers; superseded by `Sq5PrimLinkBridges`). -/
theorem linkPasses_backward
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {f : Fn} (hf : f ∈ lp.program.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hNotAdap : ∀ {enums active fns objBL},
      CompressionIntrinsicsProof.notAdapterCall
        (CompressionIntrinsics.demandedAdapterFns enums active fns objBL)
        (qualified f.name) = true)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields
    hf hFieldParams hFieldRes hlen hNotAdap hZeroCopy hDirect evComp

/-- **DEPRECATED (`S5-15`)** legacy entry-specialized `linkPasses_backward` (zero external callers). -/
theorem linkPasses_backward_entry
    {cfg : CompressionIntrinsics.CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wCodec wBytes wKern wComp wStream wOrig : World F}
    (hKern :
      (wKern = wComp) ∨
      ∃ (c : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
        Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern c fns wComp))
    (hBytes :
      (wBytes = wKern) ∨
      ∃ (c : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
        Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes c fns wKern))
    (hCodec :
      (wCodec = wBytes) ∨
      ∃ (c : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
        Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec c fns wBytes))
    (hCont :
      (wFinal = wCodec) ∨
      ∃ (c : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
        Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal c fns wCodec))
    {i : Nat} {f : Fn} (hf : f ∈ lp.program.functions) (hName : f.name = entryName i)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hZeroCopy : ∀ d,
      CompressionIntrinsics.canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wComp (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      CompressionIntrinsicsProof.StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  have evComp : EvalFn wComp (qualified f.name) (xs.map Value.field) hOpt r hOpt' :=
    downstreamLinkPasses_backward hKern hBytes hCodec hCont ev
  exact CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry
    hf hName hFieldParams hFieldRes hlen hZeroCopy hDirect evComp

end ComposedLinkPasses

/-! ## Section 3b: Named Entry Aliasing (RuntimeAudit-Clean) -/

/-- Generalization of `CompressionIntrinsics.aliasEntry` targeting an arbitrary local `Prog`
function `targetLocal` (used by `--params-entry` to wrap `Prog::params_main<i>(d0..d7) -> ()`
under `IxVM::verify_claim(d0..d7) -> ()` with `assertOk := false`). Placed in `LinkPasses`
(outside `Driver`) so Lean's closed-term CSE cannot merge string literals with `Driver.aiurRun`. -/
def aliasEntryForName (prog : Aiur.Generic.Program Nat) (targetLocal : String)
    (entryName? : Option String := none) (assertOk : Bool := false) :
    Except String CompressionIntrinsics.AliasSpec := do
  let targetQ := qualified targetLocal
  let some origFn := prog.functions.find? (·.name == targetLocal)
    | throw s!"aliasEntryForName: missing entry function '{targetQ}'"
  unless origFn.typeParams.isEmpty do
    throw s!"aliasEntryForName: entry '{targetQ}' must be monomorphic"
  let paramNames := origFn.params.map Prod.fst
  unless Lower.allDistinct paramNames do
    throw s!"aliasEntryForName: entry '{targetQ}' has duplicate parameter names"
  if assertOk && origFn.result != .field then
    throw s!"aliasEntryForName: --assert-ok requires '{targetQ}' to return Field"
  match entryName?, assertOk with
  | none, false =>
    return {
      entry := targetQ
      modName := Lower.moduleName
      fnName := targetLocal
      targetEntry := targetQ
      paramNames
      assertOk := false
      hasWrapper := false
      prog
      extraModule? := none
    }
  | _, _ =>
    let parsed : CompressionIntrinsics.ParsedEntryName ← match entryName? with
      | some raw => CompressionIntrinsics.parseEntryName raw
      | none => pure { modName := "Verify", fnName := targetLocal }
    if parsed.modName == Lower.moduleName then
      if parsed.fnName == targetLocal then
        if assertOk then
          throw s!"aliasEntryForName: --assert-ok cannot overwrite '{targetQ}' in place"
        else
          return {
            entry := targetQ
            modName := Lower.moduleName
            fnName := targetLocal
            targetEntry := targetQ
            paramNames
            assertOk := false
            hasWrapper := false
            prog
            extraModule? := none
          }
      else
        let collides :=
          prog.functions.any (·.name == parsed.fnName) ||
          prog.nominals.any (·.name == parsed.fnName) ||
          prog.aliases.any (·.name == parsed.fnName) ||
          prog.consts.any (·.name == parsed.fnName) ||
          prog.tables.any (·.name == parsed.fnName) ||
          prog.maps.any (·.name == parsed.fnName)
        if collides then
          throw s!"aliasEntryForName: '{parsed.qualified}' collides with an existing member of '{Lower.moduleName}'"
        let wrapperFn : Fn := {
          name := parsed.fnName
          typeParams := []
          params := origFn.params
          result := if assertOk then .tuple [] else origFn.result
          body := CompressionIntrinsics.aliasEntryBody targetLocal paramNames assertOk
          isInline := false
        }
        return {
          entry := parsed.qualified
          modName := parsed.modName
          fnName := parsed.fnName
          targetEntry := targetQ
          paramNames
          assertOk
          hasWrapper := true
          prog := { prog with functions := prog.functions ++ [wrapperFn] }
          extraModule? := none
        }
    else
      let qualifiedParams := origFn.params.map fun (n, t) => (n, CompressionIntrinsics.qualifyProgTy t)
      let qualifiedResult := if assertOk then .tuple [] else CompressionIntrinsics.qualifyProgTy origFn.result
      let wrapperFn : Fn := {
        name := parsed.fnName
        typeParams := []
        params := qualifiedParams
        result := qualifiedResult
        body := CompressionIntrinsics.aliasEntryBody targetQ paramNames assertOk
        isInline := false
      }
      let wrapperMod : Aiur.Modules.Module Nat := {
        name := parsed.modName
        body := .definitions { program := { functions := [wrapperFn] } }
      }
      return {
        entry := parsed.qualified
        modName := parsed.modName
        fnName := parsed.fnName
        targetEntry := targetQ
        paramNames
        assertOk
        hasWrapper := true
        prog
        extraModule? := some wrapperMod
      }

/-! ## Section 4: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.LinkPasses.certifiedLinkFns_hRunSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedLinkFns_hRunSub

/-- info: 'IxCC.AiurBackend.LinkPasses.runSub_of_checkRunSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSub_of_checkRunSub

/-- info: 'IxCC.AiurBackend.LinkPasses.certifiedLinkFns_hRunSubStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedLinkFns_hRunSubStream

/-- info: 'IxCC.AiurBackend.LinkPasses.runSubStream_of_checkRunSubStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runSubStream_of_checkRunSubStream

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_gen

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_any_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_any_entry

/-- info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_paramsEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkPasses_backward_paramsEntry

end IxCC.AiurBackend.LinkPasses
