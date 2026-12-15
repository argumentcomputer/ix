import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.CertifiedEntryGate
import IxCCAiur.BigNatGlAddProof
import IxCCAiur.Compression.Refine.SysDes.GuardedGlMulChain
import IxCCAiur.InlineFuseDriverBridge

/-! # Soundness of `GlLimbPrim` primitives and shared `BTVR` struct layouts

Proves the operational contracts of the `GlLimbPrim` module primitives used by guarded Goldilocks
operations, their transfer into `InlineFuseDriverBridge.unfusedWorldExcept`, and shared `BTVR`
inversion/construction lemmas for unboxed 3-limb extension structs and 8-byte field structs:

1. **Decidable world checks and `unfusedWorldExcept` transfers**:
   - `checkGlToFieldPrim`, `checkGlToFieldSlowPrim`, `checkGlToFieldFnPrim`,
     `checkGlLowU64FieldsPrim`
   - `glDecodePrim_unfusedWorldExcept`, `glToFieldSlowPrim_unfusedWorldExcept`,
     `glToFieldFnPrim_unfusedWorldExcept`, `glLowU64FieldsPrim_unfusedWorldExcept`,
     `glToFieldWorld_unfusedWorldExcept`
2. **Primitive contracts**:
   - `decodePrim_result_world`: direct contract for `GlLimbPrim::decode_canonical_limb`.
   - `toField_world`: total `Limbs → Field` reduction modulo `p_GL` via canonical fast path and
     `KernelPrim::klimbs_mod` + `KernelPrim::klimbs_low_u64` + `Goldilocks::gl_val` slow path.
   - `lowU64Fields_world`: O(1) extraction of the low 64-bit limb as 8 little-endian `Field` bytes.
   - `fastEncodeVar_world`: generalized zero-branch canonical `Field → Limbs` encoding for any
     bound variable name.
3. **Shared `BTVR` struct layouts**:
   - `ExtLimbLayout` (`checkExtLimbLayout`, `extLimbLayout_of_check`, `btvr_inv`, `btvr_mk`)
   - `ByteStructLayout` (`checkByteStructLayout`, `byteStructLayout_of_check`, `btvr_inv`,
     `btvr_mk`)
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.GlLimbPrimProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Ix.Cert.MultiStarkRefinement (leBytes8Nat)
open Lower (qualifyExprF ctorNameOf natLimit)
open GoldilocksLimbMul
open KernelPrimSpec (LRep RepLimbs RepLimbsC KernelPrimWorld KernelPrimContracts)
open BigNatGlMul (byteWord)
open NativeGlBytesProof (byteNames)
open private KernelPrimSpec.kpEvalFnN_inv KernelPrimSpec.evalFn_to_evalFnN
  KernelPrimSpec.evalFnN_to_evalFn from IxCCAiur.KernelPrimSpec

/-! ## Expected elaborated bodies and decidable world checks -/

/-- Elaborated `GlLimbPrim::low_u64_fields` body expected in the prepared source. -/
abbrev expectedGlLowU64FieldsBody : Aiur.Generic.Expr GLF :=
  qualifyExprF GLF (glLowU64FieldsBody (.array .field 8))

/-- Elaborated `GlLimbPrim::to_field_slow` body expected in the prepared source. -/
abbrev expectedGlToFieldSlowBody : Aiur.Generic.Expr GLF :=
  qualifyExprF GLF glToFieldSlowBody

/-- Elaborated `GlLimbPrim::to_field` body expected in the prepared source. -/
abbrev expectedGlToFieldBody : Aiur.Generic.Expr GLF :=
  qualifyExprF GLF (glToFieldBody (fun nm => "GlLimbPrim::" ++ nm))

/-- Decidable check that `GlLimbPrim::low_u64_fields` is present with its exact elaborated body. -/
def checkGlLowU64FieldsPrim (s : Source GLF) : Bool :=
  match s.program.findFunction? glLowU64FieldsName with
  | some f =>
    f.typeParams.isEmpty && (f.params.map Prod.fst == ["p"]) &&
      (f.body == expectedGlLowU64FieldsBody)
  | none => false

/-- Decidable check that `GlLimbPrim::to_field_slow` is present with its exact elaborated body. -/
def checkGlToFieldSlowPrim (s : Source GLF) : Bool :=
  match s.program.findFunction? glToFieldSlowName with
  | some f =>
    f.typeParams.isEmpty && (f.params.map Prod.fst == ["p"]) &&
      (f.body == expectedGlToFieldSlowBody)
  | none => false

/-- Decidable check that `GlLimbPrim::to_field` is present with its exact elaborated body. -/
def checkGlToFieldFnPrim (s : Source GLF) : Bool :=
  match s.program.findFunction? glToFieldName with
  | some f =>
    f.typeParams.isEmpty && (f.params.map Prod.fst == ["p"]) &&
      (f.body == expectedGlToFieldBody)
  | none => false

/-- Combined decidable check for `GlLimbPrim::to_field` and its callees
(`decode_canonical_limb`, `to_field_slow`). -/
def checkGlToFieldPrim (s : Source GLF) : Bool :=
  GuardedGlMul.checkGlDecodePrim s && checkGlToFieldSlowPrim s && checkGlToFieldFnPrim s

theorem worldHasFn_of_checkGlLowU64FieldsPrim {s : Source GLF}
    (prim : checkGlLowU64FieldsPrim s = true) :
    Gadgets.WorldHasFn s.world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody := by
  unfold checkGlLowU64FieldsPrim at prim
  cases hf : s.program.findFunction? glLowU64FieldsName with
  | none => rw [hf] at prim; cases prim
  | some f =>
    rw [hf] at prim
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at prim
    have hw := Gadgets.worldHasFn_of_findFunction? s (by decide) hf prim.1.1
    rw [prim.1.2, prim.2] at hw
    exact hw

theorem worldHasFn_of_checkGlToFieldSlowPrim {s : Source GLF}
    (prim : checkGlToFieldSlowPrim s = true) :
    Gadgets.WorldHasFn s.world glToFieldSlowName ["p"] expectedGlToFieldSlowBody := by
  unfold checkGlToFieldSlowPrim at prim
  cases hf : s.program.findFunction? glToFieldSlowName with
  | none => rw [hf] at prim; cases prim
  | some f =>
    rw [hf] at prim
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at prim
    have hw := Gadgets.worldHasFn_of_findFunction? s (by decide) hf prim.1.1
    rw [prim.1.2, prim.2] at hw
    exact hw

theorem worldHasFn_of_checkGlToFieldFnPrim {s : Source GLF}
    (prim : checkGlToFieldFnPrim s = true) :
    Gadgets.WorldHasFn s.world glToFieldName ["p"] expectedGlToFieldBody := by
  unfold checkGlToFieldFnPrim at prim
  cases hf : s.program.findFunction? glToFieldName with
  | none => rw [hf] at prim; cases prim
  | some f =>
    rw [hf] at prim
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at prim
    have hw := Gadgets.worldHasFn_of_findFunction? s (by decide) hf prim.1.1
    rw [prim.1.2, prim.2] at hw
    exact hw

/-- Bundled `WorldHasFn` hypotheses for `GlLimbPrim::to_field` and its helpers. -/
structure GlToFieldWorld (world : World GLF) : Prop where
  wfDec : Gadgets.WorldHasFn world glDecodePrimName ["p"] GuardedGlMul.expectedGlDecodePrimBody
  wfSlow : Gadgets.WorldHasFn world glToFieldSlowName ["p"] expectedGlToFieldSlowBody
  wfToField : Gadgets.WorldHasFn world glToFieldName ["p"] expectedGlToFieldBody

theorem glToFieldWorld_of_check {s : Source GLF} (prim : checkGlToFieldPrim s = true) :
    GlToFieldWorld s.world := by
  simp only [checkGlToFieldPrim, Bool.and_eq_true] at prim
  exact ⟨GuardedGlMul.worldHasFn_of_checkGlDecodePrim prim.1.1,
    worldHasFn_of_checkGlToFieldSlowPrim prim.1.2,
    worldHasFn_of_checkGlToFieldFnPrim prim.2⟩

private theorem nonProg_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn} {nm : String} {ps : List String} {body : Aiur.Generic.Expr GLF}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (src : Gadgets.WorldHasFn s.world nm ps body) :
    Gadgets.WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) nm ps body := by
  intro args ts locs b prep
  apply src args ts locs b
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
    InlineFuseProof.overlayWorld_prepare_nonProg _ fns hnp args] at prep
  dsimp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at prep
  split at prep
  · split at prep
    · cases prep
    · exact prep
  · exact prep

theorem glDecodePrim_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn}
    (src : Gadgets.WorldHasFn s.world glDecodePrimName ["p"]
      GuardedGlMul.expectedGlDecodePrimBody) :
    Gadgets.WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      glDecodePrimName ["p"] GuardedGlMul.expectedGlDecodePrimBody :=
  nonProg_unfusedWorldExcept (by decide) src

theorem glLowU64FieldsPrim_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn}
    (src : Gadgets.WorldHasFn s.world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody) :
    Gadgets.WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody :=
  nonProg_unfusedWorldExcept (by decide) src

theorem glToFieldSlowPrim_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn}
    (src : Gadgets.WorldHasFn s.world glToFieldSlowName ["p"] expectedGlToFieldSlowBody) :
    Gadgets.WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      glToFieldSlowName ["p"] expectedGlToFieldSlowBody :=
  nonProg_unfusedWorldExcept (by decide) src

theorem glToFieldFnPrim_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn}
    (src : Gadgets.WorldHasFn s.world glToFieldName ["p"] expectedGlToFieldBody) :
    Gadgets.WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      glToFieldName ["p"] expectedGlToFieldBody :=
  nonProg_unfusedWorldExcept (by decide) src

theorem glToFieldWorld_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn} (src : GlToFieldWorld s.world) :
    GlToFieldWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) :=
  ⟨glDecodePrim_unfusedWorldExcept src.wfDec,
   glToFieldSlowPrim_unfusedWorldExcept src.wfSlow,
   glToFieldFnPrim_unfusedWorldExcept src.wfToField⟩

private theorem closed_of_sameAux {w₁ w₁' w₂ : SourceSemantics.World GLF} {S : String → Prop}
    (hs : InlineFuseProof.SameAuxWorld w₁' w₁) :
    ∀ {types : List (String × Generic.Ty)} {e : Generic.Expr GLF},
      MultiStarkSource.Transfer.Closed w₁ w₂ S types e →
      MultiStarkSource.Transfer.Closed w₁' w₂ S types e
  | _, _, .literal => .literal
  | _, _, .var => .var
  | _, _, .global hag hbody =>
    .global (by rw [hs.constant_eq]; exact hag) (fun pat body hc he =>
      closed_of_sameAux hs (hbody pat body (by rwa [← hs.constant_eq]) he))
  | _, _, .globalNone => .globalNone
  | _, _, .tuple h => .tuple (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .array h => .array (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .«repeat» h => .«repeat» (closed_of_sameAux hs h)
  | _, _, .index h => .index (closed_of_sameAux hs h)
  | _, _, .slice h => .slice (closed_of_sameAux hs h)
  | _, _, .construct h => .construct (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .constructAs h => .constructAs (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .record h => .record (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .member h => .member (closed_of_sameAux hs h)
  | _, _, .update h => .update (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .builtin h => .builtin (fun e he => closed_of_sameAux hs (h e he))
  | _, _, .project h => .project (closed_of_sameAux hs h)
  | _, _, .letValue hp hv hb =>
    .letValue (fun heap v => by rw [hs.matchPattern_eq]; exact hp heap v)
      (closed_of_sameAux hs hv) (closed_of_sameAux hs hb)
  | _, _, .store h => .store (closed_of_sameAux hs h)
  | _, _, .load h => .load (closed_of_sameAux hs h)
  | _, _, .hint ht hk =>
    .hint (fun c => by rw [hs.typed_eq]; exact ht c) (closed_of_sameAux hs hk)
  | _, _, .neg h => .neg (closed_of_sameAux hs h)
  | _, _, .binary hl hr => .binary (closed_of_sameAux hs hl) (closed_of_sameAux hs hr)
  | _, _, .call hc hi => .call hc (fun e he => closed_of_sameAux hs (hi e he))
  | _, _, .matchValue hv hp hb =>
    .matchValue (closed_of_sameAux hs hv)
      (fun a ha heap v => by rw [hs.matchPattern_eq]; exact hp a ha heap v)
      (fun a ha => closed_of_sameAux hs (hb a ha))
  | _, _, .control h => .control (closed_of_sameAux hs h)

private theorem byteNames_plain :
    NativeGlBytesProof.byteNames.all (fun nm =>
      match (Aiur.Generic.Instance.ofSymbol nm).toOption with
      | some k => !InlineFuseProof.isProgQName k.name && k.name == nm
      | none => false) = true := by
  decide

private theorem byteNames_nonProg :
    NativeGlBytesProof.byteNames.all (fun nm => !InlineFuseProof.isProgQName nm) = true := by
  decide

private theorem primitiveNames_nonProg :
    KernelPrimSpec.expectedKernelPrimFnsNat.all
      (fun p => !InlineFuseProof.isProgQName p.1) = true := by
  decide

theorem agree_unfusedWorldExcept {skip : List String} {s : Source GLF} {fns : List Lower.Fn}
    (hskip : NativeGlBytesProof.byteNames.all (fun nm => !skip.contains nm) = true)
    (hag : MultiStarkSource.Transfer.Agree s.world MultiStarkSource.Aggregate.W
      (· ∈ NativeGlBytesProof.byteNames)) :
    MultiStarkSource.Transfer.Agree
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
      MultiStarkSource.Aggregate.W (· ∈ NativeGlBytesProof.byteNames) := by
  have prepEq : ∀ name, name ∈ NativeGlBytesProof.byteNames → ∀ args,
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns).prepare name args =
        s.world.prepare name args := by
    intro name hmem args
    have hnp : InlineFuseProof.isProgQName name = false := by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp byteNames_nonProg name hmem
    have hns : skip.contains name = false := by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hskip name hmem
    have hpl := List.all_eq_true.mp byteNames_plain name hmem
    unfold InlineFuseDriverBridge.unfusedWorldExcept
    rw [InlineFuseProof.overlayWorld_prepare_nonProg _ _ hnp]
    dsimp only [InlineFuseDriverBridge.stripProgAndSkipWorld]
    cases hsym : (Aiur.Generic.Instance.ofSymbol name).toOption with
    | none => rfl
    | some k =>
      simp only [hsym, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpl
      simp only [hpl.2, hnp, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun name hmem args => (prepEq name hmem args).trans (hag.prepare name hmem args), ?_⟩
  intro name hmem args types locals expr hprep
  rw [prepEq name hmem args] at hprep
  exact closed_of_sameAux (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fns)
    (hag.closed name hmem args types locals expr hprep)

theorem kernelPrimWorld_unfusedWorldExcept {skip : List String} {s : Source GLF}
    {fns : List Lower.Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (src : KernelPrimSpec.KernelPrimWorld s.world) :
    KernelPrimSpec.KernelPrimWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) := by
  have tr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      SourceSemantics.EvalFn
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns) nm args h r h' →
      SourceSemantics.EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ np ev =>
      InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fns np ev
  refine ⟨?_, ?_⟩
  · exact {
      u64 := InlineFuseDriverBridge.u64Contracts_transfer tr src.base.u64
      u8_to_field := fun x0 x1 x2 x3 ev =>
        src.base.u8_to_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u8_from_field := fun x0 x1 x2 x3 ev =>
        src.base.u8_from_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u64_from_fields := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ev =>
        src.base.u64_from_fields x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (tr _ _ _ _ _ (by decide) ev)
      u64_add := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 ev =>
        src.base.u64_add x0 x1 x2 x3 x4 x5 x6 x7 x8 (tr _ _ _ _ _ (by decide) ev)
      u64_eq := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 ev =>
        src.base.u64_eq x0 x1 x2 x3 x4 x5 x6 x7 x8 (tr _ _ _ _ _ (by decide) ev)
      u32_from_bytes := fun x0 x1 x2 x3 ev =>
        src.base.u32_from_bytes x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u32_to_bytes := fun x0 x1 x2 x3 x4 x5 ev =>
        src.base.u32_to_bytes x0 x1 x2 x3 x4 x5 (tr _ _ _ _ _ (by decide) ev)
      u32_from_field := fun x0 x1 x2 x3 ev =>
        src.base.u32_from_field x0 x1 x2 x3 (tr _ _ _ _ _ (by decide) ev)
      u32_less_than_fields := fun x0 x1 x2 x3 x4 ev =>
        src.base.u32_less_than_fields x0 x1 x2 x3 x4 (tr _ _ _ _ _ (by decide) ev)
    }
  · intro entry mem args ts locs body prep
    apply src.hasFn entry mem args ts locs body
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    have hnp : InlineFuseProof.isProgQName p.1 = false := by
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp primitiveNames_nonProg p hp
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fns hnp args] at prep
    dsimp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at prep
    split at prep
    · split at prep
      · cases prep
      · exact prep
    · exact prep

/-! ## Evaluation helpers for `GlLimbPrim` primitives -/

private abbrev E := Aiur.Generic.Expr GLF
private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem callNil {world : World GLF} {env : Loc} {fnName : String} {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.call fnName (some []) []) h r h') :
    EvalFn world fnName [] h r h' := by
  obtain ⟨_, _, hargs, hcal⟩ := Gadgets.evalExpr_call_inv ev
  cases hargs
  exact hcal

private theorem callVar {world : World GLF} {env : Loc} {name fnName : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.call fnName (some []) [.var name]) h r h') :
    EvalFn world fnName [v] h r h' := by
  obtain ⟨_, _, get, call⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  exact call

private theorem litPair {world : World GLF} {env : Loc} {a b : GLF} {r : V} {h h' : Heap GLF}
    (ev : EvalExpr world [] env (.tuple [.literal a, .literal b]) h r h') :
    r = .tuple [.field a, .field b] := by
  obtain ⟨_, _, _, ea, eb, eq⟩ := Gadgets.evalExpr_tuple2_inv ev
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv ea
  obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv eb
  exact eq

private theorem selectArm_cons_inv {world : World GLF} {h : Heap GLF} {v : V}
    {p : Aiur.Generic.Pattern GLF} {body : E} {rest : List (Aiur.Generic.Pattern GLF × E)}
    {bs : List (String × V)} {chosen : E}
    (hsel : SourceSemantics.selectArm world [] h v ((p, body) :: rest) = .ok (some (bs, chosen))) :
    (world.matchPattern [] h p v = .ok (some bs) ∧ chosen = body) ∨
      (world.matchPattern [] h p v = .ok none ∧
        SourceSemantics.selectArm world [] h v rest = .ok (some (bs, chosen))) := by
  unfold SourceSemantics.selectArm at hsel
  cases hm : world.matchPattern [] h p v with
  | error e => simp [hm, bind, Except.bind] at hsel
  | ok opt =>
    cases opt with
    | none =>
      simp only [hm, bind, Except.bind] at hsel
      exact Or.inr ⟨rfl, hsel⟩
    | some bs' =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact Or.inl ⟨rfl, rfl⟩

private theorem matchListVar {world : World GLF} {env : Loc} {ls : List UInt64} {p r : V}
    {name hdv tlv : String} {bNil bCons : E} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, p)) (rep : LRep h ls p)
    (ev : EvalExpr world [] env
      (.matchValue (.load (.var name))
        [(.construct (.named "Lists::Node" [.array .field 8]) "Nil" [], bNil),
         (.construct (.named "Lists::Node" [.array .field 8]) "Cons" [.bind hdv, .bind tlv], bCons)])
      h r h') :
    (ls = [] ∧ EvalExpr world [] env bNil h r h') ∨
    (∃ w tl vw vtl, ls = w :: tl ∧ Aiur.Library.RepU64 h w vw ∧ LRep h tl vtl ∧
      EvalExpr world [] ((hdv, vw) :: (tlv, vtl) :: env) bCons h r h') := by
  have hctor : constructorName [] (.named "Lists::Node" [.array .field 8]) =
      KernelPrimSpec.limbListEnum := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, KernelPrimSpec.limbListEnum]
  obtain ⟨v, _, bs, body, evLoad, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv ev
  cases evLoad with
  | load evVar hload =>
    obtain ⟨rfl, rfl⟩ := readVar lookup evVar
    cases rep with
    | @nil addr hcell =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmatch
        subst hmatch
        exact Or.inl ⟨rfl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hnomatch
    | @cons w tl addr vw vtl hcell hw htl =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
      · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨hnomatch2, _⟩
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
            pure, Except.pure] at hmatch2
          subst hmatch2
          exact Or.inr ⟨w, tl, vw, vtl, rfl, hw, htl, by simpa using evBody⟩
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
            pure, Except.pure] at hnomatch2

private theorem matchListNilWild {world : World GLF} {env : Loc} {ls : List UInt64} {p r : V}
    {name : String} {bNil bWild : E} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, p)) (rep : LRep h ls p)
    (ev : EvalExpr world [] env
      (.matchValue (.load (.var name))
        [(.construct (.named "Lists::Node" [.array .field 8]) "Nil" [], bNil),
         (.wildcard, bWild)])
      h r h') :
    (ls = [] ∧ EvalExpr world [] env bNil h r h') ∨
    (ls ≠ [] ∧ EvalExpr world [] env bWild h r h') := by
  have hctor : constructorName [] (.named "Lists::Node" [.array .field 8]) =
      KernelPrimSpec.limbListEnum := by
    simp [constructorName, Generic.Ty.subst_nil, Generic.Ty.toCore, KernelPrimSpec.limbListEnum]
  obtain ⟨v, _, bs, body, evLoad, hsel, evBody⟩ := Blake3Spec.evalExpr_match_inv ev
  cases evLoad with
  | load evVar hload =>
    obtain ⟨rfl, rfl⟩ := readVar lookup evVar
    cases rep with
    | @nil addr hcell =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, rfl⟩ | ⟨hnomatch, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hmatch
        subst hmatch
        exact Or.inl ⟨rfl, by simpa using evBody⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith, bind, Except.bind,
          pure, Except.pure] at hnomatch
    | @cons w tl addr vw vtl hcell _ _ =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hmatch, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hmatch
      · rcases selectArm_cons_inv hsel2 with ⟨hmatch2, rfl⟩ | ⟨_, hsel3⟩
        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
            Option.some.injEq] at hmatch2
          subst hmatch2
          exact Or.inr ⟨List.cons_ne_nil _ _, by simpa using evBody⟩
        · simp [SourceSemantics.selectArm] at hsel3

private theorem glVal_of_agreement {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (bs : Fin 8 → UInt8) {out : SourceValue GLF} {h h' : Heap GLF}
    (ev : EvalFn world "Goldilocks::gl_val" [byteWord bs] h out h') :
    out = .field ((leBytes8Nat bs : Nat) : GLF) ∧ h' = h := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer agree ev (by decide +kernel)).observe
  exact Refine.SysDes.glVal_bytes (b0 := bs 0) (b1 := bs 1) (b2 := bs 2) (b3 := bs 3)
    (b4 := bs 4) (b5 := bs 5) (b6 := bs 6) (b7 := bs 7) obs

private theorem klimbs_mod_sound {world : World GLF} (w : KernelPrimWorld world)
    {a b : Nat} {pa pb r : SourceValue GLF} {h h' : Heap GLF}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' (a % b) r := by
  obtain ⟨_, evN⟩ := KernelPrimSpec.evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := KernelPrimSpec.kpEvalFnN_inv w evN
    (by simp [KernelPrimSpec.expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, _, _, evDM, k⟩ := KernelPrimSpec.evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨_, _, _, _, _, _, eva, evb, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (by simp; rfl) evb
  have dm := KernelPrimSpec.evalFnN_to_evalFn cal
  obtain ⟨ext, _, _, eq, _, hr⟩ :=
    (KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible w).nat_div_mod
      a b pa pb _ _ _ ha hb dm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq (by simp; rfl) k
  exact ⟨ext, hr⟩

/-! ## Operational contracts for `GlLimbPrim` primitives -/

/-- Direct contract for `GlLimbPrim::decode_canonical_limb`: either declines the fast path with
`(0, 0)` or returns `(1, n : GLF)` with `n < p_GL`. -/
theorem decodePrim_result_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (wfPrim : Gadgets.WorldHasFn world glDecodePrimName ["p"] GuardedGlMul.expectedGlDecodePrimBody)
    {p r : SourceValue GLF} {n : Nat} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world glDecodePrimName [p] h r h') :
    r = .tuple [.field 0, .field 0] ∨
      n < StarkWire.glPrime ∧ r = .tuple [.field 1, .field (n : GLF)] := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfPrim
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) ev
  simp only [GuardedGlMul.expectedGlDecodePrimBody, glDecodePrimBody, Lower.letE, Lower.callE,
    Lower.litE, Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
    Lower.qualifyTy, Lower.qualifyName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some, Nat.cast_one, Nat.cast_zero] at body
  obtain ⟨ls, lr, hval⟩ := rep
  rcases matchListVar (by rfl) lr body with ⟨rfl, nilBody⟩ | ⟨w, tl, vw, vtl, rfl, hw, htl, consBody⟩
  · simp [KernelPrimSpec.limbsVal_nil] at hval
    subst n
    exact Or.inr ⟨by decide, litPair nilBody⟩
  · rcases matchListNilWild (by rfl) htl consBody with ⟨rfl, one⟩ | ⟨_, multi⟩
    · simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil] at hval
      subst n
      have wrep : Gadgets.isU64Val w.toNat vw := (KernelPrimSpec.repU64_iff_isU64Val h w vw).mp hw
      obtain ⟨bs, rfl, val⟩ := BigNatGlMul.bytes_of_fullWord wrep
      obtain ⟨vbytes, _, toBytes, tailTest⟩ := Gadgets.evalExpr_let_bind_inv one
      have conv := callVar (v := byteWord bs) (by rfl) toBytes
      obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordToBytes agree conv
      obtain ⟨_, _, ltCall, pos | neg⟩ := TypedGadgets.evalExpr_match_lit_wild_inv tailTest
      · obtain ⟨rfl, pair⟩ := pos
        have guard := callVar (v := byteWord bs) (by rfl) ltCall
        obtain ⟨hlt, rfl⟩ := NativeGlBytesProof.canonical_of_guard agree bs guard
        obtain ⟨_, _, _, l, rr, eq⟩ := Gadgets.evalExpr_tuple2_inv pair
        obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv l
        have conv' := callVar (v := byteWord bs) (by rfl) rr
        obtain ⟨rfl, rfl⟩ := glVal_of_agreement agree bs conv'
        refine Or.inr ⟨val ▸ hlt, ?_⟩
        simpa [val] using eq
      · exact Or.inl (litPair neg.2)
    · exact Or.inl (litPair multi)

/-- Operational contract for `GlLimbPrim::to_field_slow`: reduces any limb representation modulo
`p_GL` and returns its exact `GLF` field value. -/
theorem toFieldSlow_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (wfSlow : Gadgets.WorldHasFn world glToFieldSlowName ["p"] expectedGlToFieldSlowBody)
    {n : Nat} {p r : SourceValue GLF} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world glToFieldSlowName [p] h r h') :
    r = .field (n : GLF) ∧ Heap.Extends h h' := by
  refine ⟨?_, ev.heap_extends⟩
  have hplain : Lower.isPlainExpr expectedGlToFieldSlowBody = true := by
    rw [expectedGlToFieldSlowBody, Lower.isPlainExpr_qualifyExprF]
    simp [glToFieldSlowBody, Lower.letE, Lower.callE, Lower.vE, Lower.isPlainExpr,
      Lower.isPlainList, BigNatProof.isPlainExpr_natToKlimbsExpr]
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfSlow hplain ev
  have hbodyEq : expectedGlToFieldSlowBody =
      .letValue (.bind "r")
        (.call "KernelPrim::klimbs_mod" (some [])
          [.var "p", qualifyExprF GLF (BigNatLower.natToKlimbsExpr FieldLower.goldilocksModulus)])
        (.call "Goldilocks::gl_val" (some [])
          [.call "UInt64::to_bytes" (some [])
            [.call "KernelPrim::klimbs_low_u64" (some []) [.var "r"]]]) := by
    simp only [expectedGlToFieldSlowBody, glToFieldSlowBody, Lower.letE, Lower.callE, Lower.vE,
      Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyName,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
      Option.map_some]
    rfl
  rw [hbodyEq] at body
  obtain ⟨vrem, hrem, evMod, evCont⟩ := Gadgets.evalExpr_let_bind_inv body
  obtain ⟨vp, vprime, h1, h2, evP, evLit, calMod⟩ := Gadgets.evalExpr_call2_inv evMod
  obtain ⟨rfl, rfl⟩ := readVar (v := p) (by rfl) evP
  let kc := KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  obtain ⟨extLit, hprime⟩ :=
    BigNatProof.evalExpr_bigNatLit_sound Gadgets.goldilocks_fieldCompatible kc
      FieldLower.goldilocksModulus evLit
  obtain ⟨_, hRem⟩ := klimbs_mod_sound kw (KernelPrimSpec.repLimbs_mono extLit rep)
    hprime.toRepLimbs calMod
  obtain ⟨vbytes, hbytes, evBytes, calGlVal⟩ := Gadgets.evalExpr_call1_inv evCont
  obtain ⟨vword, hword, evWord, calToBytes⟩ := Gadgets.evalExpr_call1_inv evBytes
  have calLow := callVar (v := vrem) (by rfl) evWord
  obtain ⟨rfl, hU64⟩ := KernelPrimSpec.eval_klimbs_low_u64 Gadgets.goldilocks_fieldCompatible kw
    hRem.toRepLimbs calLow
  have hmodLt : n % FieldLower.goldilocksModulus < U64.base :=
    lt_trans (Nat.mod_lt n (by decide : 0 < FieldLower.goldilocksModulus))
      (by decide : FieldLower.goldilocksModulus < U64.base)
  rw [Nat.mod_eq_of_lt hmodLt] at hU64
  obtain ⟨bs, rfl, hle⟩ := BigNatGlMul.bytes_of_fullWord hU64
  obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordToBytes agree calToBytes
  obtain ⟨rfl, _⟩ := glVal_of_agreement agree bs calGlVal
  rw [hle]
  congr 1
  exact ZMod.natCast_mod n FieldLower.goldilocksModulus

/-- Total operational contract for `GlLimbPrim::to_field`: evaluates any `RepLimbs h n p` to
`.field (n : GLF)` with heap extension, on both the canonical fast path and the modular slow
path. -/
theorem toField_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world) (gw : GlToFieldWorld world)
    {n : Nat} {p r : SourceValue GLF} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world glToFieldName [p] h r h') :
    r = .field (n : GLF) ∧ Heap.Extends h h' := by
  refine ⟨?_, ev.heap_extends⟩
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv gw.wfToField
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) ev
  simp only [expectedGlToFieldBody, glToFieldBody, Lower.callE, Lower.vE, Lower.matchE,
    Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyName,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some, Nat.cast_one] at body
  obtain ⟨ok, v, hm, evDec, evMatch⟩ := Gadgets.evalExpr_let_tuple2_inv body
  have calDec := callVar (v := p) (by rfl) evDec
  obtain ⟨_, _, evOk, yes | no⟩ := TypedGadgets.evalExpr_match_lit_wild_inv evMatch
  · obtain ⟨rfl, rfl⟩ := readVar (v := ok) (by rfl) evOk
    obtain ⟨rfl, evV⟩ := yes
    obtain ⟨rfl, _⟩ := readVar (v := v) (by rfl) evV
    rcases decodePrim_result_world agree gw.wfDec rep calDec with bad | ⟨_, good⟩
    · simp at bad
    · simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at good
      exact good
  · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv evOk
    have calSlow := callVar (v := p) (by rfl) no.2
    exact (toFieldSlow_world agree kw gw.wfSlow
      (KernelPrimSpec.repLimbs_mono calDec.heap_extends rep) calSlow).1

private theorem u8ToFieldIndex {world : World GLF} (kw : KernelPrimWorld world)
    {env : Loc} {v0 v1 v2 v3 v4 v5 v6 v7 r : V} {idx : Nat} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == "bytes") =
      some ("bytes", .tuple [v0, v1, v2, v3, v4, v5, v6, v7]))
    (ev : EvalExpr world [] env
      (.call "UInt8::to_field" (some []) [.index (.var "bytes") idx]) h r h')
    {w : V} (hproj : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V)[idx]? = some w) :
    r = w ∧ h' = h := by
  obtain ⟨va, ha, evIdx, cal⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨vt, evVar, hp⟩ := Gadgets.evalExpr_index_inv evIdx
  obtain ⟨rfl, rfl⟩ := readVar lookup evVar
  simp only [projectValue, hproj, pure, Except.pure, Except.ok.injEq] at hp
  subst hp
  exact kw.base.u8_to_field _ _ _ _ cal

private theorem byte_extract_pack {b0 b1 b2 b3 b4 b5 b6 b7 q : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let n := U64.pack b0 b1 b2 b3 b4 b5 b6 b7 + q * U64.base
    n % 256 = b0 ∧ (n / 256) % 256 = b1 ∧ (n / 65536) % 256 = b2 ∧
    (n / 16777216) % 256 = b3 ∧ (n / 4294967296) % 256 = b4 ∧
    (n / 1099511627776) % 256 = b5 ∧ (n / 281474976710656) % 256 = b6 ∧
    (n / 72057594037927936) % 256 = b7 := by
  dsimp only [U64.pack, U64.base]
  omega

/-- Operational contract for `GlLimbPrim::low_u64_fields`: extracts the 8 little-endian bytes of
`n % 2^64` as raw `GLF` field values without modifying the heap. -/
theorem lowU64Fields_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kw : KernelPrimWorld world)
    (wfLow : Gadgets.WorldHasFn world glLowU64FieldsName ["p"] expectedGlLowU64FieldsBody)
    {n : Nat} {p r : SourceValue GLF} {h h' : Heap GLF} (rep : RepLimbs h n p)
    (ev : EvalFn world glLowU64FieldsName [p] h r h') :
    h' = h ∧ r = .tuple [
      .field ((n % 256 : Nat) : GLF),
      .field (((n / 256) % 256 : Nat) : GLF),
      .field (((n / 65536) % 256 : Nat) : GLF),
      .field (((n / 16777216) % 256 : Nat) : GLF),
      .field (((n / 4294967296) % 256 : Nat) : GLF),
      .field (((n / 1099511627776) % 256 : Nat) : GLF),
      .field (((n / 281474976710656) % 256 : Nat) : GLF),
      .field (((n / 72057594037927936) % 256 : Nat) : GLF)] := by
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfLow
    (by rw [Lower.isPlainExpr_qualifyExprF]; decide) ev
  simp only [expectedGlLowU64FieldsBody, glLowU64FieldsBody, Lower.letE, Lower.callE, Lower.litE,
    Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat,
    Lower.qualifyTy, Lower.qualifyName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_cons, List.map_nil, Option.map_some, Nat.cast_zero] at body
  obtain ⟨ls, lr, hval⟩ := rep
  rcases matchListVar (by rfl) lr body with ⟨rfl, nilBody⟩ | ⟨w, tl, vw, vtl, rfl, hw, _, consBody⟩
  · simp [KernelPrimSpec.limbsVal_nil] at hval
    subst n
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, h1, h2, h3, h4, h5, h6, h7,
      e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := Gadgets.evalExpr_array8_inv nilBody
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e1
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e2
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e3
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e4
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e5
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e6
    obtain ⟨rfl, rfl⟩ := Gadgets.evalExpr_literal_inv e7
    exact ⟨rfl, by simp⟩
  · simp only [KernelPrimSpec.limbsVal_cons] at hval
    subst n
    have wrep : Gadgets.isU64Val w.toNat vw := (KernelPrimSpec.repU64_iff_isU64Val h w vw).mp hw
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩ := wrep
    obtain ⟨vbytes, hbytes, evTB, evArr⟩ := Gadgets.evalExpr_let_bind_inv consBody
    have calTB := callVar (v := .tuple [.field (b0 : GLF), .field (b1 : GLF),
      .field (b2 : GLF), .field (b3 : GLF), .field (b4 : GLF), .field (b5 : GLF),
      .field (b6 : GLF), .field (b7 : GLF)]) (by rfl) evTB
    obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordToBytes agree calTB
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, k1, k2, k3, k4, k5, k6, k7,
      e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := Gadgets.evalExpr_array8_inv evArr
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e0 (w := .field (b0 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e1 (w := .field (b1 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e2 (w := .field (b2 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e3 (w := .field (b3 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e4 (w := .field (b4 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e5 (w := .field (b5 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e6 (w := .field (b6 : GLF)) rfl
    obtain ⟨rfl, rfl⟩ := u8ToFieldIndex kw (by rfl) e7 (w := .field (b7 : GLF)) rfl
    have hbytesEq := byte_extract_pack (q := KernelPrimSpec.limbsVal tl) h0 h1 h2 h3 h4 h5 h6 h7
    have hcomm : w.toNat + U64.base * KernelPrimSpec.limbsVal tl =
        U64.pack b0 b1 b2 b3 b4 b5 b6 b7 + KernelPrimSpec.limbsVal tl * U64.base := by
      rw [hpack, Nat.mul_comm]
    rw [hcomm]
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hbytesEq
    refine ⟨rfl, ?_⟩
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

/-- Generalized zero-branch canonical `Field → Limbs` encoder contract for any variable name. -/
theorem fastEncodeVar_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world) {env : Loc} {varName : String} {v : GLF} {r : V}
    {h h' : Heap GLF} (resVar : env.find? (·.1 == varName) = some (varName, .field v))
    (ev : EvalExpr world [] env (qualifyExprF GLF (fastEncodeExpr (Lower.vE varName))) h r h') :
    Heap.Extends h h' ∧ RepLimbsC h' v.val r := by
  refine ⟨ev.heap_extends, ?_⟩
  simp only [fastEncodeExpr, Lower.matchE, Lower.callE, Lower.vE, Lower.qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Lower.qualifyName, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map_cons, List.map_nil, Option.map_some, Nat.cast_zero] at ev
  obtain ⟨_, _, getRes, zero | nonzero⟩ := TypedGadgets.evalExpr_match_lit_wild_inv ev
  · obtain ⟨rfl, rfl⟩ := readVar resVar getRes
    obtain ⟨hv0, evNil⟩ := zero
    have hv : v = 0 := Value.field.inj hv0
    obtain ⟨_, hrep⟩ := kernel.klimbs_nil _ r h' (callNil evNil)
    exact ⟨[], hrep, by simp [hv, KernelPrimSpec.limbsVal_nil], KernelPrimSpec.canonLimbs_nil⟩
  · obtain ⟨rfl, rfl⟩ := readVar resVar getRes
    obtain ⟨hvne, evCons⟩ := nonzero
    have hv : v ≠ 0 := fun h0 => hvne (congrArg Value.field h0)
    have hvalLt : v.val < 2 ^ 64 := lt_trans v.val_lt (by decide : StarkWire.glPrime < 2 ^ 64)
    obtain ⟨vw, vnil, h1, h2, evWord, evNil, calCons⟩ := Gadgets.evalExpr_call2_inv evCons
    obtain ⟨vbytes, _, evBytes, castWord⟩ := Gadgets.evalExpr_call1_inv evWord
    have decompose := callVar resVar evBytes
    obtain ⟨⟨bs, rfl, hle, _, _⟩, rfl⟩ := NativeGlBytesProof.toBytes_of_agreement agree decompose
    obtain ⟨rfl, rfl⟩ := NativeGlBytesProof.wordFromBytes agree castWord
    obtain ⟨_, hNilRep⟩ := kernel.klimbs_nil _ vnil h2 (callNil evNil)
    let w : UInt64 := UInt64.ofNat v.val
    have hwNat : w.toNat = v.val := by
      change (UInt64.ofNat v.val).toNat = v.val
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hvalLt]
    have hwRep : Aiur.Library.RepU64 h2 w (byteWord bs) :=
      (KernelPrimSpec.repU64_iff_isU64Val h2 w (byteWord bs)).mpr
        (by rw [hwNat, ← hle]; exact BigNatGlMul.fullWord bs)
    obtain ⟨_, hConsRep⟩ := kernel.klimbs_cons w [] (byteWord bs) vnil h2 r h' hwRep hNilRep calCons
    refine ⟨[w], hConsRep, ?_, ?_⟩
    · simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil, hwNat]
    · exact KernelPrimSpec.canonLimbs_cons_of_pos KernelPrimSpec.canonLimbs_nil
        (by simp [KernelPrimSpec.limbsVal_cons, KernelPrimSpec.limbsVal_nil, hwNat]; exact hv)

/-! ## Shared `BTVR` layout structs, decidable checkers, and inv/mk lemmas -/

section SharedLayouts

open IxCC.Fir (Program CtorInfo)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.TypedRep (dataQName)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (BTVR BTVRDataFields bigFast bigDataFieldRep
  bigDataFieldNeedsPtr BTVR_bigNat_inv BTVR_nat_inv BTVR_w8_inv)

private def allIdx {α : Type} (xs : List α) (p : Nat → α → Bool) : Bool :=
  go 0 xs
where
  go (i : Nat) : List α → Bool
    | [] => true
    | x :: rest => p i x && go (i + 1) rest

private theorem allIdx_go_spec {α : Type} {p : Nat → α → Bool} :
    ∀ {xs : List α} {off i : Nat} {x : α},
      allIdx.go p off xs = true → xs[i]? = some x → p (off + i) x = true
  | [], _, _, _, _, hi => by cases hi
  | y :: rest, off, 0, x, h, hi => by
    simp only [allIdx.go, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simpa using h.1
  | y :: rest, off, i + 1, x, h, hi => by
    simp only [allIdx.go, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hi
    have := allIdx_go_spec h.2 hi
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

private theorem allIdx_spec {α : Type} {xs : List α} {p : Nat → α → Bool}
    (h : allIdx xs p = true) {i : Nat} {x : α} (hi : xs[i]? = some x) : p i x = true := by
  simpa using allIdx_go_spec h hi

/-! ### `ExtLimbLayout`: unboxed 1-ctor 3-field `Limbs` struct (`ExtGl`) -/

/-- Unboxed single-constructor 3-field data layout whose 3 fields all lower to `.bigNat`
(`KernelPrim::Limbs`). -/
structure ExtLimbLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : Nat) (k : CtorKey) (idx : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? d = some D ∧
    ∃ sh0 sh1 sh2 : Shape, D.ctors = [(k, [sh0, sh1, sh2])] ∧
      bigDataFieldRep plan (bigFast P cert) d 0 0 sh0 = .bigNat ∧
      bigDataFieldRep plan (bigFast P cert) d 0 1 sh1 = .bigNat ∧
      bigDataFieldRep plan (bigFast P cert) d 0 2 sh2 = .bigNat
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idx]? = some e ∧ e.key = k ∧ e.arity = 3
  uniq : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = k → i = idx
  noPtr : (bigFast P cert).isPtrData d = false

/-- Decidable checker for `ExtLimbLayout`. -/
def checkExtLimbLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : Nat) (k : CtorKey) (idx : Nat) : Bool :=
  let fast := bigFast P cert
  (match cert.data? d with
   | some D =>
     match D.ctors with
     | [(k', [sh0, sh1, sh2])] =>
       decide (k' = k) &&
         decide (bigDataFieldRep plan fast d 0 0 sh0 = .bigNat) &&
         decide (bigDataFieldRep plan fast d 0 1 sh1 = .bigNat) &&
         decide (bigDataFieldRep plan fast d 0 2 sh2 = .bigNat)
     | _ => false
   | none => false) &&
  (match P.ctors[idx]? with
   | some e => decide (e.key = k) && decide (e.arity = 3)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = k) || decide (i = idx)) &&
  !fast.isPtrData d

theorem extLimbLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d : Nat} {k : CtorKey} {idx : Nat}
    (h : checkExtLimbLayout P cert plan d k idx = true) :
    ExtLimbLayout P cert plan d k idx := by
  unfold checkExtLimbLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hD, hrow⟩, huniq⟩, hptr⟩ := h
  refine ⟨?_, ?_, ?_, hptr⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' sh0 sh1 sh2 hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
        obtain ⟨⟨⟨rfl, hf0⟩, hf1⟩, hf2⟩ := hD
        exact ⟨D, hd, sh0, sh1, sh2, hc, hf0, hf1, hf2⟩
      · cases hD
    · cases hD
  · split at hrow
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact ⟨e, he, hrow.1, hrow.2⟩
    · cases hrow
  · intro i e hi hk
    have := allIdx_spec huniq hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

theorem ExtLimbLayout.btvr_inv {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d idx : Nat} {k : CtorKey}
    (L : ExtLimbLayout P cert plan d k idx) {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w) :
    ∃ (c : CtorInfo) (a0 a1 a2 : Nat) (p0 p1 p2 : SourceValue F),
      c.key = k ∧
      v = .ctor c [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)] ∧
      w = .construct (dataQName d) (ctorNameOf idx k) [p0, p1, p2] ∧
      RepLimbs h a0 p0 ∧ RepLimbs h a1 p1 ∧ RepLimbs h a2 p2 := by
  obtain ⟨D, hD, sh0, sh1, sh2, hctors, hf0, hf1, hf2⟩ := L.data
  cases hr with
  | @dataVal _ ci _ _ _ _ _ _ _ hnoPtr hdata hctor atIdx keyEq _ _ fields =>
    rw [hD] at hdata
    cases hdata
    rw [hctors] at hctor
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, hfl⟩ := hctor
      subst hfl
      have hidx := L.uniq _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      cases fields with
      | consPtr hptr => rw [hf0] at hptr; cases hptr
      | consInline _ hd0 tl0 =>
        rw [hf0] at hd0
        obtain ⟨a0, rfl, ha0⟩ := BTVR_bigNat_inv hd0
        cases tl0 with
        | consPtr hptr => rw [hf1] at hptr; cases hptr
        | consInline _ hd1 tl1 =>
          rw [hf1] at hd1
          obtain ⟨a1, rfl, ha1⟩ := BTVR_bigNat_inv hd1
          cases tl1 with
          | consPtr hptr => rw [hf2] at hptr; cases hptr
          | consInline _ hd2 tl2 =>
            rw [hf2] at hd2
            obtain ⟨a2, rfl, ha2⟩ := BTVR_bigNat_inv hd2
            cases tl2 with
            | nil => exact ⟨_, a0, a1, a2, _, _, _, hk.symm, rfl, by rw [hk], ha0, ha1, ha2⟩
    | succ ci' =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hctor
      cases hctor
  | dataPtrVal hptr =>
    rw [L.noPtr] at hptr
    cases hptr

theorem ExtLimbLayout.btvr_mk_repLimbs {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d idx : Nat} {k : CtorKey}
    (L : ExtLimbLayout P cert plan d k idx) {h : Heap F}
    {c : CtorInfo} (hk : c.key = k)
    {a0 a1 a2 : Nat} {p0 p1 p2 : SourceValue F}
    (r0 : RepLimbs h a0 p0) (r1 : RepLimbs h a1 p1) (r2 : RepLimbs h a2 p2) :
    BTVR P cert plan (bigFast P cert) h (.base (.data d))
      (.ctor c [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)])
      (.construct (dataQName d) (ctorNameOf idx k) [p0, p1, p2]) := by
  obtain ⟨D, hD, sh0, sh1, sh2, hctors, hf0, hf1, hf2⟩ := L.data
  obtain ⟨e, he, hek, har⟩ := L.row
  rw [← hk]
  exact BTVR.dataVal (ci := 0) L.noPtr hD
    (by rw [hctors, hk]; rfl) he (hek.trans hk.symm)
    (by simp [har]) (by simp [har])
    (.consInline (by rw [hf0]; rfl) (by rw [hf0]; exact BTVR.bigNat r0)
      (.consInline (by rw [hf1]; rfl) (by rw [hf1]; exact BTVR.bigNat r1)
        (.consInline (by rw [hf2]; rfl) (by rw [hf2]; exact BTVR.bigNat r2) .nil)))

theorem ExtLimbLayout.btvr_mk {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d idx : Nat} {k : CtorKey}
    (L : ExtLimbLayout P cert plan d k idx) {h : Heap F}
    {c : CtorInfo} (hk : c.key = k)
    {a0 a1 a2 : Nat} {p0 p1 p2 : SourceValue F}
    (r0 : RepLimbsC h a0 p0) (r1 : RepLimbsC h a1 p1) (r2 : RepLimbsC h a2 p2) :
    BTVR P cert plan (bigFast P cert) h (.base (.data d))
      (.ctor c [.lit (.nat a0), .lit (.nat a1), .lit (.nat a2)])
      (.construct (dataQName d) (ctorNameOf idx k) [p0, p1, p2]) :=
  L.btvr_mk_repLimbs hk r0.toRepLimbs r1.toRepLimbs r2.toRepLimbs

/-! ### `ByteStructLayout`: unboxed 1-ctor 8-field `Field` byte struct (`U64Bytes`) -/

/-- Whether a `BigRep` represents a raw-`Field` byte slot capable of holding every byte `< 256`
(`.base (.nat b)` with `b ≥ 256`, or `.base .w8`). -/
def isByteFieldRep : BigRep → Bool
  | .base (.nat b) => decide (256 ≤ b)
  | .base .w8 => true
  | _ => false

private theorem byteFieldNeedsPtr_false {fast : BigNatLower.FastRepEnv} {owner : Nat} {r : BigRep}
    (h : isByteFieldRep r = true) : bigDataFieldNeedsPtr fast owner r = false := by
  cases r with
  | bigNat => cases h
  | base br =>
    cases br <;> simp [isByteFieldRep] at h
    · rfl
    · rfl

private theorem btvr_byteField_inv {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : BigNatLower.FastRepEnv}
    {h : Heap F} {r : BigRep} {v : Fir.Val} {w : SourceValue F}
    (hbyte : isByteFieldRep r = true) (hr : BTVR P cert plan fast h r v w) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
  cases r with
  | bigNat => cases hbyte
  | base br =>
    cases br <;> simp [isByteFieldRep] at hbyte
    · obtain ⟨n, hn, rfl, rfl⟩ := BTVR_nat_inv hr
      exact ⟨n, lt_of_lt_of_le hn (Nat.min_le_right _ _), rfl, rfl⟩
    · obtain ⟨n, hn, rfl, rfl⟩ := BTVR_w8_inv hr
      exact ⟨n, lt_trans hn (by decide : 256 < natLimit), rfl, rfl⟩

private theorem btvr_byteField_mk {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : BigNatLower.FastRepEnv}
    {h : Heap F} {r : BigRep} {n : Nat}
    (hbyte : isByteFieldRep r = true) (hn : n < 256) :
    BTVR P cert plan fast h r (.lit (.nat n)) (.field (n : F)) := by
  cases r with
  | bigNat => cases hbyte
  | base br =>
    cases br <;> simp [isByteFieldRep] at hbyte
    · exact BTVR.nat (lt_min (lt_of_lt_of_le hn hbyte) (lt_trans hn (by decide : 256 < natLimit)))
    · exact BTVR.w8 hn

/-- Unboxed single-constructor 8-field data layout whose 8 fields are raw-`Field` byte slots
(`.base (.nat b)` with `b ≥ 256`, or `.base .w8`). -/
structure ByteStructLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : Nat) (k : CtorKey) (idx : Nat) : Prop where
  data : ∃ D : DataDecl CtorKey, cert.data? d = some D ∧
    ∃ fl : List Shape, D.ctors = [(k, fl)] ∧ fl.length = 8 ∧
      ∀ (i : Nat) (sh : Shape), fl[i]? = some sh →
        isByteFieldRep (bigDataFieldRep plan (bigFast P cert) d 0 i sh) = true
  row : ∃ e : IxCC.Lam.CtorInfo, P.ctors[idx]? = some e ∧ e.key = k ∧ e.arity = 8
  uniq : ∀ i (e : IxCC.Lam.CtorInfo), P.ctors[i]? = some e → e.key = k → i = idx
  noPtr : (bigFast P cert).isPtrData d = false

/-- Decidable checker for `ByteStructLayout`. -/
def checkByteStructLayout (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (d : Nat) (k : CtorKey) (idx : Nat) : Bool :=
  let fast := bigFast P cert
  (match cert.data? d with
   | some D =>
     match D.ctors with
     | [(k', fl)] =>
       decide (k' = k) && decide (fl.length = 8) &&
         allIdx fl (fun i sh => isByteFieldRep (bigDataFieldRep plan fast d 0 i sh))
     | _ => false
   | none => false) &&
  (match P.ctors[idx]? with
   | some e => decide (e.key = k) && decide (e.arity = 8)
   | none => false) &&
  allIdx P.ctors (fun i e => !decide (e.key = k) || decide (i = idx)) &&
  !fast.isPtrData d

theorem byteStructLayout_of_check {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {d : Nat} {k : CtorKey} {idx : Nat}
    (h : checkByteStructLayout P cert plan d k idx = true) :
    ByteStructLayout P cert plan d k idx := by
  unfold checkByteStructLayout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hD, hrow⟩, huniq⟩, hptr⟩ := h
  refine ⟨?_, ?_, ?_, hptr⟩
  · split at hD
    · next D hd =>
      split at hD
      · next k' fl hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
        obtain ⟨⟨rfl, hlen⟩, hall⟩ := hD
        exact ⟨D, hd, fl, hc, hlen, fun i sh hi => allIdx_spec hall hi⟩
      · cases hD
    · cases hD
  · split at hrow
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
      exact ⟨e, he, hrow.1, hrow.2⟩
    · cases hrow
  · intro i e hi hk
    have := allIdx_spec huniq hi
    simp only [hk, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

private theorem fields_byte_inv {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {h : Heap F} {d : Nat} :
    ∀ {fi : Nat} {fl : List Shape} {fs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ (i : Nat) (sh : Shape), fl[i]? = some sh →
        isByteFieldRep (bigDataFieldRep plan (bigFast P cert) d 0 (fi + i) sh) = true) →
      BTVRDataFields P cert plan (bigFast P cert) h d 0 fi fl fs ws →
      ∃ ns : List Nat, ns.length = fl.length ∧ (∀ n ∈ ns, n < natLimit) ∧
        fs = ns.map (fun n => Fir.Val.lit (.nat n)) ∧
        ws = ns.map (fun n => Value.field (n : F))
  | _, [], _, _, _, .nil => ⟨[], rfl, (fun _ hm => by cases hm), rfl, rfl⟩
  | fi, sh :: fl, _, _, hreps, .consPtr hptr _ _ _ => by
    have hb := hreps 0 sh rfl
    rw [Nat.add_zero] at hb
    rw [byteFieldNeedsPtr_false hb] at hptr
    cases hptr
  | fi, sh :: fl, _, _, hreps, .consInline _ hd tl => by
    have hb0 := hreps 0 sh rfl
    rw [Nat.add_zero] at hb0
    obtain ⟨n, hn, rfl, rfl⟩ := btvr_byteField_inv hb0 hd
    have hrest : ∀ (i : Nat) (s : Shape), fl[i]? = some s →
        isByteFieldRep (bigDataFieldRep plan (bigFast P cert) d 0 (fi + 1 + i) s) = true := by
      intro i s hi
      have := hreps (i + 1) s (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    obtain ⟨ns, hlen, hlt, rfl, rfl⟩ := fields_byte_inv hrest tl
    refine ⟨n :: ns, by simp [hlen], fun m hm => ?_, rfl, rfl⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn
    · exact hlt m hm

private theorem fields_byte_mk {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {h : Heap F} {d : Nat} :
    ∀ {fi : Nat} {fl : List Shape} {ns : List Nat},
      fl.length = ns.length →
      (∀ (i : Nat) (sh : Shape), fl[i]? = some sh →
        isByteFieldRep (bigDataFieldRep plan (bigFast P cert) d 0 (fi + i) sh) = true) →
      (∀ n ∈ ns, n < 256) →
      BTVRDataFields P cert plan (bigFast P cert) h d 0 fi fl
        (ns.map (fun n => Fir.Val.lit (.nat n)))
        (ns.map (fun n => Value.field (n : F)))
  | _, [], [], _, _, _ => .nil
  | _, [], _ :: _, hl, _, _ => by cases hl
  | _, _ :: _, [], hl, _, _ => by cases hl
  | fi, sh :: fl, n :: ns, hl, hreps, hlt => by
    have hb0 := hreps 0 sh rfl
    rw [Nat.add_zero] at hb0
    have hrest : ∀ (i : Nat) (s : Shape), fl[i]? = some s →
        isByteFieldRep (bigDataFieldRep plan (bigFast P cert) d 0 (fi + 1 + i) s) = true := by
      intro i s hi
      have := hreps (i + 1) s (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    exact .consInline (byteFieldNeedsPtr_false hb0)
      (btvr_byteField_mk hb0 (hlt n List.mem_cons_self))
      (fields_byte_mk (Nat.succ.inj hl) hrest (fun m hm => hlt m (List.mem_cons_of_mem _ hm)))

theorem ByteStructLayout.btvr_inv {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d idx : Nat} {k : CtorKey}
    (L : ByteStructLayout P cert plan d k idx) {h : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hr : BTVR P cert plan (bigFast P cert) h (.base (.data d)) v w) :
    ∃ (c : CtorInfo) (b0 b1 b2 b3 b4 b5 b6 b7 : Nat),
      c.key = k ∧
      b0 < natLimit ∧ b1 < natLimit ∧ b2 < natLimit ∧ b3 < natLimit ∧
      b4 < natLimit ∧ b5 < natLimit ∧ b6 < natLimit ∧ b7 < natLimit ∧
      v = .ctor c [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                   .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)] ∧
      w = .construct (dataQName d) (ctorNameOf idx k)
            [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
             .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)] := by
  obtain ⟨D, hD, fl, hctors, hlen, hreps⟩ := L.data
  cases hr with
  | @dataVal _ ci _ _ _ _ _ _ _ _ hdata hctor atIdx keyEq _ _ fields =>
    rw [hD] at hdata
    cases hdata
    rw [hctors] at hctor
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hctor
      obtain ⟨hk, hfl⟩ := hctor
      subst hfl
      have hidx := L.uniq _ _ atIdx (keyEq.trans hk.symm)
      subst hidx
      obtain ⟨ns, hnl, hlt, rfl, rfl⟩ :=
        fields_byte_inv (fi := 0) (fun i sh hi => by simpa using hreps i sh hi) fields
      rw [hlen] at hnl
      match ns, hnl, hlt with
      | [b0, b1, b2, b3, b4, b5, b6, b7], _, hlt =>
        refine ⟨_, b0, b1, b2, b3, b4, b5, b6, b7, hk.symm,
          hlt b0 (by simp), hlt b1 (by simp), hlt b2 (by simp), hlt b3 (by simp),
          hlt b4 (by simp), hlt b5 (by simp), hlt b6 (by simp), hlt b7 (by simp),
          rfl, by simp [hk]⟩
    | succ ci' =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hctor
      cases hctor
  | dataPtrVal hptr =>
    rw [L.noPtr] at hptr
    cases hptr

theorem ByteStructLayout.btvr_mk {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {d idx : Nat} {k : CtorKey}
    (L : ByteStructLayout P cert plan d k idx) {h : Heap F}
    {c : CtorInfo} (hk : c.key = k)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    BTVR P cert plan (bigFast P cert) h (.base (.data d))
      (.ctor c [.lit (.nat b0), .lit (.nat b1), .lit (.nat b2), .lit (.nat b3),
                .lit (.nat b4), .lit (.nat b5), .lit (.nat b6), .lit (.nat b7)])
      (.construct (dataQName d) (ctorNameOf idx k)
        [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
         .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]) := by
  obtain ⟨D, hD, fl, hctors, hlen, hreps⟩ := L.data
  obtain ⟨e, he, hek, har⟩ := L.row
  let ns : List Nat := [b0, b1, b2, b3, b4, b5, b6, b7]
  have hlt : ∀ n ∈ ns, n < 256 := by
    intro n hn
    simp only [ns, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hfields := fields_byte_mk (F := F) (P := P) (cert := cert) (plan := plan) (h := h) (d := d)
    (fi := 0) (fl := fl) (ns := ns) (by simp [ns, hlen])
    (fun i sh hi => by simpa using hreps i sh hi) hlt
  rw [← hk]
  exact BTVR.dataVal (ci := 0) L.noPtr hD (by rw [hctors, hk]; rfl) he (hek.trans hk.symm)
    (by simp [har]) (by simp [hlen, har]) hfields

end SharedLayouts

/-! ## Axiom locks -/

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.toField_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toField_world

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.lowU64Fields_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowU64Fields_world

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.fastEncodeVar_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fastEncodeVar_world

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.ExtLimbLayout.btvr_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExtLimbLayout.btvr_inv

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.ExtLimbLayout.btvr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExtLimbLayout.btvr_mk

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.ByteStructLayout.btvr_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ByteStructLayout.btvr_inv

/-- info: 'IxCC.AiurBackend.GlLimbPrimProof.ByteStructLayout.btvr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ByteStructLayout.btvr_mk

end IxCC.AiurBackend.GlLimbPrimProof
