import IxCCAiur.WitnessIOProofs
import IxCCAiur.Compression.AggrWrapEntry
import IxCCAiur.Compression.AggregateSpec
import IxCCAiur.AggrEnvelopeEntrySound
import IxCCAiur.CompiledSourceLink

open StarkWire AggregatePure

namespace AggrWrapEntry

private theorem wrapBranch (ad od : Digest32Words) (w : AggrStepWitness)
    (kind : Nat) (hkind : kind = 0 ∨ kind = 1) (hs : w.shape = kind) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapeWrap 1 kind (parseAllowedBlob ad w.allowedBytes).val ad od w) := by
  rcases hkind with rfl | rfl
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, beq_self_eq_true, ↓reduceIte]
  · simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs, show (1 == 0) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem guardAccepts (tag : Bool) (result : Nat) :
    (if tag then result else 0) = 1 ↔ tag = true ∧ result = 1 := by
  cases tag <;> simp

theorem verifyWrap_accepts (kind : Nat) (hkind : kind = 0 ∨ kind = 1)
    (ad od : Digest32Words) (allowed hint key claims proof : ByteList) :
    verifyWrap kind ad od allowed hint key claims proof = 1 ↔
      hint = .cons kind .nil ∧
        verifyAggregateStep ad od (childWitness kind allowed key claims proof) = 1 := by
  have enabled : (kind == 0 || kind == 1) = true := by
    rcases hkind with rfl | rfl <;> rfl
  unfold verifyWrap
  rw [enabled, Bool.true_and]
  let w := childWitness kind allowed key claims proof
  have hstep := wrapBranch ad od w kind hkind (by rfl)
  let pa := parseAllowedBlob ad allowed
  have guard := guardAccepts (hintIs kind hint)
    (if pa.ok == 0 then 0 else verifyShapeWrap 1 kind pa.val ad od w)
  constructor
  · intro h
    obtain ⟨ht, hr⟩ := guard.mp h
    exact ⟨(hintIs_iff kind hint).mp ht, hstep.trans hr⟩
  · rintro ⟨ht, hr⟩
    exact guard.mpr ⟨(hintIs_iff kind hint).mpr ht, hstep.symm.trans hr⟩

theorem supported_of_accepted {kind : Nat} {ad od : Digest32Words}
    {allowed hint key claims proof : ByteList} (h : verifyWrap kind ad od allowed hint key claims proof = 1) :
    kind = 0 ∨ kind = 1 := by
  by_contra hn
  obtain ⟨h0, h1⟩ := not_or.mp hn
  have disabled : (kind == 0 || kind == 1) = false := by simp [h0, h1]
  simp only [verifyWrap, disabled, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one] at h

/-- Each specialized wrap with 40-bit bounded child streams verifies a genuine child at the
original security floor and passes both the structured aggregation entry and its semantic
postcondition. -/
theorem verifyWrap_sound {kind : Nat} {ad od : Digest32Words}
    {allowed hint key claims proof : ByteList}
    (h : verifyWrap kind ad od allowed hint key claims proof = 1)
    (hstreams : VerifierEntries.streamsFit key claims proof = true) :
    let w := childWitness kind allowed key claims proof
    hint = .cons kind .nil ∧ VerifierEntries.verifyAggregation ad od w = 1 ∧
      AggregateSpec.AggregateStepAccepted ad od w := by
  dsimp only
  obtain ⟨ht, hs⟩ := (verifyWrap_accepts kind (supported_of_accepted h) ad od allowed hint key claims proof).mp h
  refine ⟨ht, (VerifierEntries.verifyAggregation_accepts _ _ _).mpr ⟨?_, hs⟩,
    AggregateSpec.verifyAggregateStep_sound hs⟩
  change ((VerifierEntries.streamsFit key claims proof && true) && true) = true
  rw [hstreams]
  rfl

section CompiledIngress

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC IxCC.AiurBackend IxCC.AiurBackend.WitnessIO IxCC.AiurBackend.KernelPrimSpec
open IxCC.AiurBackend.Backward IxCC.AiurBackend.AggrStreamABI
open IxCC.AiurBackend.Lower (qualified qualifyExprF qualifyName)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)

variable {F : Type} [Field F] [DecidableEq F]

/-- Typed byte list whose head byte is boxed as `Obj::N(b)` and whose tail is a
pointer to the next typed list constructor. -/
inductive ObjByteListRel (d : DataByteListDesc) (h : Heap F) : List UInt8 → SourceValue F → Prop where
  | nil : ObjByteListRel d h [] (.construct (qualified d.enumName) d.nilCtor [])
  | cons {b : UInt8} {bs : List UInt8} {tailAddr : Nat} {tailVal : SourceValue F}
      (tailCell : h[tailAddr]? = some tailVal) (tail : ObjByteListRel d h bs tailVal) :
      ObjByteListRel d h (b :: bs)
        (.construct (qualified d.enumName) d.consCtor
          [.construct Lower.objQName "N" [.field (b.toNat : F)],
           .ptr (.enum (qualified d.enumName)) tailAddr])

omit [DecidableEq F] in
theorem ObjByteListRel.mono {d : DataByteListDesc} {h h' : Heap F}
    {bs : List UInt8} {v : SourceValue F}
    (ext : Heap.Extends h h') (rel : ObjByteListRel d h bs v) : ObjByteListRel d h' bs v := by
  induction rel with
  | nil => exact .nil
  | cons tc _ ih => exact .cons (ext.getElem?_eq tc) ih

private theorem evalExprN_mkNil_obj_inv {world : World F} {depth : Nat}
    {d : DataByteListDesc} {locals : Environment F Nat}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExprN world depth [] locals
      (.construct (qualified d.enumName) (some []) d.nilCtor []) h r h') :
    Heap.Extends h h' ∧ ObjByteListRel d h' [] r := by
  cases ev with
  | construct hargs =>
    cases hargs
    have hInst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    rw [hInst]
    exact ⟨Heap.Extends.refl _, .nil⟩

private theorem evalExprN_mkCons_obj_inv {world : World F} {depth : Nat}
    {d : DataByteListDesc} {locals : Environment F Nat}
    {bVar : String} {eTail : Aiur.Generic.Expr F}
    {b : UInt8} {restBs : List UInt8} {r : SourceValue F} {h h' : Heap F}
    (hlB : locals.find? (·.1 == bVar) = some (bVar, .field (b.toNat : F)))
    (ev : EvalExprN world depth [] locals
      (.construct (qualified d.enumName) (some []) d.consCtor
        [.construct Lower.objQName (some []) "N" [.var bVar], .store eTail]) h r h')
    (hTailSound : ∀ vTail hTail,
      EvalExprN world depth [] locals eTail h vTail hTail →
      Heap.Extends h hTail ∧ ObjByteListRel d hTail restBs vTail) :
    Heap.Extends h h' ∧ ObjByteListRel d h' (b :: restBs) r := by
  cases ev with
  | construct hargs =>
    cases hargs with | cons evHead t1 =>
    cases t1 with | cons evSt t2 =>
    cases t2
    cases evHead with
    | construct bArgs =>
      cases bArgs with | cons evBV bEmpty =>
      cases bEmpty
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evBV
      rw [hlB] at hl; injection hl with hpeq; injection hpeq with _ hbEq; subst hbEq
      obtain ⟨vTail, hTail, evTail, rfl, rfl⟩ := evalExprN_store_inv evSt
      obtain ⟨extTail, hTailRel⟩ := hTailSound vTail hTail evTail
      have hInst : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
        simp [instanceName, Instance.symbol]
      have hObjInst : instanceName [] Lower.objQName (some []) = Lower.objQName := by
        simp [instanceName, Instance.symbol]
      rw [hInst, hObjInst]
      have hValTy : vTail.type = .enum (qualified d.enumName) := by
        cases hTailRel <;> simp
      rw [hValTy]
      exact ⟨extTail.trans (Heap.Extends.snoc _ _),
        .cons (by simp) (hTailRel.mono (Heap.Extends.snoc _ _))⟩

private theorem streamToObjByteList_sound_N
    {world : World F} (hix : IxVMIOWorld world)
    (d : DataByteListDesc) (hNoCol : Lower.hasDoubleColon d.enumName.toList = false)
    (hNoColFn : Lower.hasDoubleColon (streamToObjByteListName d).toList = false)
    (hFn : WorldHasFn world (qualified (streamToObjByteListName d)) ["s"]
      (qualifyExprF F (streamToObjByteListBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (sPtr r : SourceValue F) (h h' : Heap F),
      ByteStreamRel h bs sPtr →
      EvalFnN world depth (qualified (streamToObjByteListName d)) [sPtr] h r h' →
      Heap.Extends h h' ∧ ObjByteListRel d h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs sPtr r h h' hbs ev
    have hplain : Lower.isPlainExpr (qualifyExprF F (streamToObjByteListBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_streamToObjByteListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hFn hplain ev
    have hEnum : qualifyName d.enumName = qualified d.enumName := by
      simp [qualifyName, hNoCol]
    have hFnName : qualifyName (streamToObjByteListName d) = qualified (streamToObjByteListName d) := by
      simp [qualifyName, hNoColFn]
    have hObj : qualifyName Lower.objName = Lower.objQName := by decide
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    simp only [streamToObjByteListBody, Lower.natE, Lower.mk, Lower.matchE, Lower.callE, Lower.vE,
      qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, Option.map_some, Nat.cast_zero,
      hEnum, hFnName, hObj, hqStep] at body
    have h0 := evalExprN_step_branch_inv hix rfl hbs body
    cases bs with
    | nil => exact evalExprN_mkNil_obj_inv h0
    | cons b0 rest1 =>
      obtain ⟨r1Ptr, hRel1, ev1⟩ := h0
      have h1 := evalExprN_step_branch_inv hix rfl hRel1 ev1
      cases rest1 with
      | nil =>
        exact evalExprN_mkCons_obj_inv rfl h1 fun _ _ e => evalExprN_mkNil_obj_inv e
      | cons b1 rest2 =>
        obtain ⟨r2Ptr, hRel2, ev2⟩ := h1
        have h2 := evalExprN_step_branch_inv hix rfl hRel2 ev2
        cases rest2 with
        | nil =>
          exact evalExprN_mkCons_obj_inv rfl h2 fun _ _ e1 =>
            evalExprN_mkCons_obj_inv rfl e1 fun _ _ e0 =>
              evalExprN_mkNil_obj_inv e0
        | cons b2 rest3 =>
          obtain ⟨r3Ptr, hRel3, ev3⟩ := h2
          have h3 := evalExprN_step_branch_inv hix rfl hRel3 ev3
          cases rest3 with
          | nil =>
            exact evalExprN_mkCons_obj_inv rfl h3 fun _ _ e2 =>
              evalExprN_mkCons_obj_inv rfl e2 fun _ _ e1 =>
                evalExprN_mkCons_obj_inv rfl e1 fun _ _ e0 =>
                  evalExprN_mkNil_obj_inv e0
          | cons b3 rest4 =>
            obtain ⟨r4Ptr, hRel4, ev4⟩ := h3
            exact evalExprN_mkCons_obj_inv rfl ev4 fun _ _ e3 =>
              evalExprN_mkCons_obj_inv rfl e3 fun _ _ e2 =>
                evalExprN_mkCons_obj_inv rfl e2 fun _ _ e1 =>
                  evalExprN_mkCons_obj_inv rfl e1 fun vTail hTail evRecCall => by
                    obtain ⟨d', _, _, hlt, evRV, evRecFn⟩ := evalExprN_call1_inv evRecCall
                    obtain ⟨hlR, rfl⟩ := evalExprN_var_inv evRV; simp at hlR; subst hlR
                    exact ih d' hlt rest4 r4Ptr vTail _ hTail hRel4 evRecFn

private theorem streamToObjByteList_sound {world : World F} (hix : IxVMIOWorld world)
    {d : DataByteListDesc}
    (hNoCol : Lower.hasDoubleColon d.enumName.toList = false)
    (hNoColFn : Lower.hasDoubleColon (streamToObjByteListName d).toList = false)
    (hFn : WorldHasFn world (qualified (streamToObjByteListName d)) ["s"]
      (qualifyExprF F (streamToObjByteListBody d)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (qualified (streamToObjByteListName d)) [sPtr] h r h') :
    Heap.Extends h h' ∧ ObjByteListRel d h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact streamToObjByteList_sound_N hix d hNoCol hNoColFn hFn depth bs sPtr r h h' hbs evN

/-- Byte-stream representation matching all three branches of `AggrStreamABI.byteConverter`. -/
def LayoutInputBytes (d : AggrStreamABI.Layout) (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  if d.boxedTail then TailObjBytes d.core.bytes d.boxedBytes h bs v
  else if d.boxedBytes then ObjByteListRel d.core.bytes h bs v
  else RecursiveEntry.InputBytes d.core h bs v

omit [DecidableEq F] in
theorem LayoutInputBytes.mono {d : AggrStreamABI.Layout} {h h' : Heap F}
    {bs : List UInt8} {v : SourceValue F}
    (ext : Heap.Extends h h') (rel : LayoutInputBytes d h bs v) : LayoutInputBytes d h' bs v := by
  unfold LayoutInputBytes at rel ⊢
  by_cases ht : d.boxedTail = true
  · simp only [ht, ↓reduceIte] at rel ⊢
    exact rel.mono ext
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at rel ⊢
    by_cases hb : d.boxedBytes = true
    · simp only [hb, ↓reduceIte] at rel ⊢
      exact rel.mono ext
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at rel ⊢
      exact rel.mono ext

private theorem localName_of_noColon (name : String) (localName : ':' ∉ name.toList) :
    Lower.hasDoubleColon name.toList = false :=
  Lower.hasDoubleColon_false_of_no_colon fun _ hc eq => localName (eq ▸ hc)

private theorem converterName_noColon (d : AggrStreamABI.Layout)
    (localName : ':' ∉ d.core.bytes.enumName.toList) :
    ':' ∉ (AggrStreamABI.byteConverter d).name.toList := by
  unfold AggrStreamABI.byteConverter
  split
  · cases d.boxedBytes <;>
      simp [streamToTailObjByteListFn, streamToTailObjByteListName, String.toList_append, localName]
  · split
    · simp [streamToObjByteListFn, streamToObjByteListName, String.toList_append, localName]
    · cases hlimb : d.core.byteIsLimbs <;>
        simp [RecursiveEntry.byteConverter, hlimb, streamToDataByteListFn,
          streamToDataByteListName, String.toList_append, localName]

private theorem aggrByteVar_sound {s : Generic.Source F} (d : AggrStreamABI.Layout)
    (listLocal : ':' ∉ d.core.bytes.enumName.toList)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (spineOk : d.boxedTail = true → World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (convOk : World.checkFunction s (AggrStreamABI.byteConverter d) = true)
    {depth : Nat} {name : String} {env : Environment F Nat} {v result : SourceValue F}
    (lookup : env.find? (·.1 == name) = some (name, v))
    {bs : List UInt8} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalExprN s.world depth [] env (qualifyExprF F (Lower.callE
      (AggrStreamABI.byteConverter d).name [Lower.vE name])) h result h') :
    Heap.Extends h h' ∧ LayoutInputBytes d h' bs result := by
  have check (f : Lower.Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  have enumLocal := localName_of_noColon _ listLocal
  have fnLocal := localName_of_noColon _ (converterName_noColon d listLocal)
  have nameEq : qualifyName (AggrStreamABI.byteConverter d).name =
      qualified (AggrStreamABI.byteConverter d).name := by
    simp [qualifyName, fnLocal]
  simp only [Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
    List.map, nameEq] at ev
  obtain ⟨_, _, _, _, evar, call⟩ := evalExprN_call1_inv ev
  obtain ⟨found, rfl⟩ := evalExprN_var_inv evar
  rw [lookup] at found
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
  subst found
  have convFn := check (AggrStreamABI.byteConverter d) convOk
  unfold LayoutInputBytes
  by_cases ht : d.boxedTail = true
  · simp only [ht, ↓reduceIte]
    have hconv : AggrStreamABI.byteConverter d = streamToTailObjByteListFn d.core.bytes d.boxedBytes := by
      simp [AggrStreamABI.byteConverter, ht]
    rw [hconv] at convFn call
    have spineLocal : Lower.hasDoubleColon (streamToObjSpineName d.core.bytes).toList = false := by
      apply localName_of_noColon
      simp [streamToObjSpineName, String.toList_append, listLocal]
    have spineFn := check _ (spineOk ht)
    exact streamToTailObjByteList_sound io d.core.bytes d.boxedBytes enumLocal spineLocal
      spineFn convFn source call.toEvalFn
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : d.boxedBytes = true
    · simp only [hb, ↓reduceIte]
      have hconv : AggrStreamABI.byteConverter d = streamToObjByteListFn d.core.bytes := by
        simp [AggrStreamABI.byteConverter, ht, hb]
      rw [hconv] at convFn call
      have objLocal : Lower.hasDoubleColon (streamToObjByteListName d.core.bytes).toList = false := by
        apply localName_of_noColon
        simp [streamToObjByteListName, String.toList_append, listLocal]
      exact streamToObjByteList_sound io enumLocal objLocal convFn source call.toEvalFn
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hconv : AggrStreamABI.byteConverter d = RecursiveEntry.byteConverter d.core := by
        simp [AggrStreamABI.byteConverter, ht, hb]
      rw [hconv] at convFn call
      have dataLocal : Lower.hasDoubleColon (streamToDataByteListName d.core.bytes).toList = false := by
        apply localName_of_noColon
        simp [streamToDataByteListName, String.toList_append, listLocal]
      have hname : (RecursiveEntry.byteConverter d.core).name = streamToDataByteListName d.core.bytes ∧
          (RecursiveEntry.byteConverter d.core).params.map Prod.fst = ["s"] := by
        cases hlimb : d.core.byteIsLimbs <;>
          simp [RecursiveEntry.byteConverter, hlimb, streamToDataByteListFn]
      rw [hname.1, hname.2] at convFn
      rw [hname.1] at call
      exact RecursiveEntry.byteConverter_sound d.core enumLocal dataLocal field ops io convFn
        source call.toEvalFn

private theorem plainCheckedDigest (d : RecursiveEntry.Layout) (name : String) :
    Lower.isPlainExpr (RecursiveEntry.checkedDigest d name) = true := by
  unfold RecursiveEntry.checkedDigest
  rw [List.mapIdx_eq_zipIdx_map]
  change Lower.isPlainList _ = true
  generalize d.wordTypes.zipIdx = fields
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rcases field with ⟨ty, n⟩
    simp only [List.map_cons, Lower.isPlainList, ih, Bool.and_true]
    unfold RecursiveEntry.recordWord RecursiveEntry.checkedWord
    by_cases box : (ty == Lower.objTy) = true <;>
      by_cases limb : (ty == BigNatLower.limbsTy) = true <;> simp [box, limb] <;> rfl

private theorem evalReadSlotLet {s : Generic.Source F} {depth : Nat} {env : Environment F Nat}
    {var : String} {ch key : Nat} {body : Generic.Expr F} {h h' : Heap F} {res : SourceValue F}
    (field : FieldCompatible F) (io : IxVMIOWorld s.world) (stark : checkStarkIOFunctions s = true)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (slot : World.checkFunction s AggrStreamABI.readSlot = true)
    (ev : EvalExprN s.world depth [] env
      (.letValue (.bind var)
        (.call (qualified AggrStreamABI.readSlot.name) (some [])
          [.literal (ch : F), .literal (key : F)])
        body) h res h') :
    ∃ (bs : List UInt8) (v : SourceValue F) (mid : Heap F),
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field (ch : F), .field (key : F)] h v mid ∧
      Heap.Extends h mid ∧ ByteStreamRel mid bs v ∧ bs.length < 2 ^ 32 ∧
      EvalExprN s.world depth [] ((var, v) :: env) body mid res h' := by
  obtain ⟨v, mid, read, inner⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, _, _, _, _, _, rCh, rKey, callRead⟩ := evalExprN_call2_inv read
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv rCh
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv rKey
  obtain ⟨ext, bs, bytes, _, hlen⟩ :=
    AggrRangeABI.readSlot_sound field io stark word slot _ _ callRead.toEvalFn
  exact ⟨bs, v, mid, callRead.toEvalFn, ext, bytes, hlen, inner⟩

/-- The `AggrStreamABI.Entry` selector for the two compiled child-wrap entries:
`0` (`wrapIxvm`) and `1` (`wrapAggregate`). -/
def wrapEntry : Nat → Entry
  | 0 => .wrapIxvm
  | _ => .wrapAggregate

private theorem read_wrap_and_assert {s : Generic.Source F} {i : Nat}
    (kind : Nat) (hkind : kind = 0 ∨ kind = 1)
    (field : FieldCompatible F) (io : IxVMIOWorld s.world) (stark : checkStarkIOFunctions s = true)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (slot : World.checkFunction s AggrStreamABI.readSlot = true)
    (checked : World.checkFunction s (AggrStreamABI.wrapper (wrapEntry kind) i) = true)
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bsA bsS bsK bsC bsP : List UInt8)
      (vA vS vK vC vP : SourceValue F)
      (h1 h2 h3 h4 h5 : Heap F),
      bsA.length < 2 ^ 32 ∧ bsS.length < 2 ^ 32 ∧ bsK.length < 2 ^ 32 ∧
      bsC.length < 2 ^ 32 ∧ bsP.length < 2 ^ 32 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 3, .field 0] h vA h1 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 6, .field 0] h1 vS h2 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 1, .field (kind : F)] h2 vK h3 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 2, .field 0] h3 vC h4 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h4 vP h5 ∧
      Heap.Extends h h5 ∧
      ByteStreamRel h5 bsA vA ∧ ByteStreamRel h5 bsS vS ∧ ByteStreamRel h5 bsK vK ∧
      ByteStreamRel h5 bsC vC ∧ ByteStreamRel h5 bsP vP ∧
      EvalFn s.world (qualified (wrapEntry kind).bridgeName)
        [ds, dc, vA, vS, vK, vC, vP] h5 (.field 1) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (wrapper (wrapEntry kind) i).name) checked
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (wrapper (wrapEntry kind) i).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    rcases hkind with rfl | rfl <;> rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hwrap plain evN
  have hbody :
      EvalExprN s.world depth [] (["allowed_digest", "out_claim_digest"].zip [ds, dc])
        (qualifyExprF F (Lower.letE "allowed"
          (Lower.callE (qualified readSlot.name) [Lower.litE 3, Lower.litE 0])
          (Lower.letE "shape"
            (Lower.callE (qualified readSlot.name) [Lower.litE 6, Lower.litE 0])
            (Lower.letE "key"
              (Lower.callE (qualified readSlot.name) [Lower.litE 1, Lower.litE kind])
              (Lower.letE "claims"
                (Lower.callE (qualified readSlot.name) [Lower.litE 2, Lower.litE 0])
                (Lower.letE "proof"
                  (Lower.callE (qualified readSlot.name) [Lower.litE 0, Lower.litE 0])
                  (Lower.letE "accepted"
                    (Lower.callE (qualified (wrapEntry kind).bridgeName)
                      [Lower.vE "allowed_digest", Lower.vE "out_claim_digest",
                       Lower.vE "allowed", Lower.vE "shape", Lower.vE "key",
                       Lower.vE "claims", Lower.vE "proof"])
                    (Lower.seqE (.builtin (.assertEq (Lower.assertion
                      (if kind = 0 then "aggregation IxVM child wrap rejected"
                       else "aggregation child wrap rejected")))
                      [Lower.vE "accepted", Lower.litE 1]) (.tuple []))))))))) h (.tuple []) h' := by
    rcases hkind with rfl | rfl
    · exact body
    · exact body
  have readName : qualifyName (qualified readSlot.name) = qualified readSlot.name := by decide
  have bridgeName : qualifyName (qualified (wrapEntry kind).bridgeName) =
      qualified (wrapEntry kind).bridgeName := by
    rcases hkind with rfl | rfl <;> decide
  simp only [qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.letE, Lower.seqE, Lower.callE,
    Lower.vE, Lower.litE, Generic.Expr.map, Generic.Pattern.map, List.map, Option.map_some,
    readName, bridgeName] at hbody
  obtain ⟨bsA, vA, h1, rA, ext1, bA, hA32, hbody⟩ := evalReadSlotLet field io stark word slot hbody
  obtain ⟨bsS, vS, h2, rS, ext2, bS, hS32, hbody⟩ := evalReadSlotLet field io stark word slot hbody
  obtain ⟨bsK, vK, h3, rK, ext3, bK, hK32, hbody⟩ := evalReadSlotLet field io stark word slot hbody
  obtain ⟨bsC, vC, h4, rC, ext4, bC, hC32, hbody⟩ := evalReadSlotLet field io stark word slot hbody
  obtain ⟨bsP, vP, h5, rP, ext5, bP, hP32, hbody⟩ := evalReadSlotLet field io stark word slot hbody
  obtain ⟨accepted, finish, run, tail⟩ := evalExprN_let_bind_inv hbody
  obtain ⟨_, _, _, _, args, call⟩ := evalExprN_call_inv run
  cases args with | cons e0 args =>
  cases args with | cons e1 args =>
  cases args with | cons e2 args =>
  cases args with | cons e3 args =>
  cases args with | cons e4 args =>
  cases args with | cons e5 args =>
  cases args with | cons e6 args =>
  cases args
  obtain ⟨l0, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨l1, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨l2, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨l3, rfl⟩ := evalExprN_var_inv e3
  obtain ⟨l4, rfl⟩ := evalExprN_var_inv e4
  obtain ⟨l5, rfl⟩ := evalExprN_var_inv e5
  obtain ⟨l6, rfl⟩ := evalExprN_var_inv e6
  simp at l0 l1 l2 l3 l4 l5 l6
  subst l0 l1 l2 l3 l4 l5 l6
  obtain ⟨_, _, assertion, done⟩ := evalExprN_let_wildcard_inv tail
  obtain ⟨_, _, _, test, one, equal, _⟩ := evalExprN_assertEq_inv assertion
  obtain ⟨value, rfl⟩ := evalExprN_var_inv test
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv one
  simp at value
  subst value
  subst equal
  cases done with | tuple empty =>
  cases empty
  have ext15 := ((ext2.trans ext3).trans ext4).trans ext5
  have ext25 := (ext3.trans ext4).trans ext5
  have ext35 := ext4.trans ext5
  exact ⟨bsA, bsS, bsK, bsC, bsP, vA, vS, vK, vC, vP, h1, h2, h3, h4, _,
    hA32, hS32, hK32, hC32, hP32,
    by simpa using rA, by simpa using rS, by simpa using rK, by simpa using rC,
    by simpa using rP, ext1.trans ext15,
    bA.mono ext15, bS.mono ext25, bK.mono ext35, bC.mono ext5, bP,
    by simpa using call.toEvalFn⟩

private theorem wrap_bridge_sound {s : Generic.Source F}
    (kind : Nat) (hkind : kind = 0 ∨ kind = 1) (d : AggrStreamABI.Layout) (id : Fir.FunId)
    (digestLocal : ':' ∉ d.core.digest.enumName.toList)
    (listLocal : ':' ∉ d.core.bytes.enumName.toList)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (spine : d.boxedTail = true → World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (conv : World.checkFunction s (AggrStreamABI.byteConverter d) = true)
    (checked : World.checkFunction s (AggrStreamABI.bridge (wrapEntry kind) d id) = true)
    {bsA bsS bsK bsC bsP : List UInt8}
    {ds dc vA vS vK vC vP r : SourceValue F} {h h' : Heap F}
    (iA : ByteStreamRel h bsA vA) (iS : ByteStreamRel h bsS vS) (iK : ByteStreamRel h bsK vK)
    (iC : ByteStreamRel h bsC vC) (iP : ByteStreamRel h bsP vP)
    (ev : EvalFn s.world (qualified (wrapEntry kind).bridgeName)
      [ds, dc, vA, vS, vK, vC, vP] h r h') :
    ∃ sd cd aVal shVal kVal cVal pVal mid,
      Heap.Extends h mid ∧
      RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧
      LayoutInputBytes d mid bsA aVal ∧ LayoutInputBytes d mid bsS shVal ∧
      LayoutInputBytes d mid bsK kVal ∧ LayoutInputBytes d mid bsC cVal ∧
      LayoutInputBytes d mid bsP pVal ∧
      EvalFn s.world (qualified (Lower.funName id))
        [sd, cd, aVal, shVal, kVal, cVal, pVal] mid r h' := by
  have check (f : Lower.Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  let arguments : List Lower.Expr :=
    [RecursiveEntry.checkedDigest d.core "allowed_digest",
     RecursiveEntry.checkedDigest d.core "out_claim_digest",
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "allowed"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "shape"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "key"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "claims"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "proof"]]
  have bodyEq : (AggrStreamABI.bridge (wrapEntry kind) d id).body =
      Lower.callE (Lower.funName id) arguments := by
    rcases hkind with rfl | rfl <;> rfl
  have paramsEq : ((AggrStreamABI.bridge (wrapEntry kind) d id).params.map Prod.fst) =
      ["allowed_digest", "out_claim_digest", "allowed", "shape", "key", "claims", "proof"] := by
    rcases hkind with rfl | rfl <;> rfl
  have plain : Lower.isPlainExpr (qualifyExprF F (AggrStreamABI.bridge (wrapEntry kind) d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF, bodyEq]
    simp [arguments, Lower.callE, Lower.vE, Lower.isPlainExpr, Lower.isPlainList, plainCheckedDigest]
  obtain ⟨_, run⟩ := evalFnN_plain_inv (check _ checked) plain evN
  rw [bodyEq, paramsEq] at run
  have qc : qualifyExprF F (Lower.callE (Lower.funName id) arguments) =
      .call (qualified (Lower.funName id)) (some []) (arguments.map (qualifyExprF F)) := by
    simp [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  simp only [arguments, List.map_cons, List.map_nil] at run
  obtain ⟨_, _, _, _, args, call⟩ := evalExprN_call_inv run
  cases args with | cons e0 args =>
  cases args with | cons e1 args =>
  cases args with | cons e2 args =>
  cases args with | cons e3 args =>
  cases args with | cons e4 args =>
  cases args with | cons e5 args =>
  cases args with | cons e6 args =>
  cases args
  have dLoc := localName_of_noColon _ digestLocal
  have wordBody : WorldHasFn s.world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body) := by
    have hw := check ParamsEntry.checkU32Fn word
    simpa only [ParamsEntry.checkU32Fn, List.map_cons, List.map_nil] using hw
  obtain ⟨xs, ext0, eqa, repa⟩ := RecursiveEntry.checkedDigest_sound d.core dLoc field ops io
    wordBody (name := "allowed_digest") (pub := ds) (by rfl) e0
  obtain ⟨ys, ext1, eqc, repc⟩ := RecursiveEntry.checkedDigest_sound d.core dLoc field ops io
    wordBody (name := "out_claim_digest") (pub := dc) (by rfl) e1
  have ext01 := ext0.trans ext1
  obtain ⟨ext2, rA⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "allowed") (v := vA) (by rfl) (iA.mono ext01) e2
  have ext02 := ext01.trans ext2
  obtain ⟨ext3, rS⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "shape") (v := vS) (by rfl) (iS.mono ext02) e3
  have ext03 := ext02.trans ext3
  obtain ⟨ext4, rK⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "key") (v := vK) (by rfl) (iK.mono ext03) e4
  have ext04 := ext03.trans ext4
  obtain ⟨ext5, rC⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "claims") (v := vC) (by rfl) (iC.mono ext04) e5
  have ext05 := ext04.trans ext5
  obtain ⟨ext6, rP⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "proof") (v := vP) (by rfl) (iP.mono ext05) e6
  have hd : RecursiveEntry.InputDigest d.core _ ds _ := ⟨xs, eqa, repa⟩
  have hc : RecursiveEntry.InputDigest d.core _ dc _ := ⟨ys, eqc, repc⟩
  have ext26 := (((ext2.trans ext3).trans ext4).trans ext5).trans ext6
  have ext36 := ((ext3.trans ext4).trans ext5).trans ext6
  have ext46 := (ext4.trans ext5).trans ext6
  have ext56 := ext5.trans ext6
  exact ⟨_, _, _, _, _, _, _, _, ext05.trans ext6,
    hd.mono (ext1.trans ext26), hc.mono ext26,
    rA.mono ext36, rS.mono ext46, rK.mono ext56, rC.mono ext6, rP,
    call.toEvalFn⟩

/-- Checked ingress preconditions for a compiled child-wrap entry (`kind = 0` for
`Entry.wrapIxvm`, `kind = 1` for `Entry.wrapAggregate`). -/
structure CheckedWrapIngress (kind : Nat) (program : Generic.Program Nat) (s : Generic.Source F)
    (d : AggrStreamABI.Layout) (root : Fir.FunId) (i : Nat) : Prop where
  kind_ok : kind = 0 ∨ kind = 1
  layout : AggrStreamABI.layoutFor program root (wrapEntry kind).slots.length = .ok d
  digestName : ':' ∉ d.core.digest.enumName.toList
  listName : ':' ∉ d.core.bytes.enumName.toList
  reader : checkStarkIOFunctions s = true
  generated : (AggrStreamABI.functions (wrapEntry kind) d root i).all (World.checkFunction s) = true

private theorem digits_noColon (n : Nat) : ':' ∉ Lower.natDigits n := by
  have digit : ∀ i : Fin 10, ':' ≠ Nat.digitChar i.val := by decide
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Lower.natDigits]
    split
    · next small =>
        simp only [List.mem_singleton]
        exact digit ⟨n, small⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨ih (n / 10) (by omega), digit ⟨n % 10, by omega⟩⟩

private theorem dataName_local (n : Nat) : ':' ∉ (TypedRep.dataName n).toList := by
  intro member
  rw [TypedRep.dataName, String.toList_ofList] at member
  rcases List.mem_cons.mp member with eq | tail
  · exact absurd eq (by decide)
  · exact digits_noColon n tail

/-- Construct `CheckedWrapIngress` from the inspector, generated data names,
and the prepared-World checks used by the aggregation driver. -/
theorem checkedWrapIngress_of_dataNames {kind : Nat} (hkind : kind = 0 ∨ kind = 1)
    {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root i digestId bytesId : Nat}
    (layout : AggrStreamABI.layoutFor program root (wrapEntry kind).slots.length = .ok d)
    (digest : d.core.digest.enumName = TypedRep.dataName digestId)
    (bytes : d.core.bytes.enumName = TypedRep.dataName bytesId)
    (checked : ((AggrStreamABI.functions (wrapEntry kind) d root i).all (World.checkFunction s) &&
      checkStarkIOFunctions s) = true) : CheckedWrapIngress kind program s d root i := by
  obtain ⟨helpers, reader⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨hkind, layout, digest ▸ dataName_local digestId, bytes ▸ dataName_local bytesId, reader, helpers⟩

/-- Both public digests and all five private advice slots (`(3,0)`, `(6,0)`, `(1,kind)`,
`(2,0)`, `(0,0)`) are read via `readSlot`, converted faithfully according to the inspected
layout, and passed to the selected child-wrap root, which returns one. -/
def WrapAcceptedCall (kind : Nat) (world : World F) (d : AggrStreamABI.Layout) (root : Fir.FunId)
    (allowedDigest outClaimDigest : SourceValue F) (h h' : Heap F) : Prop :=
  d.core.wordTypes.length = 8 ∧
  ∃ (bsA bsS bsK bsC bsP : List UInt8)
    (vA vS vK vC vP : SourceValue F)
    (sd cd aVal shVal kVal cVal pVal : SourceValue F)
    (h1 h2 h3 h4 h5 mid : Heap F),
    bsA.length < 2 ^ 32 ∧ bsS.length < 2 ^ 32 ∧ bsK.length < 2 ^ 32 ∧
    bsC.length < 2 ^ 32 ∧ bsP.length < 2 ^ 32 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 3, .field 0] h vA h1 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 6, .field 0] h1 vS h2 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 1, .field (kind : F)] h2 vK h3 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 2, .field 0] h3 vC h4 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h4 vP h5 ∧
    Heap.Extends h h5 ∧ Heap.Extends h5 mid ∧
    ByteStreamRel h5 bsA vA ∧ ByteStreamRel h5 bsS vS ∧ ByteStreamRel h5 bsK vK ∧
    ByteStreamRel h5 bsC vC ∧ ByteStreamRel h5 bsP vP ∧
    RecursiveEntry.InputDigest d.core mid allowedDigest sd ∧
    RecursiveEntry.InputDigest d.core mid outClaimDigest cd ∧
    LayoutInputBytes d mid bsA aVal ∧ LayoutInputBytes d mid bsS shVal ∧
    LayoutInputBytes d mid bsK kVal ∧ LayoutInputBytes d mid bsC cVal ∧
    LayoutInputBytes d mid bsP pVal ∧
    EvalFn world (qualified (Lower.funName root))
      [sd, cd, aVal, shVal, kVal, cVal, pVal] mid (.field 1) h'

/-- Backward soundness for a checked unit-returning wrap wrapper (shape 0 or shape 1). -/
theorem wrap_entry_calls_selected {kind : Nat} {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedWrapIngress kind program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [allowed, claim] h (.tuple []) h') :
    WrapAcceptedCall kind s.world d root allowed claim h h' := by
  have all := List.all_eq_true.mp checks.generated
  have containCore (f : Lower.Fn) (member : f ∈
      [ParamsEntry.checkU32Fn, AggrStreamABI.byteConverter d, AggrStreamABI.readSlot,
       AggrStreamABI.bridge (wrapEntry kind) d root, AggrStreamABI.wrapper (wrapEntry kind) i]) :
      World.checkFunction s f = true := by
    apply all f
    unfold AggrStreamABI.functions
    exact List.mem_append_right _ member
  have containSpine (ht : d.boxedTail = true) :
      World.checkFunction s (streamToObjSpineFn d.core.bytes) = true := by
    apply all
    simp [AggrStreamABI.functions, ht]
  obtain ⟨bsA, bsS, bsK, bsC, bsP, vA, vS, vK, vC, vP,
      h1, h2, h3, h4, h5, hA32, hS32, hK32, hC32, hP32, rA, rS, rK, rC, rP, extR,
      bA, bS, bK, bC, bP, call⟩ :=
    read_wrap_and_assert kind checks.kind_ok field io checks.reader
      (containCore _ (by simp)) (containCore _ (by simp)) (containCore _ (by simp)) ev
  obtain ⟨sd, cd, aVal, shVal, kVal, cVal, pVal, mid, extB,
      hsd, hcd, ha, hs, hk, hc, hp, selected⟩ :=
    wrap_bridge_sound kind checks.kind_ok d root checks.digestName checks.listName field ops io
      (containCore _ (by simp)) containSpine (containCore _ (by simp)) (containCore _ (by simp))
      bA bS bK bC bP call
  exact ⟨AggrStreamABI.layoutFor_eight checks.layout,
    bsA, bsS, bsK, bsC, bsP, vA, vS, vK, vC, vP,
    sd, cd, aVal, shVal, kVal, cVal, pVal, h1, h2, h3, h4, h5, mid,
    hA32, hS32, hK32, hC32, hP32,
    rA, rS, rK, rC, rP, extR, extB, bA, bS, bK, bC, bP,
    hsd, hcd, ha, hs, hk, hc, hp, selected⟩

/-- An accepted call at the public wrap alias (`MultiStark::ix_aggr_wrap_ixvm` for `kind = 0`,
`MultiStark::ix_aggr_wrap_aggregate` for `kind = 1`) reaches the selected verifier on both
public digests and all five faithfully converted private streams. -/
theorem wrap_alias_calls_selected {kind : Nat} {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedWrapIngress kind program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = (wrapEntry kind).publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (wrapEntry kind).publicName [allowed, claim] h (.tuple []) h') :
    WrapAcceptedCall kind s.world d root allowed claim h h' := by
  rw [← publicName] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped aliasChecked ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  exact wrap_entry_calls_selected checks field ops io inner

/-- Specialized ingress theorem for `MultiStark::ix_aggr_wrap_ixvm` (shape 0). -/
theorem wrapIxvm_alias_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedWrapIngress 0 program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.wrapIxvm.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.wrapIxvm.publicName [allowed, claim] h (.tuple []) h') :
    WrapAcceptedCall 0 s.world d root allowed claim h h' :=
  wrap_alias_calls_selected checks field ops io wrapped aliasChecked publicName target pass ev

/-- Specialized ingress theorem for `MultiStark::ix_aggr_wrap_aggregate` (shape 1). -/
theorem wrapAggregate_alias_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedWrapIngress 1 program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.wrapAggregate.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.wrapAggregate.publicName [allowed, claim] h (.tuple []) h') :
    WrapAcceptedCall 1 s.world d root allowed claim h h' :=
  wrap_alias_calls_selected checks field ops io wrapped aliasChecked publicName target pass ev

/-- End-to-end compiled wrap entry soundness (shape 0 or shape 1): composes
`wrap_alias_calls_selected` with a compiler backward-soundness bridge for `root` and
`verifyWrap_sound` to obtain the shape hint check, structured aggregation acceptance, and
`AggregateSpec.AggregateStepAccepted`. -/
theorem wrap_compiled_sound {kind : Nat} {program : Generic.Program Nat}
    {s : Generic.Source Ix.Cert.MultiStark.Fp}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedWrapIngress kind program s d root i)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = (wrapEntry kind).publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    (hComp : ∀ {a b : Ix.Cert.IxVMBridge.Digest8}
      {bsA bsS bsK bsC bsP : List UInt8}
      {sd cd aVal shVal kVal cVal pVal : SourceValue Ix.Cert.MultiStark.Fp}
      {mid h' : Heap Ix.Cert.MultiStark.Fp},
      RecursiveEntry.InputDigest d.core mid (IxVM.Refinement.digest8Value a) sd →
      RecursiveEntry.InputDigest d.core mid (IxVM.Refinement.digest8Value b) cd →
      LayoutInputBytes d mid bsA aVal → LayoutInputBytes d mid bsS shVal →
      LayoutInputBytes d mid bsK kVal → LayoutInputBytes d mid bsC cVal →
      LayoutInputBytes d mid bsP pVal →
      EvalFn s.world (qualified (Lower.funName root))
        [sd, cd, aVal, shVal, kVal, cVal, pVal] mid (.field 1) h' →
      verifyWrap kind
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b)
        (WireBridge.ofBytes bsA) (WireBridge.ofBytes bsS) (WireBridge.ofBytes bsK)
        (WireBridge.ofBytes bsC) (WireBridge.ofBytes bsP) = 1)
    {a b : Ix.Cert.IxVMBridge.Digest8} {h h' : Heap Ix.Cert.MultiStark.Fp}
    (ev : EvalFn s.world (wrapEntry kind).publicName
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] h (.tuple []) h') :
    ∃ (bsA bsS bsK bsC bsP : List UInt8),
      let w := childWitness kind (WireBridge.ofBytes bsA) (WireBridge.ofBytes bsK)
        (WireBridge.ofBytes bsC) (WireBridge.ofBytes bsP)
      WireBridge.ofBytes bsS = .cons kind .nil ∧
      VerifierEntries.verifyAggregation
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b) w = 1 ∧
      AggregateSpec.AggregateStepAccepted
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b) w := by
  have hcall := wrap_alias_calls_selected checks
    TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible ops io
    wrapped aliasChecked publicName target pass ev
  obtain ⟨_, bsA, bsS, bsK, bsC, bsP, _, _, _, _, _,
      sd, cd, aVal, shVal, kVal, cVal, pVal, _, _, _, _, _, mid,
      _, _, hK32, hC32, hP32,
      _, _, _, _, _, _, _, _, _, _, _, _,
      hsd, hcd, ha, hs, hk, hc, hp, hroot⟩ := hcall
  have hv := hComp hsd hcd ha hs hk hc hp hroot
  have mkFit (bs : List UInt8) (h : bs.length < 2 ^ 32) :
      VerifierEntries.streamFits (WireBridge.ofBytes bs) VerifierEntries.streamLimit = true := by
    apply VerifierEntries.streamFits_of_len_lt
    · simp [WireBridge.byteListLen_ofBytes]; omega
    · clear h; induction bs with
      | nil => trivial
      | cons b rest ih => exact ⟨b.toNat_lt, ih⟩
  have hstreams : VerifierEntries.streamsFit (WireBridge.ofBytes bsK) (WireBridge.ofBytes bsC)
      (WireBridge.ofBytes bsP) = true := by
    simp [VerifierEntries.streamsFit, mkFit bsK hK32, mkFit bsC hC32, mkFit bsP hP32]
  exact ⟨bsA, bsS, bsK, bsC, bsP, verifyWrap_sound hv hstreams⟩

end CompiledIngress

/-- info: 'AggrWrapEntry.verifyWrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyWrap_sound

/-- info: 'AggrWrapEntry.wrap_entry_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrap_entry_calls_selected

/-- info: 'AggrWrapEntry.wrapIxvm_alias_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapIxvm_alias_calls_selected

/-- info: 'AggrWrapEntry.wrapAggregate_alias_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrapAggregate_alias_calls_selected

/-- info: 'AggrWrapEntry.wrap_compiled_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrap_compiled_sound

end AggrWrapEntry
