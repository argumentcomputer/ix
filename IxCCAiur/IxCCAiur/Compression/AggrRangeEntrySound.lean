import IxCCAiur.WitnessIOProofs
import IxCCAiur.Compression.AggrRangeEntry
import IxCCAiur.Compression.AggregateSpec
import IxCCAiur.AggrEnvelopeEntrySound
import IxCCAiur.CompiledSourceLink

open StarkWire AggregatePure

namespace AggrStreamEntry

private theorem rangeBranch (ad od : Digest32Words) (w : AggrStepWitness) (hs : w.shape = 10) :
    verifyAggregateStep ad od w =
      (if (parseAllowedBlob ad w.allowedBytes).ok == 0 then 0 else
        verifyShapeRangeLeaf 1 (parseAllowedBlob ad w.allowedBytes).val od w) := by
  simp only [verifyAggregateStep, verifyAggregateStepWithFloor, hs,
    show (10 == 0) = false from rfl, show (10 == 1) = false from rfl,
    show (10 == 2) = false from rfl, show (10 == 3) = false from rfl,
    show (10 == 4) = false from rfl, show (10 == 5) = false from rfl,
    show (10 == 6) = false from rfl, show (10 == 7) = false from rfl,
    show (10 == 8) = false from rfl, show (10 == 9) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem guardAccepts (tag : Bool) (result : Nat) :
    (if tag then result else 0) = 1 ↔ tag = true ∧ result = 1 := by
  cases tag <;> simp

theorem verifyRangeLeaf_accepts (ad od : Digest32Words)
    (allowed hint vk output preamble shards : ByteList) :
    verifyRangeLeaf ad od allowed hint vk output preamble shards = 1 ↔
      hint = .cons 10 .nil ∧
        verifyAggregateStep ad od (rangeWitness allowed vk output preamble shards) = 1 := by
  let w := rangeWitness allowed vk output preamble shards
  have hstep := rangeBranch ad od w (by rfl)
  let pa := parseAllowedBlob ad allowed
  have guard := guardAccepts (rangeHint hint)
    (if pa.ok == 0 then 0 else verifyShapeRangeLeaf 1 pa.val od w)
  constructor
  · intro h
    obtain ⟨ht, hr⟩ := guard.mp h
    exact ⟨(rangeHint_iff hint).mp ht, hstep.trans hr⟩
  · rintro ⟨ht, hr⟩
    exact guard.mpr ⟨(rangeHint_iff hint).mpr ht, hstep.symm.trans hr⟩

/-- Acceptance with 40-bit bounded range streams also passes the complete structured aggregation
entry, including its byte length and canonicality checks on both child slots and the range streams. -/
theorem verifyRangeLeaf_full {ad od : Digest32Words}
    {allowed hint vk output preamble shards : ByteList}
    (h : verifyRangeLeaf ad od allowed hint vk output preamble shards = 1)
    (hstreams : VerifierEntries.streamsFit vk preamble shards = true) :
    VerifierEntries.verifyAggregation ad od (rangeWitness allowed vk output preamble shards) = 1 := by
  obtain ⟨_, hstep⟩ :=
    (verifyRangeLeaf_accepts ad od allowed hint vk output preamble shards).mp h
  apply (VerifierEntries.verifyAggregation_accepts ad od _).mpr
  exact ⟨hstreams, hstep⟩

/-- The same two public digests and the five data streams determine an accepted
aggregation step. Its shape-10 postcondition covers the full interval and residual. -/
theorem verifyRangeLeaf_sound {ad od : Digest32Words}
    {allowed hint vk output preamble shards : ByteList}
    (h : verifyRangeLeaf ad od allowed hint vk output preamble shards = 1) :
    hint = .cons 10 .nil ∧
      AggregateSpec.AggregateStepAccepted ad od (rangeWitness allowed vk output preamble shards) := by
  obtain ⟨ht, hstep⟩ :=
    (verifyRangeLeaf_accepts ad od allowed hint vk output preamble shards).mp h
  exact ⟨ht, AggregateSpec.verifyAggregateStep_sound hstep⟩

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

theorem streamToObjByteList_sound {world : World F} (hix : IxVMIOWorld world)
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

private theorem read_rangeLeaf_and_assert {s : Generic.Source F} {i : Nat}
    (field : FieldCompatible F) (io : IxVMIOWorld s.world) (stark : checkStarkIOFunctions s = true)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (slot : World.checkFunction s AggrStreamABI.readSlot = true)
    (checked : World.checkFunction s (AggrStreamABI.wrapper .rangeLeaf i) = true)
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bsA bsS bsK bsO bsP bsSh : List UInt8)
      (vA vS vK vO vP vSh : SourceValue F)
      (h1 h2 h3 h4 h5 h6 : Heap F),
      bsA.length < 2 ^ 32 ∧ bsS.length < 2 ^ 32 ∧ bsK.length < 2 ^ 32 ∧
      bsO.length < 2 ^ 32 ∧ bsP.length < 2 ^ 32 ∧ bsSh.length < 2 ^ 32 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 3, .field 0] h vA h1 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 6, .field 0] h1 vS h2 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 1, .field 0] h2 vK h3 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 2, .field 2] h3 vO h4 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h4 vP h5 ∧
      EvalFn s.world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 1] h5 vSh h6 ∧
      Heap.Extends h h6 ∧
      ByteStreamRel h6 bsA vA ∧ ByteStreamRel h6 bsS vS ∧ ByteStreamRel h6 bsK vK ∧
      ByteStreamRel h6 bsO vO ∧ ByteStreamRel h6 bsP vP ∧ ByteStreamRel h6 bsSh vSh ∧
      EvalFn s.world (qualified Entry.rangeLeaf.bridgeName)
        [ds, dc, vA, vS, vK, vO, vP, vSh] h6 (.field 1) h' := by
  have hwrap := World.worldHasFn_of_check s
    (InlineFuseDriverBridge.head?_ne_dollar_of_qualified (wrapper .rangeLeaf i).name) checked
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (wrapper .rangeLeaf i).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hwrap plain evN
  change EvalExprN _ _ _ (["allowed_digest", "out_claim_digest"].zip [ds, dc])
    (qualifyExprF F (Lower.letE "allowed"
      (Lower.callE (qualified readSlot.name) [Lower.litE 3, Lower.litE 0])
      (Lower.letE "shape"
        (Lower.callE (qualified readSlot.name) [Lower.litE 6, Lower.litE 0])
        (Lower.letE "key"
          (Lower.callE (qualified readSlot.name) [Lower.litE 1, Lower.litE 0])
          (Lower.letE "output"
            (Lower.callE (qualified readSlot.name) [Lower.litE 2, Lower.litE 2])
            (Lower.letE "preamble"
              (Lower.callE (qualified readSlot.name) [Lower.litE 0, Lower.litE 0])
              (Lower.letE "shards"
                (Lower.callE (qualified readSlot.name) [Lower.litE 0, Lower.litE 1])
                (Lower.letE "accepted"
                  (Lower.callE (qualified Entry.rangeLeaf.bridgeName)
                    [Lower.vE "allowed_digest", Lower.vE "out_claim_digest",
                     Lower.vE "allowed", Lower.vE "shape", Lower.vE "key",
                     Lower.vE "output", Lower.vE "preamble", Lower.vE "shards"])
                  (Lower.seqE (.builtin (.assertEq (Lower.assertion "aggregation range leaf rejected"))
                    [Lower.vE "accepted", Lower.litE 1]) (.tuple [])))))))))) h (.tuple []) h' at body
  have readName : qualifyName (qualified readSlot.name) = qualified readSlot.name := by decide
  have bridgeName : qualifyName (qualified Entry.rangeLeaf.bridgeName) =
      qualified Entry.rangeLeaf.bridgeName := by decide
  simp only [qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Lower.letE, Lower.seqE, Lower.callE,
    Lower.vE, Lower.litE, Generic.Expr.map, Generic.Pattern.map, List.map, Option.map_some,
    readName, bridgeName] at body
  obtain ⟨bsA, vA, h1, rA, ext1, bA, hA32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨bsS, vS, h2, rS, ext2, bS, hS32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨bsK, vK, h3, rK, ext3, bK, hK32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨bsO, vO, h4, rO, ext4, bO, hO32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨bsP, vP, h5, rP, ext5, bP, hP32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨bsSh, vSh, h6, rSh, ext6, bSh, hSh32, body⟩ := evalReadSlotLet field io stark word slot body
  obtain ⟨accepted, finish, run, tail⟩ := evalExprN_let_bind_inv body
  obtain ⟨_, _, _, _, args, call⟩ := evalExprN_call_inv run
  cases args with | cons e0 args =>
  cases args with | cons e1 args =>
  cases args with | cons e2 args =>
  cases args with | cons e3 args =>
  cases args with | cons e4 args =>
  cases args with | cons e5 args =>
  cases args with | cons e6 args =>
  cases args with | cons e7 args =>
  cases args
  obtain ⟨l0, rfl⟩ := evalExprN_var_inv e0
  obtain ⟨l1, rfl⟩ := evalExprN_var_inv e1
  obtain ⟨l2, rfl⟩ := evalExprN_var_inv e2
  obtain ⟨l3, rfl⟩ := evalExprN_var_inv e3
  obtain ⟨l4, rfl⟩ := evalExprN_var_inv e4
  obtain ⟨l5, rfl⟩ := evalExprN_var_inv e5
  obtain ⟨l6, rfl⟩ := evalExprN_var_inv e6
  obtain ⟨l7, rfl⟩ := evalExprN_var_inv e7
  simp at l0 l1 l2 l3 l4 l5 l6 l7
  subst l0 l1 l2 l3 l4 l5 l6 l7
  obtain ⟨_, _, assertion, done⟩ := evalExprN_let_wildcard_inv tail
  obtain ⟨_, _, _, test, one, equal, _⟩ := evalExprN_assertEq_inv assertion
  obtain ⟨value, rfl⟩ := evalExprN_var_inv test
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv one
  simp at value
  subst value
  subst equal
  cases done with | tuple empty =>
  cases empty
  have ext16 := (((ext2.trans ext3).trans ext4).trans ext5).trans ext6
  have ext26 := ((ext3.trans ext4).trans ext5).trans ext6
  have ext36 := (ext4.trans ext5).trans ext6
  have ext46 := ext5.trans ext6
  exact ⟨bsA, bsS, bsK, bsO, bsP, bsSh, vA, vS, vK, vO, vP, vSh, h1, h2, h3, h4, h5, _,
    hA32, hS32, hK32, hO32, hP32, hSh32,
    by simpa using rA, by simpa using rS, by simpa using rK, by simpa using rO,
    by simpa using rP, by simpa using rSh, ext1.trans ext16,
    bA.mono ext16, bS.mono ext26, bK.mono ext36, bO.mono ext46, bP.mono ext6, bSh,
    by simpa using call.toEvalFn⟩

private theorem rangeLeaf_bridge_sound {s : Generic.Source F} (d : AggrStreamABI.Layout) (id : Fir.FunId)
    (digestLocal : ':' ∉ d.core.digest.enumName.toList)
    (listLocal : ':' ∉ d.core.bytes.enumName.toList)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (word : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (spine : d.boxedTail = true → World.checkFunction s (streamToObjSpineFn d.core.bytes) = true)
    (conv : World.checkFunction s (AggrStreamABI.byteConverter d) = true)
    (checked : World.checkFunction s (AggrStreamABI.bridge .rangeLeaf d id) = true)
    {bsA bsS bsK bsO bsP bsSh : List UInt8}
    {ds dc vA vS vK vO vP vSh r : SourceValue F} {h h' : Heap F}
    (iA : ByteStreamRel h bsA vA) (iS : ByteStreamRel h bsS vS) (iK : ByteStreamRel h bsK vK)
    (iO : ByteStreamRel h bsO vO) (iP : ByteStreamRel h bsP vP) (iSh : ByteStreamRel h bsSh vSh)
    (ev : EvalFn s.world (qualified Entry.rangeLeaf.bridgeName)
      [ds, dc, vA, vS, vK, vO, vP, vSh] h r h') :
    ∃ sd cd aVal shVal kVal oVal pVal sVal mid,
      Heap.Extends h mid ∧
      RecursiveEntry.InputDigest d.core mid ds sd ∧
      RecursiveEntry.InputDigest d.core mid dc cd ∧
      LayoutInputBytes d mid bsA aVal ∧ LayoutInputBytes d mid bsS shVal ∧
      LayoutInputBytes d mid bsK kVal ∧ LayoutInputBytes d mid bsO oVal ∧
      LayoutInputBytes d mid bsP pVal ∧ LayoutInputBytes d mid bsSh sVal ∧
      EvalFn s.world (qualified (Lower.funName id))
        [sd, cd, aVal, shVal, kVal, oVal, pVal, sVal] mid r h' := by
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
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "output"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "preamble"],
     Lower.callE (AggrStreamABI.byteConverter d).name [Lower.vE "shards"]]
  have bodyEq : (AggrStreamABI.bridge .rangeLeaf d id).body = Lower.callE (Lower.funName id) arguments := rfl
  have plain : Lower.isPlainExpr (qualifyExprF F (AggrStreamABI.bridge .rangeLeaf d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF, bodyEq]
    simp [arguments, Lower.callE, Lower.vE, Lower.isPlainExpr, Lower.isPlainList, plainCheckedDigest]
  obtain ⟨_, run⟩ := evalFnN_plain_inv (check _ checked) plain evN
  rw [bodyEq] at run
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
  cases args with | cons e7 args =>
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
  obtain ⟨ext5, rO⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "output") (v := vO) (by rfl) (iO.mono ext04) e5
  have ext05 := ext04.trans ext5
  obtain ⟨ext6, rP⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "preamble") (v := vP) (by rfl) (iP.mono ext05) e6
  have ext06 := ext05.trans ext6
  obtain ⟨ext7, rSh⟩ := aggrByteVar_sound d listLocal field ops io spine conv
    (name := "shards") (v := vSh) (by rfl) (iSh.mono ext06) e7
  have hd : RecursiveEntry.InputDigest d.core _ ds _ := ⟨xs, eqa, repa⟩
  have hc : RecursiveEntry.InputDigest d.core _ dc _ := ⟨ys, eqc, repc⟩
  have ext27 := ((((ext2.trans ext3).trans ext4).trans ext5).trans ext6).trans ext7
  have ext37 := (((ext3.trans ext4).trans ext5).trans ext6).trans ext7
  have ext47 := ((ext4.trans ext5).trans ext6).trans ext7
  have ext57 := (ext5.trans ext6).trans ext7
  have ext67 := ext6.trans ext7
  exact ⟨_, _, _, _, _, _, _, _, _, ext06.trans ext7,
    hd.mono (ext1.trans ext27), hc.mono ext27,
    rA.mono ext37, rS.mono ext47, rK.mono ext57, rO.mono ext67, rP.mono ext7, rSh,
    call.toEvalFn⟩

/-- Checked ingress preconditions for the compiled range-leaf entry (`Entry.rangeLeaf`,
shape 10) across all three byte-list representations supported by `AggrStreamABI.layoutFor`. -/
structure CheckedRangeLeafIngress (program : Generic.Program Nat) (s : Generic.Source F)
    (d : AggrStreamABI.Layout) (root : Fir.FunId) (i : Nat) : Prop where
  layout : AggrStreamABI.layoutFor program root Entry.rangeLeaf.slots.length = .ok d
  digestName : ':' ∉ d.core.digest.enumName.toList
  listName : ':' ∉ d.core.bytes.enumName.toList
  reader : checkStarkIOFunctions s = true
  generated : (AggrStreamABI.functions .rangeLeaf d root i).all (World.checkFunction s) = true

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

/-- Construct `CheckedRangeLeafIngress` from the inspector, generated data names,
and the prepared-World checks used by the aggregation driver. -/
theorem checkedRangeLeafIngress_of_dataNames {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root i digestId bytesId : Nat}
    (layout : AggrStreamABI.layoutFor program root Entry.rangeLeaf.slots.length = .ok d)
    (digest : d.core.digest.enumName = TypedRep.dataName digestId)
    (bytes : d.core.bytes.enumName = TypedRep.dataName bytesId)
    (checked : ((AggrStreamABI.functions .rangeLeaf d root i).all (World.checkFunction s) &&
      checkStarkIOFunctions s) = true) : CheckedRangeLeafIngress program s d root i := by
  obtain ⟨helpers, reader⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨layout, digest ▸ dataName_local digestId, bytes ▸ dataName_local bytesId, reader, helpers⟩

/-- Both public digests and all six private advice slots (`(3,0)`, `(6,0)`, `(1,0)`,
`(2,2)`, `(0,0)`, `(0,1)`) are read via `readSlot`, converted faithfully according to
the inspected layout, and passed to the selected range-leaf root, which returns one. -/
def RangeLeafAcceptedCall (world : World F) (d : AggrStreamABI.Layout) (root : Fir.FunId)
    (allowedDigest outClaimDigest : SourceValue F) (h h' : Heap F) : Prop :=
  d.core.wordTypes.length = 8 ∧
  ∃ (bsA bsS bsK bsO bsP bsSh : List UInt8)
    (vA vS vK vO vP vSh : SourceValue F)
    (sd cd aVal shVal kVal oVal pVal sVal : SourceValue F)
    (h1 h2 h3 h4 h5 h6 mid : Heap F),
    bsA.length < 2 ^ 32 ∧ bsS.length < 2 ^ 32 ∧ bsK.length < 2 ^ 32 ∧
    bsO.length < 2 ^ 32 ∧ bsP.length < 2 ^ 32 ∧ bsSh.length < 2 ^ 32 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 3, .field 0] h vA h1 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 6, .field 0] h1 vS h2 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 1, .field 0] h2 vK h3 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 2, .field 2] h3 vO h4 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h4 vP h5 ∧
    EvalFn world (qualified AggrStreamABI.readSlot.name) [.field 0, .field 1] h5 vSh h6 ∧
    Heap.Extends h h6 ∧ Heap.Extends h6 mid ∧
    ByteStreamRel h6 bsA vA ∧ ByteStreamRel h6 bsS vS ∧ ByteStreamRel h6 bsK vK ∧
    ByteStreamRel h6 bsO vO ∧ ByteStreamRel h6 bsP vP ∧ ByteStreamRel h6 bsSh vSh ∧
    RecursiveEntry.InputDigest d.core mid allowedDigest sd ∧
    RecursiveEntry.InputDigest d.core mid outClaimDigest cd ∧
    LayoutInputBytes d mid bsA aVal ∧ LayoutInputBytes d mid bsS shVal ∧
    LayoutInputBytes d mid bsK kVal ∧ LayoutInputBytes d mid bsO oVal ∧
    LayoutInputBytes d mid bsP pVal ∧ LayoutInputBytes d mid bsSh sVal ∧
    EvalFn world (qualified (Lower.funName root))
      [sd, cd, aVal, shVal, kVal, oVal, pVal, sVal] mid (.field 1) h'

/-- Backward soundness for the checked unit-returning range-leaf wrapper (`Entry.rangeLeaf`). -/
theorem rangeLeaf_entry_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedRangeLeafIngress program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [allowed, claim] h (.tuple []) h') :
    RangeLeafAcceptedCall s.world d root allowed claim h h' := by
  have all := List.all_eq_true.mp checks.generated
  have containCore (f : Lower.Fn) (member : f ∈
      [ParamsEntry.checkU32Fn, AggrStreamABI.byteConverter d, AggrStreamABI.readSlot,
       AggrStreamABI.bridge .rangeLeaf d root, AggrStreamABI.wrapper .rangeLeaf i]) :
      World.checkFunction s f = true := by
    apply all f
    unfold AggrStreamABI.functions
    exact List.mem_append_right _ member
  have containSpine (ht : d.boxedTail = true) :
      World.checkFunction s (streamToObjSpineFn d.core.bytes) = true := by
    apply all
    simp [AggrStreamABI.functions, ht]
  obtain ⟨bsA, bsS, bsK, bsO, bsP, bsSh, vA, vS, vK, vO, vP, vSh,
      h1, h2, h3, h4, h5, h6, hA32, hS32, hK32, hO32, hP32, hSh32, rA, rS, rK, rO, rP, rSh, extR,
      bA, bS, bK, bO, bP, bSh, call⟩ :=
    read_rangeLeaf_and_assert field io checks.reader (containCore _ (by simp))
      (containCore _ (by simp)) (containCore _ (by simp)) ev
  obtain ⟨sd, cd, aVal, shVal, kVal, oVal, pVal, sVal, mid, extB,
      hsd, hcd, ha, hs, hk, ho, hp, hsh, selected⟩ :=
    rangeLeaf_bridge_sound d root checks.digestName checks.listName field ops io
      (containCore _ (by simp)) containSpine (containCore _ (by simp)) (containCore _ (by simp))
      bA bS bK bO bP bSh call
  exact ⟨AggrStreamABI.layoutFor_eight checks.layout,
    bsA, bsS, bsK, bsO, bsP, bsSh, vA, vS, vK, vO, vP, vSh,
    sd, cd, aVal, shVal, kVal, oVal, pVal, sVal, h1, h2, h3, h4, h5, h6, mid,
    hA32, hS32, hK32, hO32, hP32, hSh32,
    rA, rS, rK, rO, rP, rSh, extR, extB, bA, bS, bK, bO, bP, bSh,
    hsd, hcd, ha, hs, hk, ho, hp, hsh, selected⟩

/-- An accepted call at the public `MultiStark::ix_aggr_range_leaf` alias reaches the
selected verifier on both public digests and all six faithfully converted private streams. -/
theorem rangeLeaf_alias_calls_selected {program : Generic.Program Nat} {s : Generic.Source F}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedRangeLeafIngress program s d root i) (field : FieldCompatible F)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.rangeLeaf.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world Entry.rangeLeaf.publicName [allowed, claim] h (.tuple []) h') :
    RangeLeafAcceptedCall s.world d root allowed claim h h' := by
  rw [← publicName] at ev
  have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped aliasChecked ev
  simp only [pass, Bool.false_eq_true, ite_false, target] at inner
  exact rangeLeaf_entry_calls_selected checks field ops io inner

/-- End-to-end compiled range-leaf entry soundness: composes `rangeLeaf_alias_calls_selected`
with a compiler backward-soundness bridge for `root` and `verifyRangeLeaf_sound` to obtain
the shape-10 hint check and `AggregateSpec.AggregateStepAccepted` from an accepted call at
`MultiStark::ix_aggr_range_leaf`. -/
theorem rangeLeaf_compiled_sound {program : Generic.Program Nat}
    {s : Generic.Source Ix.Cert.MultiStark.Fp}
    {d : AggrStreamABI.Layout} {root : Fir.FunId} {i : Nat}
    (checks : CheckedRangeLeafIngress program s d root i)
    (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    {spec : CompressionIntrinsics.AliasSpec} (wrapped : spec.hasWrapper = true)
    (aliasChecked : CompressionIntrinsics.checkAliasEntry s spec = true)
    (publicName : spec.entry = Entry.rangeLeaf.publicName)
    (target : spec.targetEntry = qualified (Lower.entryName i)) (pass : spec.assertOk = false)
    (hComp : ∀ {a b : Ix.Cert.IxVMBridge.Digest8}
      {bsA bsS bsK bsO bsP bsSh : List UInt8}
      {sd cd aVal shVal kVal oVal pVal sVal : SourceValue Ix.Cert.MultiStark.Fp}
      {mid h' : Heap Ix.Cert.MultiStark.Fp},
      RecursiveEntry.InputDigest d.core mid (IxVM.Refinement.digest8Value a) sd →
      RecursiveEntry.InputDigest d.core mid (IxVM.Refinement.digest8Value b) cd →
      LayoutInputBytes d mid bsA aVal → LayoutInputBytes d mid bsS shVal →
      LayoutInputBytes d mid bsK kVal → LayoutInputBytes d mid bsO oVal →
      LayoutInputBytes d mid bsP pVal → LayoutInputBytes d mid bsSh sVal →
      EvalFn s.world (qualified (Lower.funName root))
        [sd, cd, aVal, shVal, kVal, oVal, pVal, sVal] mid (.field 1) h' →
      verifyRangeLeaf
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b)
        (WireBridge.ofBytes bsA) (WireBridge.ofBytes bsS) (WireBridge.ofBytes bsK)
        (WireBridge.ofBytes bsO) (WireBridge.ofBytes bsP) (WireBridge.ofBytes bsSh) = 1)
    {a b : Ix.Cert.IxVMBridge.Digest8} {h h' : Heap Ix.Cert.MultiStark.Fp}
    (ev : EvalFn s.world Entry.rangeLeaf.publicName
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] h (.tuple []) h') :
    ∃ (bsA bsS bsK bsO bsP bsSh : List UInt8),
      WireBridge.ofBytes bsS = .cons 10 .nil ∧
      VerifierEntries.verifyAggregation
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b)
        (rangeWitness (WireBridge.ofBytes bsA) (WireBridge.ofBytes bsK)
          (WireBridge.ofBytes bsO) (WireBridge.ofBytes bsP) (WireBridge.ofBytes bsSh)) = 1 ∧
      AggregateSpec.AggregateStepAccepted
        (CompiledSourceLink.digest32OfDigest8 a) (CompiledSourceLink.digest32OfDigest8 b)
        (rangeWitness (WireBridge.ofBytes bsA) (WireBridge.ofBytes bsK)
          (WireBridge.ofBytes bsO) (WireBridge.ofBytes bsP) (WireBridge.ofBytes bsSh)) := by
  have hcall := rangeLeaf_alias_calls_selected checks
    TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible ops io
    wrapped aliasChecked publicName target pass ev
  obtain ⟨_, bsA, bsS, bsK, bsO, bsP, bsSh, _, _, _, _, _, _,
      sd, cd, aVal, shVal, kVal, oVal, pVal, sVal, _, _, _, _, _, _, mid,
      _, _, hK32, _, hP32, hSh32,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hsd, hcd, ha, hs, hk, ho, hp, hsh, hroot⟩ := hcall
  have hv := hComp hsd hcd ha hs hk ho hp hsh hroot
  have ⟨hhint, hstep⟩ := verifyRangeLeaf_sound hv
  have mkFit (bs : List UInt8) (h : bs.length < 2 ^ 32) :
      VerifierEntries.streamFits (WireBridge.ofBytes bs) VerifierEntries.streamLimit = true := by
    apply VerifierEntries.streamFits_of_len_lt
    · simp [WireBridge.byteListLen_ofBytes]; omega
    · clear h; induction bs with
      | nil => trivial
      | cons b rest ih => exact ⟨b.toNat_lt, ih⟩
  have hstreams : VerifierEntries.streamsFit (WireBridge.ofBytes bsK) (WireBridge.ofBytes bsP)
      (WireBridge.ofBytes bsSh) = true := by
    simp [VerifierEntries.streamsFit, mkFit bsK hK32, mkFit bsP hP32, mkFit bsSh hSh32]
  exact ⟨bsA, bsS, bsK, bsO, bsP, bsSh, hhint, verifyRangeLeaf_full hv hstreams, hstep⟩

end CompiledIngress

/-- info: 'AggrStreamEntry.verifyRangeLeaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRangeLeaf_sound

/-- info: 'AggrStreamEntry.rangeLeaf_entry_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeLeaf_entry_calls_selected

/-- info: 'AggrStreamEntry.rangeLeaf_alias_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeLeaf_alias_calls_selected

/-- info: 'AggrStreamEntry.rangeLeaf_compiled_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeLeaf_compiled_sound

end AggrStreamEntry
