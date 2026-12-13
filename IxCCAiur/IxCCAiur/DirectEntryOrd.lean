import IxCCAiur.AggrEnvelopeOrd
import IxCCAiur.DirectByteRead

/-! # Soundness of a direct multi-slot entry

A direct entry takes the two public digests, reads each private slot with
`_aggregation_read_slot_bytes` straight into the program's byte list, and asserts that the
bridge accepts. The bridge checks both digests and calls the root with the digests followed
by the slot byte lists.

`directWrapper_sound` and `directBridge_sound` invert both functions for any slot list
whose names are distinct from each other and from the two digest parameters. Every slot
argument of the accepted root call is then the ordered byte list of some bytes, fewer than
`2^32` of them (`SlotBytes`). -/

namespace IxCC.AiurBackend.DirectEntryOrd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName)
open Gadgets (WorldHasFn FieldCompatible)
open HeapOrdered (HeapOrdered)
open DirectByteRead (readBytesFn readBlocksFn readSlotBytes readSlotBytesName)

variable {F : Type} [Field F] [DecidableEq F]

/-! ## Generic entry shape -/

/-- Parameter names of the two public digests. -/
def digestNames : List String := ["allowed_digest", "out_claim_digest"]

/-- The entry: read every slot, then assert that the bridge returns `1`. -/
def directWrapper (bridgeName rejected : String) (slots : List (String × Nat × Nat)) (i : Nat) :
    Lower.Fn :=
  let call := Lower.callE (qualified bridgeName)
    ((digestNames ++ slots.map Prod.fst).map Lower.vE)
  let done := Lower.letE "accepted" call
    (Lower.seqE (.builtin (.assertEq (Lower.assertion rejected)) [Lower.vE "accepted", Lower.litE 1])
      (.tuple []))
  { name := Lower.entryName i
    params := digestNames.map (·, .array .field 8)
    result := .tuple []
    body := slots.foldr (fun (name, ch, key) body =>
      Lower.letE name (Lower.callE (qualified readSlotBytesName) [Lower.litE ch, Lower.litE key])
        body) done }

/-- The bridge: checked digests, then the slot byte lists, passed to the root. -/
def directBridgeBody (d : RecursiveEntry.Layout) (root : Fir.FunId)
    (slots : List (String × Nat × Nat)) : Lower.Expr :=
  Lower.callE (Lower.funName root)
    ([RecursiveEntry.checkedDigest d "allowed_digest", RecursiveEntry.checkedDigest d "out_claim_digest"]
      ++ slots.map (fun s => Lower.vE s.1))

/-- A slot argument: the ordered program byte list of fewer than `2^32` bytes. -/
def SlotBytes (d : DataByteListDesc) (h : Heap F) (bs : List UInt8) (v : SourceValue F) : Prop :=
  DataByteListRel (qualifyName d.enumName) d.nilCtor d.consCtor h bs v ∧
    HeapOrdered h h.length v ∧ bs.length < 2 ^ 32

omit [DecidableEq F] in
theorem SlotBytes.mono {d : DataByteListDesc} {h h' : Heap F} (ext : Heap.Extends h h')
    {bs : List UInt8} {v : SourceValue F} (hv : SlotBytes d h bs v) : SlotBytes d h' bs v :=
  ⟨hv.1.mono ext,
    (HeapOrdered.mono (Heap.Extends.iff_isPrefix.mp ext) _ _ hv.2.1).le _ ext.length_le, hv.2.2⟩

/-! ## Name lookups -/

omit [Field F] [DecidableEq F] in
theorem find_of_nodup {α : Type} :
    ∀ {l : List (String × α)} {p : String × α}, (l.map Prod.fst).Nodup → p ∈ l →
      l.find? (·.1 == p.1) = some p
  | [], _, _, mem => by cases mem
  | q :: t, p, nd, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have ne : q.1 ≠ p.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem mem)
      have hne : (q.1 == p.1) = false := by simpa using ne
      simp only [List.find?_cons, hne]
      exact find_of_nodup nd.2 mem

omit [Field F] [DecidableEq F] in
theorem qualifyName_qualified (n : String) : qualifyName (qualified n) = qualified n := by
  simp [Lower.qualifyName, Lower.qualified, Lower.moduleName, String.toList_append,
    Lower.hasDoubleColon]

/-! ## The slot reads -/

section Reads

variable {world : World F} (field : FieldCompatible F) (io : IxVMIOWorld world)
  {d : DataByteListDesc}
  (hBytes : WorldHasFn world (qualified DirectByteRead.readBytesName)
    ["channel", "idx", "len", "tail"] (qualifyExprF F (DirectByteRead.readBytesBody d)))
  (hBlocks : WorldHasFn world (qualified DirectByteRead.readBlocksName)
    ["channel", "idx", "hi", "lo"] (qualifyExprF F (DirectByteRead.readBlocksBody d)))
  (hSlot : WorldHasFn world (qualified readSlotBytesName) ["channel", "key"]
    (qualifyExprF F DirectByteRead.readSlotBytesBody))

include field io hBytes hBlocks hSlot in
/-- The chain of slot reads binds each slot name to a slot byte list. -/
theorem slotReads_inv (done : Lower.Expr) :
    ∀ (slots : List (String × Nat × Nat)) {D : Nat} {L : Environment F Nat} {h h' : Heap F}
      {r : SourceValue F},
      EvalExprN world D [] L (qualifyExprF F (slots.foldr (fun (name, ch, key) body =>
        Lower.letE name (Lower.callE (qualified readSlotBytesName) [Lower.litE ch, Lower.litE key])
          body) done)) h r h' →
      ∃ (bss : List (List UInt8)) (vs : List (SourceValue F)) (hm : Heap F),
        Heap.Extends h hm ∧ vs.length = slots.length ∧ List.Forall₂ (SlotBytes d hm) bss vs ∧
        EvalExprN world D [] (((slots.map Prod.fst).zip vs).reverse ++ L) (qualifyExprF F done)
          hm r h'
  | [], _, _, h, _, _, ev => ⟨[], [], h, .refl h, rfl, .nil, by simpa using ev⟩
  | (name, ch, key) :: rest, D, L, h, h', r, ev => by
    simp only [List.foldr_cons, Lower.letE, Lower.callE, Lower.litE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map,
      Option.map_some, qualifyName_qualified] at ev
    obtain ⟨v, h1, read, inner⟩ := evalExprN_let_bind_inv ev
    obtain ⟨_, vs, _, _, args, call⟩ := evalExprN_call_inv read
    cases args with | cons a0 t0 =>
    cases t0 with | cons a1 t1 =>
    cases t1
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv a0
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv a1
    obtain ⟨ext, bs, rel, ord, len⟩ :=
      DirectByteRead.readSlotBytes_sound field io hBytes hBlocks hSlot call.toEvalFn
    obtain ⟨bss, vs', hm, ext', hlen, slots', done'⟩ := slotReads_inv done rest
      (by simpa [qualifyExprF, Lower.letE, Lower.callE, Lower.litE] using inner)
    refine ⟨bs :: bss, v :: vs', hm, ext.trans ext', by simp [hlen],
      .cons (SlotBytes.mono ext' ⟨rel, ord, len⟩) slots', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using done'

omit [Field F] [DecidableEq F] in
theorem slotReads_plain (done : Lower.Expr) (slots : List (String × Nat × Nat)) :
    Lower.isPlainExpr (slots.foldr (fun (name, ch, key) body =>
        Lower.letE name (Lower.callE (qualified readSlotBytesName) [Lower.litE ch, Lower.litE key])
          body) done) = Lower.isPlainExpr done := by
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨name, ch, key⟩
    simp [Lower.letE, Lower.callE, Lower.litE, Lower.isPlainExpr, Lower.isPlainList] at ih ⊢
    exact ih

omit [Field F] [DecidableEq F] in
/-- The wrapper's locals after the reads list every name once, so each lookup finds its own
binding. -/
theorem wrapperLocals_find {slots : List (String × Nat × Nat)} {vs : List (SourceValue F)}
    (len : vs.length = slots.length) (nodup : (digestNames ++ slots.map Prod.fst).Nodup)
    (ds dc : SourceValue F) :
    ∀ p ∈ (digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs),
      (((slots.map Prod.fst).zip vs).reverse ++ digestNames.zip [ds, dc]).find? (·.1 == p.1) =
        some p := by
  have zipEq : (digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs) =
      digestNames.zip [ds, dc] ++ (slots.map Prod.fst).zip vs := by
    rw [show ds :: dc :: vs = [ds, dc] ++ vs from rfl, List.zip_append (by rfl)]
  have perm : (((slots.map Prod.fst).zip vs).reverse ++ digestNames.zip [ds, dc]).Perm
      ((digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)) := by
    rw [zipEq]
    exact (List.perm_append_comm).trans (List.Perm.append_left _ (List.reverse_perm _))
  have fsts : ((digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)).map Prod.fst =
      digestNames ++ slots.map Prod.fst :=
    List.map_fst_zip (by simp [digestNames, len])
  intro p mem
  apply find_of_nodup
  · rw [(perm.map Prod.fst).nodup_iff, fsts]
    exact nodup
  · exact perm.mem_iff.mpr mem

include field io hBytes hBlocks hSlot in
/-- **The direct entry.** A successful entry call read every slot into a slot byte list and
the bridge accepted the digests followed by those lists. -/
theorem directWrapper_sound {bridgeName rejected : String} {slots : List (String × Nat × Nat)}
    {i : Nat} (nodup : (digestNames ++ slots.map Prod.fst).Nodup)
    (hWrap : WorldHasFn world (qualified (Lower.entryName i))
      ((directWrapper bridgeName rejected slots i).params.map Prod.fst)
      (qualifyExprF F (directWrapper bridgeName rejected slots i).body))
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bss : List (List UInt8)) (vs : List (SourceValue F)) (hm : Heap F),
      Heap.Extends h hm ∧ vs.length = slots.length ∧ List.Forall₂ (SlotBytes d hm) bss vs ∧
      EvalFn world (qualified bridgeName) (ds :: dc :: vs) hm (.field 1) h' := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (directWrapper bridgeName rejected slots i).body) =
      true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    simp only [directWrapper]
    rw [slotReads_plain]
    simp [Lower.letE, Lower.callE, Lower.seqE, Lower.vE, Lower.litE, Lower.isPlainExpr,
      Lower.isPlainList, Lower.isPlainList_iff]
    rintro x (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> rfl
  obtain ⟨_, body⟩ := evalFnN_plain_inv hWrap plain evN
  have params : (directWrapper bridgeName rejected slots i).params.map Prod.fst = digestNames := by
    simp [directWrapper, digestNames]
  rw [params] at body
  obtain ⟨bss, vs, hm, ext, len, slotRel, done⟩ :=
    slotReads_inv field io hBytes hBlocks hSlot _ slots body
  simp only [Lower.letE, Lower.seqE, Lower.callE, Lower.vE, Lower.litE, qualifyExprF,
    Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map, List.map_map,
    Function.comp_def, List.map, Option.map_some, Nat.cast_one, qualifyName_qualified] at done
  obtain ⟨accepted, finish, run, tail⟩ := evalExprN_let_bind_inv done
  obtain ⟨_, args, mid, _, evArgs, call⟩ := evalExprN_call_inv run
  have hargs := TypedBackward.evalArgsN_map_var (ks := digestNames ++ slots.map Prod.fst)
    (ws := ds :: dc :: vs) (by simp [digestNames, len]) (wrapperLocals_find len nodup ds dc)
    (by simpa using evArgs)
  obtain ⟨rfl, rfl⟩ := hargs
  obtain ⟨_, _, assertion, fin⟩ := evalExprN_let_wildcard_inv tail
  obtain ⟨_, _, _, test, one, equal, _⟩ := evalExprN_assertEq_inv assertion
  obtain ⟨value, rfl⟩ := evalExprN_var_inv test
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv one
  simp at value
  subst value
  subst equal
  cases fin with | tuple empty =>
  cases empty
  exact ⟨bss, vs, _, ext, len, slotRel, call.toEvalFn⟩

end Reads

/-! ## The bridge -/

omit [Field F] [DecidableEq F] in
theorem plainCheckedDigest (d : RecursiveEntry.Layout) (name : String) :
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

/-- **The direct bridge.** An accepted bridge call checked both digests and passed them,
followed by the slot values unchanged, to the root. -/
theorem directBridge_sound {world : World F} (d : RecursiveEntry.Layout) (root : Fir.FunId)
    {bridgeName : String} {slots : List (String × Nat × Nat)}
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (word : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    (nodup : (digestNames ++ slots.map Prod.fst).Nodup)
    (hBridge : WorldHasFn world (qualified bridgeName) (digestNames ++ slots.map Prod.fst)
      (qualifyExprF F (directBridgeBody d root slots)))
    {ds dc r : SourceValue F} {vs : List (SourceValue F)} {h h' : Heap F}
    (len : vs.length = slots.length)
    (ev : EvalFn world (qualified bridgeName) (ds :: dc :: vs) h r h') :
    ∃ sd cd mid, Heap.Extends h mid ∧ RecursiveEntry.InputDigest d mid ds sd ∧
      RecursiveEntry.InputDigest d mid dc cd ∧
      EvalFn world (qualified (Lower.funName root)) (sd :: cd :: vs) mid r h' := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (directBridgeBody d root slots)) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    simp only [directBridgeBody, Lower.callE, Lower.isPlainExpr, Lower.isPlainList_iff,
      List.mem_append, List.mem_cons, List.mem_map]
    rintro x ((rfl | rfl | h) | ⟨s, _, rfl⟩)
    · exact plainCheckedDigest d _
    · exact plainCheckedDigest d _
    · cases h
    · rfl
  obtain ⟨_, run⟩ := evalFnN_plain_inv hBridge plain evN
  have qc : qualifyExprF F (directBridgeBody d root slots) =
      .call (qualified (Lower.funName root)) (some [])
        (qualifyExprF F (RecursiveEntry.checkedDigest d "allowed_digest") ::
          qualifyExprF F (RecursiveEntry.checkedDigest d "out_claim_digest") ::
          (slots.map Prod.fst).map Generic.Expr.var) := by
    simp [directBridgeBody, Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr,
      Generic.Expr.map, Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qc] at run
  obtain ⟨_, args, mid, _, evArgs, call⟩ := evalExprN_call_inv run
  cases evArgs with | cons e0 t0 =>
  cases t0 with | cons e1 rest =>
  have find : ∀ p ∈ (digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs),
      ((digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)).find? (·.1 == p.1) = some p := by
    intro p mem
    apply find_of_nodup _ mem
    rw [List.map_fst_zip (by simp [digestNames, len])]
    exact nodup
  have lookup (n : String) (v : SourceValue F) (mem : (n, v) ∈
      (digestNames ++ slots.map Prod.fst).zip (ds :: dc :: vs)) :=
    find (n, v) mem
  obtain ⟨xs, ext0, eqa, repa⟩ := RecursiveEntry.checkedDigest_sound d digestLocal field ops io
    word (name := "allowed_digest") (pub := ds) (lookup _ _ (by simp [digestNames])) e0
  obtain ⟨ys, ext1, eqc, repc⟩ := RecursiveEntry.checkedDigest_sound d digestLocal field ops io
    word (name := "out_claim_digest") (pub := dc) (lookup _ _ (by simp [digestNames])) e1
  obtain ⟨rfl, rfl⟩ := TypedBackward.evalArgsN_map_var (ks := slots.map Prod.fst) (ws := vs)
    (by simp [len]) (fun p mem => find p (by
      rw [show ds :: dc :: vs = [ds, dc] ++ vs from rfl, List.zip_append (by rfl)]
      exact List.mem_append_right _ mem)) rest
  exact ⟨_, _, _, ext0.trans ext1, (show RecursiveEntry.InputDigest d _ ds _ from ⟨xs, eqa, repa⟩).mono ext1,
    ⟨ys, eqc, repc⟩, call.toEvalFn⟩

/-! ## `ValOk` of the root arguments -/

section RootArgs

open InlineFuseProof (ValOk)
open RootValOk (ordTyOk ordTyOkList ordParamsOk RootArgsOk)
open HeapOrdered (SpineOrd)

omit [DecidableEq F] in
/-- Two checked digests followed by spine-ordered byte lists satisfy `RootArgsOk`. -/
theorem rootArgsOk_of_spec {program : Generic.Program Nat} {root : Fir.FunId} {n : Nat}
    {d : RecursiveEntry.Layout} {head : Lower.Ty}
    (spec : RecursiveEntry.FieldsSpec program root n d head (.ptr (.named d.bytes.enumName [])))
    (hhead : head = .field ∨ head = BigNatLower.limbsTy) {mid : Heap F}
    {ds dc sd cd : SourceValue F} {vs : List (SourceValue F)} (len : vs.length = n)
    (hsd : RecursiveEntry.InputDigest d mid ds sd) (hcd : RecursiveEntry.InputDigest d mid dc cd)
    (ords : ∀ v ∈ vs, SpineOrd mid mid.length v) :
    RootArgsOk program root mid (sd :: cd :: vs) := by
  obtain ⟨f', hf', htys⟩ := spec.target
  intro f hf guard
  rw [hf'] at hf
  cases hf
  rw [htys] at guard ⊢
  unfold ordParamsOk at guard
  simp only [Bool.and_eq_true] at guard
  obtain ⟨hS, hl⟩ := guard
  generalize RootValOk.reachEnums _ _ = S at hS hl
  simp only [RootValOk.ordTyOkList, Bool.and_eq_true] at hl
  obtain ⟨hD, -, hL⟩ := hl
  have hhd : ∀ (h : Heap F) (b : Nat) (v : SourceValue F), ValOk program.enums h b head v := by
    intro h b v
    rcases hhead with rfl | rfl
    · exact (InlineFuseProof.ValOk_field _ _ _ _).mpr trivial
    · exact RootValOk.valOk_named_args _ _ _ _
  subst len
  have bytes : ∀ (ws : List (SourceValue F)), (∀ v ∈ ws, SpineOrd mid mid.length v) →
      ordTyOkList S (List.replicate ws.length (.named d.bytes.enumName [])) = true →
      List.Forall₂ (ValOk program.enums mid mid.length)
        (List.replicate ws.length (.named d.bytes.enumName [])) ws := by
    intro ws
    induction ws with
    | nil => intro _ _; exact .nil
    | cons w ws ih =>
      intro ord ok
      simp only [List.length_cons, List.replicate_succ, RootValOk.ordTyOkList,
        Bool.and_eq_true] at ok ⊢
      exact .cons (RootValOk.valOk_spine ok.1 spec.bytes hhd (ord w (by simp)))
        (ih (fun v m => ord v (by simp [m])) ok.2)
  exact .cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hsd)
    (.cons (RecursiveEntry.valOk_inputDigest hS hD spec.digest hcd) (bytes vs ords hL))

omit [DecidableEq F] in
/-- A slot byte list of an unboxed, non-limb layout is an `InputBytes` with an ordered spine. -/
theorem slotBytes_input {d : RecursiveEntry.Layout} (limbs : d.byteIsLimbs = false)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false) {h : Heap F}
    {bs : List UInt8} {v : SourceValue F} (hv : SlotBytes d.bytes h bs v) :
    RecursiveEntry.InputBytes d h bs v ∧ SpineOrd h h.length v := by
  have name : qualifyName d.bytes.enumName = qualified d.bytes.enumName := by
    simp [Lower.qualifyName, enumLocal]
  obtain ⟨rel, ord, _⟩ := hv
  rw [name] at rel
  refine ⟨?_, DirectByteRead.spineOrd_of_byteListOrd rel ord⟩
  simp only [RecursiveEntry.InputBytes, limbs]
  exact rel

end RootArgs


/-! ## The aggregation instances -/

open AggrStreamABI in
theorem wrapperDirect_eq (entry : Entry) (i : Nat) :
    ∃ rejected, wrapperDirect entry i = directWrapper entry.bridgeName rejected entry.slots i :=
  ⟨_, rfl⟩

open AggrStreamABI in
theorem bridgeDirect_eq (entry : Entry) (d : AggrStreamABI.Layout) (root : Fir.FunId) :
    (bridgeDirect entry d root).body = directBridgeBody d.core root entry.slots ∧
      (bridgeDirect entry d root).params.map Prod.fst = digestNames ++ entry.slots.map Prod.fst ∧
      (bridgeDirect entry d root).name = entry.bridgeName := by
  refine ⟨rfl, ?_, rfl⟩
  simp [bridgeDirect, List.map_append, List.map_map, Function.comp_def]
  rfl

end IxCC.AiurBackend.DirectEntryOrd

/-! ## FIR inputs of `n` byte-list slots -/

namespace IxCC.AiurBackend.DirectFirInput

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigRep BigNatPlan FastRepEnv)
open RecursiveEntry (InputDigest InputBytes)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords digestOk bytesOk encodeDigest
  inputDigest_sound inputBytes_sound)
open StructuredEntry (encodeBytes)
open Fir (Program Val)
open Fir.Shape (ShapeCert ValsOk)
open TypedBackward (dummyEnc)

variable {F : Type} [Field F]

def argShapes (digest : CtorSlot) (bytes : BytesLayout) (n : Nat) : List IxCC.Shape.Shape :=
  .data digest.dataId :: .data digest.dataId :: List.replicate n (.data bytes.list.dataId)

def argReps (digest : CtorSlot) (bytes : BytesLayout) (n : Nat) : List BigRep :=
  .base (.data digest.dataId) :: .base (.data digest.dataId) ::
    List.replicate n (.base (.data bytes.list.dataId))

/-- `RecursiveFirInput.inputsOk` for two digests followed by `n` byte lists. -/
def inputsOk (P : Program) (cert : ShapeCert) (plan : BigNatPlan) (id : Fir.FunId)
    (d : RecursiveEntry.Layout) (digest : CtorSlot) (b : BytesLayout) (n : Nat) : Bool :=
  let fast := BigNatWholeProof.bigFast P cert
  match P.fun? id with
  | none => false
  | some fd =>
    digestOk P cert plan fast d digest && bytesOk P cert plan fast d b &&
    decide (BigNatWholeProof.paramBigReps cert plan fast id fd = argReps digest b n ∧
      (cert.fn id).params = argShapes digest b n)

def encodeArgs (P : Program) (digest : CtorSlot) (b : BytesLayout)
    (sys claim : List Nat) (slots : List (List UInt8)) : List Val :=
  encodeDigest P digest sys :: encodeDigest P digest claim :: slots.map (encodeBytes P b.list)

/-- The reconstructed arguments satisfy the input hypotheses of the BigNat backward theorem. -/
theorem inputs_sound {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {id : Fir.FunId}
    {fd : Fir.Fun} {d : RecursiveEntry.Layout} {digest : CtorSlot} {b : BytesLayout} {n : Nat}
    (selected : P.fun? id = some fd) (checked : inputsOk P cert plan id d digest b n = true)
    {h : Heap F} {ds dc sd cd : SourceValue F} {bss : List (List UInt8)}
    {vs : List (SourceValue F)} (len : vs.length = n)
    (sys : InputDigest d h ds sd) (claim : InputDigest d h dc cd)
    (slots : List.Forall₂ (InputBytes d h) bss vs) :
    ∃ (ns nc : List Nat), PublicWords ds ns ∧ PublicWords dc nc ∧
      BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
        (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) id fd)
        (encodeArgs P digest b ns nc bss) (sd :: cd :: vs) ∧
      ValsOk cert dummyEnc (cert.fn id).params (encodeArgs P digest b ns nc bss) := by
  simp only [inputsOk, selected, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨dcOk, bcOk⟩, hr, hs⟩ := checked
  obtain ⟨ns, ps, d1, s1⟩ := inputDigest_sound dcOk sys
  obtain ⟨nc, pc, d2, s2⟩ := inputDigest_sound dcOk claim
  rw [hr, hs]
  subst len
  have rest : ∀ {bss : List (List UInt8)} {vs : List (SourceValue F)},
      List.Forall₂ (InputBytes d h) bss vs →
      BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
        (List.replicate vs.length (.base (.data b.list.dataId)))
        (bss.map (encodeBytes P b.list)) vs ∧
      ValsOk cert dummyEnc (List.replicate vs.length (.data b.list.dataId))
        (bss.map (encodeBytes P b.list)) := by
    intro bss vs rel
    induction rel with
    | nil => exact ⟨.nil, .nil⟩
    | cons hx _ ih =>
      obtain ⟨bt, vo⟩ := inputBytes_sound bcOk hx
      exact ⟨.cons bt ih.1, .cons vo ih.2⟩
  obtain ⟨bt, vo⟩ := rest slots
  exact ⟨ns, nc, ps, pc, .cons d1 (.cons d2 bt), .cons s1 (.cons s2 vo)⟩

end IxCC.AiurBackend.DirectFirInput

namespace IxCC.AiurBackend.DirectEntryOrd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName)
open Gadgets (WorldHasFn FieldCompatible)
open DirectByteRead (readSlotBytesName)

variable {F : Type} [Field F] [DecidableEq F]

/-! ## The accepted root call -/

section Accepted

omit [Field F] [DecidableEq F] in
theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil, _, mem => by cases mem
  | _, _, .cons hx rest, a, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, hx⟩
    · exact forall₂_left rest a mem

omit [Field F] [DecidableEq F] in
theorem forall₂_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a, R a b
  | _, _, .nil, _, mem => by cases mem
  | _, _, .cons hx rest, b, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, hx⟩
    · exact forall₂_right rest b mem


open BigNatLower (BigNatPlan)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords)
open Fir.Shape (ShapeCert ValsOk)
open RootValOk (RootArgsOk)

/-- **A direct entry call, down to the FIR root.** A successful entry call made a root call
that returned `1`, on the checked digests and one ordered byte list per slot, and those
arguments satisfy the BigNat backward and `RootArgsOk` hypotheses. -/
theorem directEntry_sound {world : World F} (field : FieldCompatible F)
    (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    {d : RecursiveEntry.Layout} {head : Lower.Ty} {program : Generic.Program Nat}
    {root : Fir.FunId} {bridgeName rejected : String} {slots : List (String × Nat × Nat)}
    {i : Nat}
    (limbs : d.byteIsLimbs = false)
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (spec : RecursiveEntry.FieldsSpec program root slots.length d head
      (.ptr (.named d.bytes.enumName [])))
    (hhead : head = .field ∨ head = BigNatLower.limbsTy)
    (nodup : (digestNames ++ slots.map Prod.fst).Nodup)
    (word : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    (hBytes : WorldHasFn world (qualified DirectByteRead.readBytesName)
      ["channel", "idx", "len", "tail"] (qualifyExprF F (DirectByteRead.readBytesBody d.bytes)))
    (hBlocks : WorldHasFn world (qualified DirectByteRead.readBlocksName)
      ["channel", "idx", "hi", "lo"] (qualifyExprF F (DirectByteRead.readBlocksBody d.bytes)))
    (hSlot : WorldHasFn world (qualified readSlotBytesName) ["channel", "key"]
      (qualifyExprF F DirectByteRead.readSlotBytesBody))
    (hBridge : WorldHasFn world (qualified bridgeName) (digestNames ++ slots.map Prod.fst)
      (qualifyExprF F (directBridgeBody d root slots)))
    (hWrap : WorldHasFn world (qualified (Lower.entryName i))
      ((directWrapper bridgeName rejected slots i).params.map Prod.fst)
      (qualifyExprF F (directWrapper bridgeName rejected slots i).body))
    {P : Fir.Program} {cert : ShapeCert} {plan : BigNatPlan} {fd : Fir.Fun} {digest : CtorSlot}
    {b : BytesLayout} (selected : P.fun? root = some fd)
    (inputs : DirectFirInput.inputsOk P cert plan root d digest b slots.length = true)
    {ds dc : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (bss : List (List UInt8)) (args : List (SourceValue F)) (ns nc : List Nat) (mid : Heap F),
      Heap.Extends h mid ∧ bss.length = slots.length ∧ (∀ bs ∈ bss, bs.length < 2 ^ 32) ∧
      PublicWords ds ns ∧ PublicWords dc nc ∧
      BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) mid
        (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) root fd)
        (DirectFirInput.encodeArgs P digest b ns nc bss) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (DirectFirInput.encodeArgs P digest b ns nc bss) ∧
      EvalFn world (qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args := by
  obtain ⟨bss, vs, hm, ext, len, rel, accepted⟩ :=
    directWrapper_sound field io hBytes hBlocks hSlot nodup hWrap ev
  obtain ⟨sd, cd, mid, ext', hsd, hcd, call⟩ :=
    directBridge_sound d root digestLocal field ops io word nodup hBridge len accepted
  have rel' := rel.imp (fun _ _ hv => slotBytes_input limbs enumLocal (hv.mono ext'))
  have lens : bss.length = slots.length := rel.length_eq.trans len
  have bounds : ∀ bs ∈ bss, bs.length < 2 ^ 32 := by
    intro bs mem
    obtain ⟨v, hv⟩ := forall₂_left rel bs mem
    exact hv.2.2
  have ords : ∀ v ∈ vs, HeapOrdered.SpineOrd mid mid.length v := by
    intro v mem
    obtain ⟨bs, hv⟩ := forall₂_right rel' v mem
    exact hv.2
  obtain ⟨ns, nc, ps, pc, reps, vals⟩ := DirectFirInput.inputs_sound selected inputs len hsd hcd
    (rel'.imp fun _ _ hv => hv.1)
  exact ⟨bss, sd :: cd :: vs, ns, nc, mid, ext.trans ext', lens, bounds, ps, pc, reps, vals, call,
    rootArgsOk_of_spec spec hhead len hsd hcd ords⟩

end Accepted


/-- info: 'IxCC.AiurBackend.DirectEntryOrd.directEntry_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directEntry_sound


/-! ## The checked public entry -/

section Checked

open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVRs bigFast paramBigReps retBigRep)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords resolveLayouts)
open Fir.Shape (ShapeCert ValsOk)
open RootValOk (RootArgsOk)

/-- A direct entry: the bridge's name, the rejection message, and the slots read in order
(name, channel, key). -/
structure DirectEntry where
  bridgeName : String
  rejected : String
  slots : List (String × Nat × Nat)

/-- The bridge function of a direct entry. -/
def directBridge (e : DirectEntry) (d : RecursiveEntry.Layout) (root : Fir.FunId) : Lower.Fn :=
  { name := e.bridgeName
    params := digestNames.map (·, .array .field 8) ++
      e.slots.map (fun s => (s.1, .named d.bytes.enumName []))
    result := .field
    body := directBridgeBody d root e.slots }

omit [Field F] [DecidableEq F] in
theorem layoutFor_spec {program : Generic.Program Nat} {id : Fir.FunId} {n : Nat}
    {d : RecursiveEntry.Layout} (ok : RecursiveEntry.layoutFor program id n = .ok d) :
    ∃ head, RecursiveEntry.FieldsSpec program id n d head (.ptr (.named d.bytes.enumName [])) ∧
      (head = .field ∨ head = BigNatLower.limbsTy) := by
  unfold RecursiveEntry.layoutFor RecursiveEntry.inspectLayout at ok
  cases hf : RecursiveEntry.inspectFields program id n with
  | error e => simp [hf, bind, Except.bind] at ok
  | ok triple =>
    rcases triple with ⟨d', head, tail⟩
    have spec := RecursiveEntry.inspectFields_spec hf
    simp only [hf, bind, Except.bind] at ok
    by_cases htail : tail = .ptr (.named d'.bytes.enumName [])
    · subst htail
      by_cases hhead : head = .field ∨ head = BigNatLower.limbsTy
      · simp [hhead, pure, Except.pure] at ok
        subst ok
        exact ⟨head, spec, hhead⟩
      · simp [hhead, pure, Except.pure] at ok
    · simp [htail] at ok

/-- All checks of a direct entry `e` exported as the public alias `entry`. -/
def directEntryOk (P : Fir.Program) (cert : ShapeCert) (plan : BigNatPlan) (i : Nat)
    (program : Generic.Program Nat) (s : Generic.Source F) (spec : CompressionIntrinsics.AliasSpec)
    (e : DirectEntry) (entry : String) : Bool :=
  let internal := StructuredEntry.functionsOnly P
  match P.exports[i]? with
  | none => false
  | some root =>
    match RecursiveEntry.layoutFor program root e.slots.length with
    | .error _ => false
    | .ok d =>
      match resolveLayouts internal cert root d with
      | none => false
      | some (slot, b) => DirectFirInput.inputsOk internal cert plan root d slot b e.slots.length &&
        decide (root < internal.size ∧
          (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
          d.byteIsLimbs = false ∧
          Lower.hasDoubleColon d.digest.enumName.toList = false ∧
          Lower.hasDoubleColon d.bytes.enumName.toList = false ∧
          (digestNames ++ e.slots.map Prod.fst).Nodup ∧
          spec.hasWrapper = true ∧ spec.entry = entry ∧
          spec.targetEntry = qualified (Lower.entryName i) ∧ spec.assertOk = false) &&
        World.checkFunction s ParamsEntry.checkU32Fn &&
        World.checkFunction s (DirectByteRead.readBytesFn d.bytes) &&
        World.checkFunction s (DirectByteRead.readBlocksFn d.bytes) &&
        World.checkFunction s (DirectByteRead.readSlotBytes d.bytes) &&
        World.checkFunction s (directBridge e d root) &&
        World.checkFunction s (directWrapper e.bridgeName e.rejected e.slots i) &&
        CompressionIntrinsics.checkAliasEntry s spec

private theorem hasFn {s : Generic.Source F} (f : Lower.Fn) (ok : World.checkFunction s f = true) :
    WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) :=
  World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok

/-- **Soundness of a checked direct entry.** An accepted call of the public alias made an
accepting root call on the checked digests and one ordered byte list per slot, with every
hypothesis of the BigNat backward theorem and `RootArgsOk`. -/
theorem directEntryOk_sound {P : Fir.Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    {e : DirectEntry} {entry : String}
    (field : FieldCompatible F) (kernel : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (checked : directEntryOk P cert plan i program s spec e entry = true)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world entry [allowed, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (d : RecursiveEntry.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (bss : List (List UInt8))
      (args : List (SourceValue F)) (mid : Heap F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      RecursiveEntry.layoutFor program root e.slots.length = .ok d ∧
      resolveLayouts internal cert root d = some (slot, b) ∧
      Heap.Extends h mid ∧ bss.length = e.slots.length ∧ (∀ bs ∈ bss, bs.length < 2 ^ 32) ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (DirectFirInput.encodeArgs internal slot b ns nc bss) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (DirectFirInput.encodeArgs internal slot b ns nc bss) ∧
      EvalFn s.world (qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [directEntryOk, ex] at checked
  | some root =>
    cases lay : RecursiveEntry.layoutFor program root e.slots.length with
    | error err => simp [directEntryOk, ex, lay] at checked
    | ok d =>
      cases desc : resolveLayouts I cert root d with
      | none =>
        simp [directEntryOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc]
          at checked
      | some sb =>
        rcases sb with ⟨slot, b⟩
        unfold directEntryOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc,
          Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨inputs, flags⟩, word⟩, rb⟩, rk⟩, rs⟩, br⟩, wr⟩, ac⟩ := checked
        obtain ⟨size, ret, limbs, dn, bn, nodup, wrapped, an, target, pass⟩ := flags
        rw [← an] at ev
        have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped ac ev
        simp only [pass, Bool.false_eq_true, ite_false, target] at inner
        obtain ⟨head, spec', hhead⟩ := layoutFor_spec lay
        have hBridge := hasFn _ br
        have bridgeParams : (directBridge e d root).params.map Prod.fst =
            digestNames ++ e.slots.map Prod.fst := by
          simp [directBridge, List.map_map, Function.comp_def]
        rw [bridgeParams] at hBridge
        have hWrap := hasFn _ wr
        rw [show (directWrapper e.bridgeName e.rejected e.slots i).name = Lower.entryName i
          from rfl] at hWrap
        have hRb : WorldHasFn s.world (qualified DirectByteRead.readBytesName)
            ["channel", "idx", "len", "tail"] (qualifyExprF F (DirectByteRead.readBytesBody d.bytes)) :=
          hasFn _ rb
        have hRk : WorldHasFn s.world (qualified DirectByteRead.readBlocksName)
            ["channel", "idx", "hi", "lo"] (qualifyExprF F (DirectByteRead.readBlocksBody d.bytes)) :=
          hasFn _ rk
        have hRs : WorldHasFn s.world (qualified readSlotBytesName) ["channel", "key"]
            (qualifyExprF F DirectByteRead.readSlotBytesBody) :=
          hasFn _ rs
        cases selected : I.fun? root with
        | none => simp [DirectFirInput.inputsOk, selected] at inputs
        | some fd =>
          obtain ⟨bss, args, ns, nc, mid, ext, lens, bounds, ps, pc, reps, vals, call, rootOk⟩ :=
            directEntry_sound field kernel io limbs dn bn spec' hhead nodup (hasFn _ word)
              hRb hRk hRs hBridge hWrap selected inputs inner
          exact ⟨root, fd, d, slot, b, ns, nc, bss, args, mid, rfl, selected, size, ret, lay, desc,
            ext, lens, bounds, ps, pc, reps, vals, call, rootOk⟩

/-- For Goldilocks all remaining library premises are checks on the same prepared source. -/
theorem directEntryOk_goldilocks {P : Fir.Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    {spec : CompressionIntrinsics.AliasSpec} {e : DirectEntry} {entry : String}
    (checked : directEntryOk P cert plan i program s spec e entry = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true) (io : WitnessIO.checkIxvmIOFunctions s = true)
    {allowed claim : SourceValue Aiur.Library.U32.Goldilocks.F}
    {h h' : Heap Aiur.Library.U32.Goldilocks.F}
    (ev : EvalFn s.world entry [allowed, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (d : RecursiveEntry.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (bss : List (List UInt8))
      (args : List (SourceValue Aiur.Library.U32.Goldilocks.F))
      (mid : Heap Aiur.Library.U32.Goldilocks.F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      RecursiveEntry.layoutFor program root e.slots.length = .ok d ∧
      resolveLayouts internal cert root d = some (slot, b) ∧
      Heap.Extends h mid ∧ bss.length = e.slots.length ∧ (∀ bs ∈ bss, bs.length < 2 ^ 32) ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (DirectFirInput.encodeArgs internal slot b ns nc bss) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (DirectFirInput.encodeArgs internal slot b ns nc bss) ∧
      EvalFn s.world (qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args :=
  directEntryOk_sound TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io) checked ev

end Checked


/-! ## Installing a direct entry -/

/-- The functions a direct entry installs; `directEntryOk` checks each of them. -/
def directFunctions (e : DirectEntry) (d : RecursiveEntry.Layout) (root : Fir.FunId) (i : Nat) :
    List Lower.Fn :=
  [ParamsEntry.checkU32Fn, DirectByteRead.readBytesFn d.bytes, DirectByteRead.readBlocksFn d.bytes,
    DirectByteRead.readSlotBytes d.bytes, directBridge e d root,
    directWrapper e.bridgeName e.rejected e.slots i]

/-- Install the direct entry `e` for export `i`. The root must take two digests followed by one
unboxed, non-limb byte list per slot. -/
def attachDirect (e : DirectEntry) (p : Generic.Program Nat) (source : Fir.Program) (i : Nat) :
    Except String (Generic.Program Nat) := do
  let some root := source.exports[i]? | throw "direct entry export missing"
  let d ← RecursiveEntry.layoutFor p root e.slots.length
  if d.byteIsLimbs then throw "direct entry requires a byte list with a field head"
  unless (digestNames ++ e.slots.map Prod.fst).Nodup do
    throw "direct entry slot names must be distinct from each other and from the digests"
  (directFunctions e d root i).foldlM RecursiveEntry.install p

/-- info: 'IxCC.AiurBackend.DirectEntryOrd.directEntryOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms directEntryOk_goldilocks

end IxCC.AiurBackend.DirectEntryOrd
