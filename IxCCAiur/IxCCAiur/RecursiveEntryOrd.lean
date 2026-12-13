import IxCCAiur.RecursiveFirPublic
import IxCCAiur.RootValOk

/-! # Address ordering of the recursive entry's root arguments

`InlineFuse` needs the root arguments to satisfy `InlineFuseProof.ValOk`, which follows each
pointer only to a strictly lower address. The checked recursive entry builds its byte lists by
storing each tail before the cell that points to it, so every byte list it passes to the root
has an address-ordered spine (`byteConverter_ord`). Together with the layout checks this gives
`RootValOk.RootArgsOk` for every accepted call (`publicEntryOk_goldilocks_ord`). -/

namespace IxCC.AiurBackend.RecursiveEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF qualifyName isPlainExpr)
open Gadgets (WorldHasFn FieldCompatible)
open HeapOrdered (HeapOrdered SpineOrd)
open InlineFuseProof (ValOk findCtorFields)
open RootValOk (ordTyOk ordTyOkList checkOrdEnums ordParamsOk RootArgsOk)

variable {F : Type} [Field F] [DecidableEq F]

/-! ## Layout facts -/

/-- What a successful `inspectFields` fixes about the lowered program: the root signature,
the digest record constructor, and the two constructor shapes of the byte list. -/
structure FieldsSpec (program : Generic.Program Nat) (id : Fir.FunId) (n : Nat) (d : Layout)
    (head tail : Lower.Ty) : Prop where
  target : ∃ f, program.functions.find? (·.name == Lower.funName id) = some f ∧
    f.params.map Prod.snd = .named d.digest.enumName [] :: .named d.digest.enumName [] ::
      List.replicate n (.named d.bytes.enumName [])
  digest : findCtorFields program.enums d.digest.enumName d.digest.mkCtor = some d.wordTypes
  bytes : ∀ c fts, findCtorFields program.enums d.bytes.enumName c = some fts →
    fts = [] ∨ fts = [head, tail]

private theorem mem_pair_of_find {α : Type} {l : List α} {a b : α} (hl : l.length = 2)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : ∀ c ∈ l, c = a ∨ c = b := by
  match l, hl with
  | [x, y], _ =>
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact .inl rfl | exact .inr rfl | exact absurd rfl hab

private theorem replicate_of_all {l : List (String × Lower.Ty)} {t : Lower.Ty}
    (h : l.all (fun p => p.2 == t) = true) : l.map Prod.snd = List.replicate l.length t := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2, List.replicate_succ]

theorem inspectFields_spec {program : Generic.Program Nat} {id : Fir.FunId} {n : Nat}
    {d : Layout} {head tail : Lower.Ty}
    (ok : inspectFields program id n = .ok (d, head, tail)) :
    FieldsSpec program id n d head tail := by
  unfold inspectFields at ok
  cases ht : program.functions.find? (·.name == Lower.funName id) with
  | none => simp [ht] at ok
  | some target =>
  simp only [ht] at ok
  rcases hp : target.params with _ | ⟨⟨_, sys⟩, _ | ⟨⟨_, claims⟩, _ | ⟨⟨_, kb⟩, rest⟩⟩⟩ <;>
    simp only [hp] at ok <;> try (simp at ok; done)
  split at ok
  case isFalse => simp [bind, Except.bind] at ok
  rename_i hc1
  rcases sys with _ | _ | _ | _ | _ | ⟨digestName, _ | ⟨_, _⟩⟩ <;> try (simp at ok; done)
  cases hed : program.enums.find? (·.name == digestName) with
  | none => simp [hed] at ok
  | some ed =>
  simp only [hed] at ok
  rcases hctors : ed.constructors with _ | ⟨ctor, _ | ⟨_, _⟩⟩ <;>
    simp only [hctors] at ok <;> try (simp at ok; done)
  split at ok
  case isFalse => simp [bind, Except.bind] at ok
  rcases kb with _ | _ | _ | _ | _ | ⟨listName, _ | ⟨_, _⟩⟩ <;> try (simp at ok; done)
  cases hld : program.enums.find? (·.name == listName) with
  | none => simp [hld] at ok
  | some listDecl =>
  simp only [hld] at ok
  cases hnil : listDecl.constructors.find? (·.fields.isEmpty) with
  | none => simp [hnil] at ok
  | some nil =>
  simp only [hnil] at ok
  cases hcons : listDecl.constructors.find? (!·.fields.isEmpty) with
  | none => simp [hcons] at ok
  | some cons =>
  simp only [hcons] at ok
  rcases hcf : cons.fields with _ | ⟨head', _ | ⟨tail', _ | ⟨_, _⟩⟩⟩ <;>
    simp only [hcf] at ok <;> try (simp at ok; done)
  split at ok
  case isFalse => simp [bind, Except.bind] at ok
  rename_i hc3
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hc1 hc3
  obtain ⟨⟨⟨⟨hlen, hsc⟩, hall⟩, _⟩, _⟩ := hc1
  subst hsc
  refine ⟨⟨target, ht, ?_⟩, ?_, ?_⟩
  · rw [hp]
    have hr := replicate_of_all hall
    simp only [List.map_cons, hr, ← hlen, List.replicate_succ]
  · unfold findCtorFields
    rw [hed]
    simp [hctors]
  · intro c fts hf
    unfold findCtorFields at hf
    rw [hld] at hf
    simp only at hf
    cases hc' : listDecl.constructors.find? (·.name == c) with
    | none => rw [hc'] at hf; cases hf
    | some c' =>
      rw [hc'] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      have hmem := List.mem_of_find?_eq_some hc'
      have hnm := List.mem_of_find?_eq_some hnil
      have hcm := List.mem_of_find?_eq_some hcons
      have hnE := List.find?_some hnil
      have hcE := List.find?_some hcons
      have hne : nil ≠ cons := by
        intro heq
        rw [heq] at hnE
        rw [hnE] at hcE
        simp at hcE
      rcases mem_pair_of_find hc3.2 hnm hcm hne c' hmem with rfl | rfl
      · exact .inl (List.isEmpty_iff.mp hnE)
      · exact .inr hcf

/-! ## Spine ordering of converted byte lists -/

omit [Field F] [DecidableEq F] in
theorem spineOrd_extend {h h' : Heap F} {v : SourceValue F} (ext : Heap.Extends h h')
    (hv : SpineOrd h h.length v) : SpineOrd h' h'.length v :=
  (hv.mono (Heap.Extends.iff_isPrefix.mp ext)).le ext.length_le

private theorem mkNil_ord {world : World F} {depth : Nat} {locals : Environment F Nat}
    {en c : String} {r : SourceValue F} {h h' : Heap F} (b : Nat)
    (ev : EvalExprN world depth [] locals (.construct en (some []) c []) h r h') :
    SpineOrd h' b r := by
  obtain ⟨vs, args, rfl⟩ := evalExprN_construct_inv ev
  cases args
  exact .nil

/-- A cons cell whose tail is stored after the tail is built points below itself. -/
private theorem mkCons_ord {world : World F} {depth : Nat} {locals : Environment F Nat}
    {en c : String} {eb etail : Aiur.Generic.Expr F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExprN world depth [] locals (.construct en (some []) c [eb, .store etail]) h r h')
    (tailOk : ∀ h1 vT hT, Heap.Extends h h1 →
      EvalExprN world depth [] locals etail h1 vT hT → SpineOrd hT hT.length vT) :
    SpineOrd h' h'.length r := by
  obtain ⟨vs, args, rfl⟩ := evalExprN_construct_inv ev
  cases args with | cons evB t1 =>
  cases t1 with | cons evSt t2 =>
  cases t2
  obtain ⟨vT, hT, evT, rfl, rfl⟩ := evalExprN_store_inv evSt
  have tail := tailOk _ vT hT evB.heap_extends evT
  exact .cons (by simp) (by simp) (tail.mono (List.prefix_append _ _))

private theorem dataByteList_ord_N {world : World F} (io : IxVMIOWorld world)
    (d : DataByteListDesc)
    (enumLocal : Lower.hasDoubleColon d.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (streamToDataByteListName d).toList = false)
    (hfn : WorldHasFn world (qualified (streamToDataByteListName d)) ["s"]
      (qualifyExprF F (streamToDataByteListBody d))) :
    ∀ (depth : Nat) (bs : List UInt8) (v r : SourceValue F) (h h' : Heap F),
      ByteStreamRel h bs v →
      EvalFnN world depth (qualified (streamToDataByteListName d)) [v] h r h' →
      SpineOrd h' h'.length r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
    intro bs v r h h' source ev
    have plain : isPlainExpr (qualifyExprF F (streamToDataByteListBody d)) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact isPlainExpr_streamToDataByteListBody d
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn plain ev
    have eqName : qualifyName d.enumName = qualified d.enumName := by
      simp [qualifyName, enumLocal]
    have eqRec : qualifyName (streamToDataByteListName d) =
        qualified (streamToDataByteListName d) := by simp [qualifyName, helperLocal]
    have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
    simp only [streamToDataByteListBody, Lower.matchE, Lower.callE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, eqName, eqRec, hqStep] at body
    have h0 := evalExprN_step_branch_inv io rfl source body
    cases bs with
    | nil => exact mkNil_ord _ h0
    | cons b0 rest1 =>
      obtain ⟨r1, rel1, ev1⟩ := h0
      have h1 := evalExprN_step_branch_inv io rfl rel1 ev1
      cases rest1 with
      | nil => exact mkCons_ord h1 fun _ _ _ _ e => mkNil_ord _ e
      | cons b1 rest2 =>
        obtain ⟨r2, rel2, ev2⟩ := h1
        have h2 := evalExprN_step_branch_inv io rfl rel2 ev2
        cases rest2 with
        | nil =>
          exact mkCons_ord h2 fun _ _ _ _ e1 => mkCons_ord e1 fun _ _ _ _ e0 => mkNil_ord _ e0
        | cons b2 rest3 =>
          obtain ⟨r3, rel3, ev3⟩ := h2
          have h3 := evalExprN_step_branch_inv io rfl rel3 ev3
          cases rest3 with
          | nil =>
            exact mkCons_ord h3 fun _ _ _ _ e2 => mkCons_ord e2 fun _ _ _ _ e1 =>
              mkCons_ord e1 fun _ _ _ _ e0 => mkNil_ord _ e0
          | cons b3 rest4 =>
            obtain ⟨r4, rel4, ev4⟩ := h3
            exact mkCons_ord ev4 fun _ _ _ x3 e3 => mkCons_ord e3 fun _ _ _ x2 e2 =>
              mkCons_ord e2 fun _ _ _ x1 e1 => mkCons_ord e1 fun _ vT hT x0 recCall => by
                obtain ⟨d', _, _, hlt, evVar, evRec⟩ := KernelPrimSpec.evalExprN_call1_inv recCall
                obtain ⟨found, rfl⟩ := evalExprN_var_inv evVar
                simp at found
                subst found
                exact ih d' hlt rest4 _ vT _ hT (rel4.mono (x3.trans (x2.trans (x1.trans x0))))
                  evRec

private theorem byteConverter_limbs_ord {world : World F} (d : Layout)
    (wide : d.byteIsLimbs = true)
    (enumName : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helper : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (io : IxVMIOWorld world)
    (hfn : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToDataByteListName d.bytes)) [v] h r h') :
    SpineOrd h' h'.length r := by
  induction bs generalizing h h' v r with
  | nil | cons b bs ih =>
    obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    have plain : isPlainExpr (qualifyExprF F (byteConverter d).body) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      simp only [byteConverter, wide]
      rfl
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn plain evN
    have eqName : qualifyName d.bytes.enumName = qualified d.bytes.enumName := by
      simp [qualifyName, enumName]
    have eqRec : qualifyName (streamToDataByteListName d.bytes) =
        qualified (streamToDataByteListName d.bytes) := by simp [qualifyName, helper]
    simp only [byteConverter, wide, Bool.not_true, Bool.false_eq_true, ite_false,
      streamToDataByteListFn, Lower.matchE, Lower.callE, Lower.vE, qualifyExprF,
      Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map,
      List.map, Option.map_some, Nat.cast_zero, eqName, eqRec] at body
    have br := WitnessIO.evalExprN_step_branch_inv io rfl source body
    first
    | exact mkNil_ord _ br
    | obtain ⟨p, tailRep, runCons⟩ := br
      exact mkCons_ord runCons fun _ _ _ x runTail => by
        obtain ⟨_, _, _, _, varRest, recur⟩ := KernelPrimSpec.evalExprN_call1_inv runTail
        obtain ⟨foundRest, rfl⟩ := evalExprN_var_inv varRest
        simp at foundRest
        subst foundRest
        exact ih (tailRep.mono x) recur.toEvalFn

/-- **The checked byte converter returns an address-ordered list spine.** -/
theorem byteConverter_ord {world : World F} (d : Layout)
    (enumName : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helper : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (io : IxVMIOWorld world)
    (hfn : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalFn world (qualified (streamToDataByteListName d.bytes)) [v] h r h') :
    SpineOrd h' h'.length r := by
  cases hv : d.byteIsLimbs with
  | false =>
    have hf : (byteConverter d).body = streamToDataByteListBody d.bytes := by
      simp [byteConverter, hv, streamToDataByteListFn]
    rw [hf] at hfn
    obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
    exact dataByteList_ord_N io d.bytes enumName helper hfn depth bs v r h h' source evN
  | true => exact byteConverter_limbs_ord d hv enumName helper io hfn source ev

/-! ## The bridge and the wrapper, with ordering -/

private theorem byteVar_ord {world : World F} (d : Layout)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checked : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    {depth : Nat} {name : String} {env : Environment F Nat} {v result : SourceValue F}
    (lookup : env.find? (·.1 == name) = some (name, v))
    {bs : List UInt8} {h h' : Heap F} (source : ByteStreamRel h bs v)
    (ev : EvalExprN world depth [] env (qualifyExprF F (Lower.callE
      (streamToDataByteListName d.bytes) [Lower.vE name])) h result h') :
    Heap.Extends h h' ∧ InputBytes d h' bs result ∧ SpineOrd h' h'.length result := by
  have nameEq : Lower.qualifyName (streamToDataByteListName d.bytes) =
      qualified (streamToDataByteListName d.bytes) := by simp [Lower.qualifyName, helperLocal]
  simp only [Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
    List.map, nameEq] at ev
  obtain ⟨_, _, _, _, evar, call⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨found, rfl⟩ := evalExprN_var_inv evar
  rw [lookup] at found
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
  subst found
  obtain ⟨ext, rep⟩ :=
    byteConverter_sound d enumLocal helperLocal field ops io checked source call.toEvalFn
  exact ⟨ext, rep, byteConverter_ord d enumLocal helperLocal io checked source call.toEvalFn⟩

private theorem plainDigestOrd (d : Layout) (name : String) :
    Lower.isPlainExpr (checkedDigest d name) = true := by
  unfold checkedDigest
  rw [List.mapIdx_eq_zipIdx_map]
  change Lower.isPlainList _ = true
  generalize d.wordTypes.zipIdx = fields
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rcases field with ⟨ty, n⟩
    simp only [List.map_cons, Lower.isPlainList, ih, Bool.and_true]
    unfold recordWord checkedWord
    by_cases box : (ty == Lower.objTy) = true <;>
      by_cases limb : (ty == BigNatLower.limbsTy) = true <;> simp [box, limb] <;> rfl

/-- `bridge_sound`, with the three converted byte lists address-ordered at the call. -/
theorem bridge_ord {world : World F} (d : Layout) (id : Fir.FunId)
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checkedWordFn : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    (checkedByteFn : WorldHasFn world (qualified (streamToDataByteListName d.bytes)) ["s"]
      (qualifyExprF F (byteConverter d).body))
    (checkedBridge : WorldHasFn world (qualified "_recursive_inputs")
      ["system_digest", "claims_digest", "key", "claims", "proof"] (qualifyExprF F (bridge d id).body))
    {k c p : List UInt8} {h h' : Heap F} {ds dc vk vc vp r : SourceValue F}
    (hkey : ByteStreamRel h k vk) (hclaims : ByteStreamRel h c vc) (hproof : ByteStreamRel h p vp)
    (ev : EvalFn world (qualified "_recursive_inputs") [ds, dc, vk, vc, vp] h r h') :
    ∃ sd cd key claims proof mid, Heap.Extends h mid ∧ InputDigest d mid ds sd ∧
      InputDigest d mid dc cd ∧ InputBytes d mid k key ∧ InputBytes d mid c claims ∧
      InputBytes d mid p proof ∧ SpineOrd mid mid.length key ∧
      SpineOrd mid mid.length claims ∧ SpineOrd mid mid.length proof ∧
      EvalFn world (qualified (Lower.funName id)) [sd, cd, key, claims, proof] mid r h' := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (bridge d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    simp [bridge, Lower.callE, Lower.isPlainExpr, Lower.isPlainList, Lower.vE, plainDigestOrd]
  obtain ⟨_, run⟩ := evalFnN_plain_inv checkedBridge plain evN
  change EvalExprN _ _ _ _ (qualifyExprF F (Lower.callE (Lower.funName id)
      [checkedDigest d "system_digest", checkedDigest d "claims_digest",
       Lower.callE (streamToDataByteListName d.bytes) [Lower.vE "key"],
       Lower.callE (streamToDataByteListName d.bytes) [Lower.vE "claims"],
       Lower.callE (streamToDataByteListName d.bytes) [Lower.vE "proof"]])) h r h' at run
  have qualifyCall (args : List Lower.Expr) :
      qualifyExprF F (Lower.callE (Lower.funName id) args) =
        .call (qualified (Lower.funName id)) (some []) (args.map (qualifyExprF F)) := by
    simp [Lower.callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
      Lower.qualifyName_funName, List.map_map, Function.comp_def]
  rw [qualifyCall] at run
  simp only [List.map_cons, List.map_nil] at run
  obtain ⟨_, _, _, _, args, call⟩ := evalExprN_call_inv run
  cases args with | cons e1 rest =>
  cases rest with | cons e2 rest =>
  cases rest with | cons e3 rest =>
  cases rest with | cons e4 rest =>
  cases rest with | cons e5 rest =>
  cases rest
  let locals := ["system_digest", "claims_digest", "key", "claims", "proof"].zip [ds, dc, vk, vc, vp]
  have x1 := checkedDigest_sound d digestLocal field ops io checkedWordFn
    (name := "system_digest") (pub := ds) (by rfl) e1
  have x2 := checkedDigest_sound d digestLocal field ops io checkedWordFn
    (name := "claims_digest") (pub := dc) (by rfl) e2
  obtain ⟨xs, ext1, eq1, rep1⟩ := x1
  obtain ⟨ys, ext2, eq2, rep2⟩ := x2
  obtain ⟨ext3, key, okey⟩ := byteVar_ord d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "key") (v := vk) (by rfl) (hkey.mono (ext1.trans ext2)) e3
  obtain ⟨ext4, claim, oclaim⟩ := byteVar_ord d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "claims") (v := vc) (by rfl)
    (hclaims.mono ((ext1.trans ext2).trans ext3)) e4
  obtain ⟨ext5, proof, oproof⟩ := byteVar_ord d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "proof") (v := vp) (by rfl)
    (hproof.mono (((ext1.trans ext2).trans ext3).trans ext4)) e5
  have ed1 : InputDigest d _ ds _ := ⟨xs, eq1, rep1⟩
  have ed2 : InputDigest d _ dc _ := ⟨ys, eq2, rep2⟩
  exact ⟨_, _, _, _, _, _, (((ext1.trans ext2).trans ext3).trans ext4).trans ext5,
    ed1.mono (((ext2.trans ext3).trans ext4).trans ext5), ed2.mono ((ext3.trans ext4).trans ext5),
    key.mono (ext4.trans ext5), claim.mono ext5, proof,
    spineOrd_extend (ext4.trans ext5) okey, spineOrd_extend ext5 oclaim, oproof, call.toEvalFn⟩

/-- `entry_calls_selected`, with the three converted byte lists address-ordered at the call. -/
theorem entry_calls_selected_ord {s : Generic.Source F} {i : Nat} (d : Layout) (id : Fir.FunId)
    (digestLocal : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (enumLocal : Lower.hasDoubleColon d.bytes.enumName.toList = false)
    (helperLocal : Lower.hasDoubleColon (streamToDataByteListName d.bytes).toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts s.world) (io : IxVMIOWorld s.world)
    (stark : checkStarkIOFunctions s = true)
    (checkedWordFn : World.checkFunction s ParamsEntry.checkU32Fn = true)
    (checkedByteFn : World.checkFunction s (byteConverter d) = true)
    (checkedBridge : World.checkFunction s (bridge d id) = true)
    (checkedEntry : World.checkFunction s (wrapper i) = true)
    (ds dc : SourceValue F) {h h' : Heap F}
    (ev : EvalFn s.world (qualified (Lower.entryName i)) [ds, dc] h (.tuple []) h') :
    ∃ (k c p : List UInt8) (sd cd key claims proof : SourceValue F) (mid : Heap F),
      k.length < 2 ^ 32 ∧ c.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      Heap.Extends h mid ∧ InputDigest d mid ds sd ∧ InputDigest d mid dc cd ∧
      InputBytes d mid k key ∧ InputBytes d mid c claims ∧ InputBytes d mid p proof ∧
      SpineOrd mid mid.length key ∧ SpineOrd mid mid.length claims ∧
      SpineOrd mid mid.length proof ∧
      EvalFn s.world (qualified (Lower.funName id)) [sd, cd, key, claims, proof] mid (.field 1) h' := by
  have check (f : Lower.Fn) (ok : World.checkFunction s f = true) :
      WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst)
        (qualifyExprF F f.body) :=
    World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name) ok
  have cb := check (byteConverter d) checkedByteFn
  have cf := check ParamsEntry.checkU32Fn checkedWordFn
  have br := check (bridge d id) checkedBridge
  have byteName : (byteConverter d).name = streamToDataByteListName d.bytes ∧
      (byteConverter d).params.map Prod.fst = ["s"] := by
    cases hb : d.byteIsLimbs <;> simp [byteConverter, hb, streamToDataByteListFn]
  rw [byteName.1, byteName.2] at cb
  obtain ⟨streams, ptrs, readHeap, count, hlen32, extR, rel, inner⟩ :=
    wrapper_accepts field io stark checkedWordFn checkedEntry ds dc ev
  rcases streams with _ | ⟨k, streams⟩
  · simp at count
  rcases streams with _ | ⟨c, streams⟩
  · simp at count
  rcases streams with _ | ⟨p, streams⟩
  · simp at count
  cases streams with
  | cons => simp at count
  | nil =>
    cases rel with | cons hk rel =>
    cases rel with | cons hc rel =>
    cases rel with | cons hp rel =>
    cases rel
    obtain ⟨sd, cd, key, claims, proof, mid, ext, hsd, hcd, hkey, hclaims, hproof, ok, oc, op,
      call⟩ := bridge_ord d id digestLocal enumLocal helperLocal field ops io cf cb br hk hc hp inner
    exact ⟨k, c, p, sd, cd, key, claims, proof, mid,
      hlen32 k (by simp), hlen32 c (by simp), hlen32 p (by simp),
      extR.trans ext, hsd, hcd, hkey, hclaims, hproof, ok, oc, op, call⟩

/-! ## `ValOk` of the root arguments -/

theorem layout_spec {program : Generic.Program Nat} {id : Fir.FunId} {d : Layout}
    (ok : layout program id = .ok d) :
    ∃ head, FieldsSpec program id 3 d head (.ptr (.named d.bytes.enumName [])) ∧
      (head = .field ∨ head = BigNatLower.limbsTy) := by
  unfold layout layoutFor inspectLayout at ok
  cases hf : inspectFields program id 3 with
  | error e => simp [hf, bind, Except.bind] at ok
  | ok triple =>
    rcases triple with ⟨d', head, tail⟩
    have spec := inspectFields_spec hf
    simp only [hf, bind, Except.bind] at ok
    by_cases htail : tail = .ptr (.named d'.bytes.enumName [])
    · subst htail
      by_cases hhead : head = .field ∨ head = BigNatLower.limbsTy
      · simp [hhead, pure, Except.pure] at ok
        subst ok
        exact ⟨head, spec, hhead⟩
      · simp [hhead, pure, Except.pure] at ok
    · simp [htail] at ok

private theorem zipIdx_forall₂_zip {α β : Type} {R : α × Nat → β → Prop} :
    ∀ {l : List α} {n : Nat} {fs : List β}, List.Forall₂ R (l.zipIdx n) fs →
      ∀ p ∈ l.zip fs, ∃ i, R (p.1, i) p.2
  | [], _, _, _, p, hp => by simp at hp
  | a :: l, n, fs, hr, p, hp => by
    cases fs with
    | nil => simp at hp
    | cons f fs =>
      simp only [List.zipIdx_cons, List.forall₂_cons] at hr
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨n, hr.1⟩
      · exact zipIdx_forall₂_zip hr.2 p hp

omit [DecidableEq F] in
/-- A checked public digest record satisfies `ValOk` at its record type. -/
theorem valOk_inputDigest {enums : List Aiur.Generic.EnumDecl} {S : List String}
    (hS : checkOrdEnums enums S = true) {d : Layout}
    (hD : ordTyOk S (.named d.digest.enumName []) = true)
    (hctor : findCtorFields enums d.digest.enumName d.digest.mkCtor = some d.wordTypes)
    {h : Heap F} {b : Nat} {pub v : SourceValue F} (hv : InputDigest d h pub v) :
    ValOk enums h b (.named d.digest.enumName []) v := by
  obtain ⟨fields, rfl, rel⟩ := hv
  simp only [ordTyOk, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hD
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hD
  unfold ValOk
  simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    Bool.false_eq_true, ↓reduceIte]
  split
  · trivial
  · rename_i hne
    intro _
    rw [hctor]
    simp only
    have hen : S.contains d.digest.enumName = true := by
      rcases h4 with h64 | hc
      · exact absurd (beq_iff_eq.mpr h64) hne
      · exact hc
    have hfts := RootValOk.ordTyOkList_of_findCtorFields hS hen hctor
    intro p hp
    have hty := RootValOk.ordTyOk_of_mem hfts p.1 (List.of_mem_zip hp).1
    obtain ⟨i, n, _, _, hw⟩ := zipIdx_forall₂_zip rel p hp
    simp only at hw
    by_cases hobj : (p.1 == Lower.objTy) = true
    · simp only [hobj, ↓reduceIte] at hw
      rw [hw]
      refine RootValOk.valOk_of_heapOrdered hS b p.1 _ hty ?_
      unfold HeapOrdered
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact HeapOrdered.field _ _
    · simp only [hobj, Bool.false_eq_true, ↓reduceIte] at hw
      by_cases hlimb : (p.1 == BigNatLower.limbsTy) = true
      · rw [beq_iff_eq.mp hlimb]
        exact RootValOk.valOk_named_args _ _ _ _
      · simp only [hlimb, Bool.false_eq_true, ↓reduceIte] at hw
        rw [hw]
        exact RootValOk.valOk_of_heapOrdered hS b p.1 _ hty (HeapOrdered.field _ _)

omit [DecidableEq F] in
/-- The root arguments of an accepted recursive entry satisfy `RootArgsOk`. -/
theorem rootArgsOk_of_layout {program : Generic.Program Nat} {root : Fir.FunId} {d : Layout}
    (lay : layout program root = .ok d) {mid : Heap F}
    {ds dc sd cd key claims proof : SourceValue F}
    (hsd : InputDigest d mid ds sd) (hcd : InputDigest d mid dc cd)
    (okey : SpineOrd mid mid.length key) (oclaims : SpineOrd mid mid.length claims)
    (oproof : SpineOrd mid mid.length proof) :
    RootArgsOk program root mid [sd, cd, key, claims, proof] := by
  obtain ⟨head, spec, hhead⟩ := layout_spec lay
  obtain ⟨f', hf', htys⟩ := spec.target
  intro f hf guard
  rw [hf'] at hf
  cases hf
  rw [htys] at guard ⊢
  unfold ordParamsOk at guard
  simp only [Bool.and_eq_true] at guard
  obtain ⟨hS, hl⟩ := guard
  generalize RootValOk.reachEnums _ _ = S at hS hl
  simp only [List.replicate, RootValOk.ordTyOkList, Bool.and_eq_true] at hl
  obtain ⟨hD, -, hL, -⟩ := hl
  have hhd : ∀ (h : Heap F) (b : Nat) (v : SourceValue F), ValOk program.enums h b head v := by
    intro h b v
    rcases hhead with rfl | rfl
    · exact (InlineFuseProof.ValOk_field _ _ _ _).mpr trivial
    · exact RootValOk.valOk_named_args _ _ _ _
  have bytesOk : ∀ {v : SourceValue F}, SpineOrd mid mid.length v →
      ValOk program.enums mid mid.length (.named d.bytes.enumName []) v :=
    RootValOk.valOk_spine hL spec.bytes hhd
  exact .cons (valOk_inputDigest hS hD spec.digest hsd)
    (.cons (valOk_inputDigest hS hD spec.digest hcd)
      (.cons (bytesOk okey) (.cons (bytesOk oclaims) (.cons (bytesOk oproof) .nil))))

end IxCC.AiurBackend.RecursiveEntry

namespace IxCC.AiurBackend.RecursiveFirInput

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (BigNatPlan)
open BigNatWholeProof (BTVRs bigFast paramBigReps)
open Fir (Program)
open Fir.Shape (ShapeCert ValsOk)
open RootValOk (RootArgsOk)

variable {F : Type} [Field F] [DecidableEq F]

/-- `publicEntryOk_sound`, with `RootArgsOk` for the arguments of the root call. -/
theorem publicEntryOk_sound_ord {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    (field : Gadgets.FieldCompatible F) (kernel : KernelPrimSpec.KernelPrimContracts s.world)
    (io : WitnessIO.IxVMIOWorld s.world)
    {entry : String} (checked : publicEntryOk P cert plan i program s spec entry = true)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world entry [sys, claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (layout : RecursiveEntry.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (k c p : List UInt8) (args : List (SourceValue F))
      (mid : Heap F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (BigNatWholeProof.retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      RecursiveEntry.layout program root = .ok layout ∧
      resolveLayouts internal cert root layout = some (slot, b) ∧
      Heap.Extends h mid ∧ k.length < 2 ^ 32 ∧ c.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (encodeArgs internal slot b ns nc k c p) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (encodeArgs internal slot b ns nc k c p) ∧
      EvalFn s.world (Lower.qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args := by
  let I := StructuredEntry.functionsOnly P
  cases ex : P.exports[i]? with
  | none => simp [publicEntryOk, ex] at checked
  | some root =>
    cases lay : RecursiveEntry.layout program root with
    | error e => simp [publicEntryOk, ex, lay] at checked
    | ok d =>
      cases desc : resolveLayouts I cert root d with
      | none =>
        simp [publicEntryOk, ex, lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc]
          at checked
      | some ds =>
        rcases ds with ⟨slot,b⟩
        unfold publicEntryOk at checked
        dsimp only at checked
        rw [ex] at checked
        simp only [lay, ← show I = StructuredEntry.functionsOnly P from rfl, desc, Bool.and_eq_true,
          decide_eq_true_eq] at checked
        obtain ⟨⟨⟨⟨⟨⟨⟨hc, names⟩, stark⟩, w⟩, bfn⟩, br⟩, en⟩, ac⟩ := checked
        obtain ⟨size,ret,dn,bn,hn,wrapped,an,target,pass⟩ := names
        rw [← an] at ev
        have inner := CompressionIntrinsics.aliasEntry_sound_of_check wrapped ac ev
        simp only [pass, Bool.false_eq_true, ite_false, target] at inner
        obtain ⟨k,c,p,sd,cd,vk,vc,vp,mid,hk32,hc32,hp32,ext,hs,hc',hk,hcs,hp,ok,oc,op,call⟩ :=
          RecursiveEntry.entry_calls_selected_ord d root dn bn hn field kernel io stark w bfn br en
            sys claim inner
        cases selected : I.fun? root with
        | none => simp [inputsOk, selected] at hc
        | some fd =>
          obtain ⟨ns,nc,pubS,pubC,reps,vals⟩ := inputs_sound selected hc hs hc' hk hcs hp
          exact ⟨root,fd,d,slot,b,ns,nc,k,c,p,_,mid,rfl,selected,size,ret,lay,desc,ext,hk32,hc32,
            hp32,pubS,pubC,reps,vals,call,
            RecursiveEntry.rootArgsOk_of_layout lay hs hc' ok oc op⟩

/-- For Goldilocks all remaining library premises are checks on the same prepared source. -/
theorem publicEntryOk_goldilocks_ord {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {i : Nat} {program : Generic.Program Nat} {s : Generic.Source Aiur.Library.U32.Goldilocks.F}
    {spec : CompressionIntrinsics.AliasSpec}
    {entry : String} (checked : publicEntryOk P cert plan i program s spec entry = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (blake : Blake3Spec.checkBlake3World s = true) (io : WitnessIO.checkIxvmIOFunctions s = true)
    {sys claim : SourceValue Aiur.Library.U32.Goldilocks.F}
    {h h' : Heap Aiur.Library.U32.Goldilocks.F}
    (ev : EvalFn s.world entry [sys,claim] h (.tuple []) h') :
    let internal := StructuredEntry.functionsOnly P
    ∃ (root : Fir.FunId) (fd : Fir.Fun) (layout : RecursiveEntry.Layout) (slot : CtorSlot)
      (b : BytesLayout) (ns nc : List Nat) (k c p : List UInt8)
      (args : List (SourceValue Aiur.Library.U32.Goldilocks.F))
      (mid : Heap Aiur.Library.U32.Goldilocks.F),
      P.exports[i]? = some root ∧ internal.fun? root = some fd ∧ root < internal.size ∧
      (BigNatWholeProof.retBigRep cert plan (bigFast internal cert) root).isFieldNat = true ∧
      RecursiveEntry.layout program root = .ok layout ∧
      resolveLayouts internal cert root layout = some (slot, b) ∧
      Heap.Extends h mid ∧ k.length < 2 ^ 32 ∧ c.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      BTVRs internal cert plan (bigFast internal cert) mid
        (paramBigReps cert plan (bigFast internal cert) root fd)
        (encodeArgs internal slot b ns nc k c p) args ∧
      ValsOk cert TypedBackward.dummyEnc (cert.fn root).params
        (encodeArgs internal slot b ns nc k c p) ∧
      EvalFn s.world (Lower.qualified (Lower.funName root)) args mid (.field 1) h' ∧
      RootArgsOk program root mid args :=
  publicEntryOk_sound_ord TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks kernel)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check blake) io) checked ev

/-- info: 'IxCC.AiurBackend.RecursiveFirInput.publicEntryOk_goldilocks_ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms publicEntryOk_goldilocks_ord

end IxCC.AiurBackend.RecursiveFirInput
