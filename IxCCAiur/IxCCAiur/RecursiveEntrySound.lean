import IxCCAiur.RecursiveEntryProof

/-!
# Acceptance at the recursive verifier's public interface

The checked ingress functions read two public digests and three private streams.
Every successful call gives a call to the selected verifier using those same words
and bytes, including when the typed program stores a natural number in limbs.
-/

namespace IxCC.AiurBackend.RecursiveEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open WitnessIO KernelPrimSpec Backward
open Lower (qualified qualifyExprF)
open Gadgets (WorldHasFn FieldCompatible evalExpr_var_inv evalExpr_index_inv)

variable {F : Type} [Field F] [DecidableEq F]

private theorem recordWord_sound {world : World F} (ty : Lower.Ty) (input : Lower.Expr)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checked : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    {depth : Nat} {env : Environment F Nat} {h h' : Heap F} {v : SourceValue F}
    (ev : EvalExprN world depth [] env (qualifyExprF F (recordWord ty input)) h v h') :
    ∃ (n : Nat) (mid : Heap F), n < 2 ^ 32 ∧
      EvalExprN world depth [] env (qualifyExprF F input) h (.field (n : F)) mid ∧
      Heap.Extends mid h' ∧
      if ty == Lower.objTy then v = .construct Lower.objQName "N" [.field (n : F)]
      else if ty == BigNatLower.limbsTy then RepLimbsC h' n v else v = .field (n : F) := by
  by_cases boxed : ty = Lower.objTy
  · subst ty
    have hobj : Lower.qualifyName Lower.objName = Lower.objQName := by decide
    simp only [recordWord, beq_self_eq_true, ite_true, Lower.natE, Lower.mk, qualifyExprF,
      Lower.qualifyExpr, Generic.Expr.map, List.map, hobj] at ev
    cases ev with
    | construct args =>
      cases args with | cons inner done =>
      cases done
      obtain ⟨n, mid, hn, orig, ext, encoded⟩ :=
        checkedWord_sound Lower.objTy input field ops io checked inner
      have diff : (Lower.objTy == BigNatLower.limbsTy) = false := by
        apply beq_false_of_ne
        intro eq
        have bad := (Generic.Ty.named.inj eq).2
        cases bad
      simp only [diff, Bool.false_eq_true, ite_false] at encoded
      exact ⟨n, mid, hn, orig, ext, by simp [encoded, instanceName, Instance.symbol]⟩
  · have hb : (ty == Lower.objTy) = false := beq_eq_false_iff_ne.mpr boxed
    simp only [recordWord, hb, Bool.false_eq_true, ite_false] at ev ⊢
    exact checkedWord_sound ty input field ops io checked ev

/-- An encoded word equals the indexed public word, with the range and the canonical
limb representation checked whenever the lowered field uses arbitrary precision. -/
def DigestField (h : Heap F) (pub : SourceValue F) (spec : Lower.Ty × Nat) (v : SourceValue F) : Prop :=
  ∃ n : Nat, n < 2 ^ 32 ∧ projectValue pub spec.2 = .ok (.field (n : F)) ∧
    if spec.1 == Lower.objTy then v = .construct Lower.objQName "N" [.field (n : F)]
    else if spec.1 == BigNatLower.limbsTy then RepLimbsC h n v else v = .field (n : F)

omit [DecidableEq F] in
private theorem DigestField.mono {h h' : Heap F} {pub v : SourceValue F} {spec : Lower.Ty × Nat}
    (ext : Heap.Extends h h') (value : DigestField h pub spec v) : DigestField h' pub spec v := by
  obtain ⟨n, hn, hp, hr⟩ := value
  refine ⟨n, hn, hp, ?_⟩
  by_cases obj : (spec.1 == Lower.objTy) = true
  · simpa [obj] using hr
  · by_cases limbs : (spec.1 == BigNatLower.limbsTy) = true
    · simp [obj, limbs] at hr ⊢
      exact repLimbsC_mono ext hr
    · simpa [obj, limbs] using hr

private theorem digestArgs_sound {world : World F} (field : FieldCompatible F)
    (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checked : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    {depth : Nat} {env : Environment F Nat} {name : String} {pub : SourceValue F}
    (lookup : env.find? (·.1 == name) = some (name, pub))
    (specs : List (Lower.Ty × Nat)) {h h' : Heap F} {out : List (SourceValue F)}
    (ev : EvalArgsN world depth [] env
      (specs.map fun (ty, i) => qualifyExprF F (recordWord ty (.index (Lower.vE name) i)))
      h out h') : Heap.Extends h h' ∧ List.Forall₂ (DigestField h' pub) specs out := by
  induction specs generalizing h h' out with
  | nil =>
    cases ev
    exact ⟨Heap.Extends.refl _, .nil⟩
  | cons spec specs ih =>
    rcases spec with ⟨ty, i⟩
    cases ev with
    | cons evalHead evalRest =>
      obtain ⟨n, mid, hn, source, ext, encoded⟩ := recordWord_sound ty _ field ops io checked evalHead
      have idx : EvalExpr world [] env (.index (.var name) i) h (.field (n : F)) mid := by
        simpa only [qualifyExprF, Lower.qualifyExpr, Lower.vE, Generic.Expr.map] using source.toEvalExpr
      obtain ⟨v, evar, proj⟩ := evalExpr_index_inv idx
      obtain ⟨found, rfl⟩ := evalExpr_var_inv evar
      rw [lookup] at found
      have eq : v = pub := by simpa using found.symm
      subst v
      obtain ⟨extTail, tail⟩ := ih evalRest
      exact ⟨ext.trans extTail, .cons (DigestField.mono extTail ⟨n, hn, proj, encoded⟩) tail⟩

theorem checkedDigest_sound {world : World F} (d : Layout)
    (localName : Lower.hasDoubleColon d.digest.enumName.toList = false)
    (field : FieldCompatible F) (ops : KernelPrimContracts world) (io : IxVMIOWorld world)
    (checked : WorldHasFn world (qualified ParamsEntry.checkU32Name) ["x"]
      (qualifyExprF F ParamsEntry.checkU32Body))
    {depth : Nat} {name : String} {env : Environment F Nat} {pub result : SourceValue F}
    (lookup : env.find? (·.1 == name) = some (name, pub)) {h h' : Heap F}
    (ev : EvalExprN world depth [] env (qualifyExprF F (checkedDigest d name)) h result h') :
    ∃ fields, Heap.Extends h h' ∧
      result = .construct (qualified d.digest.enumName) d.digest.mkCtor fields ∧
      List.Forall₂ (DigestField h' pub) d.wordTypes.zipIdx fields := by
  have hname : Lower.qualifyName d.digest.enumName = qualified d.digest.enumName := by
    simp [Lower.qualifyName, localName]
  simp only [checkedDigest, List.mapIdx_eq_zipIdx_map, qualifyExprF, Lower.qualifyExpr,
    Generic.Expr.map, hname, List.map_map] at ev
  cases ev with
  | construct args =>
    obtain ⟨ext, fields⟩ := digestArgs_sound field ops io checked lookup d.wordTypes.zipIdx args
    exact ⟨_, ext, by simp [instanceName, Instance.symbol], fields⟩

/-- The generated record represents the coordinates of one fixed public digest. -/
def InputDigest (d : Layout) (h : Heap F) (pub v : SourceValue F) : Prop :=
  ∃ fields, v = .construct (qualified d.digest.enumName) d.digest.mkCtor fields ∧
    List.Forall₂ (DigestField h pub) d.wordTypes.zipIdx fields

omit [DecidableEq F] in
theorem InputDigest.mono {d : Layout} {h h' : Heap F} {pub v : SourceValue F}
    (ext : Heap.Extends h h') (hr : InputDigest d h pub v) : InputDigest d h' pub v := by
  obtain ⟨fields, eq, rel⟩ := hr
  exact ⟨fields, eq, rel.imp fun _ _ hv => DigestField.mono ext hv⟩

omit [DecidableEq F] in
theorem InputBytes.mono {d : Layout} {h h' : Heap F} {bs : List UInt8} {v : SourceValue F}
    (ext : Heap.Extends h h') (hr : InputBytes d h bs v) : InputBytes d h' bs v := by
  cases hb : d.byteIsLimbs with
  | false =>
    simp [InputBytes, hb] at hr ⊢
    exact hr.mono ext
  | true =>
    simp [InputBytes, hb] at hr ⊢
    exact hr.mono ext

private theorem byteVar_sound {world : World F} (d : Layout)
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
    Heap.Extends h h' ∧ InputBytes d h' bs result := by
  have nameEq : Lower.qualifyName (streamToDataByteListName d.bytes) =
      qualified (streamToDataByteListName d.bytes) := by simp [Lower.qualifyName, helperLocal]
  simp only [Lower.callE, Lower.vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map,
    List.map, nameEq] at ev
  obtain ⟨_, _, _, _, evar, call⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨found, rfl⟩ := evalExprN_var_inv evar
  rw [lookup] at found
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at found
  subst found
  exact byteConverter_sound d enumLocal helperLocal field ops io checked source call.toEvalFn


private theorem plainDigest (d : Layout) (name : String) :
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

/-- The bridge delegates to the selected typed function with the two public digests and
the same three byte streams, all represented in the heap at the call. -/
theorem bridge_sound {world : World F} (d : Layout) (id : Fir.FunId)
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
      InputBytes d mid p proof ∧ EvalFn world (qualified (Lower.funName id))
        [sd, cd, key, claims, proof] mid r h' := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  have plain : Lower.isPlainExpr (qualifyExprF F (bridge d id).body) = true := by
    rw [Lower.isPlainExpr_qualifyExprF]
    simp [bridge, Lower.callE, Lower.isPlainExpr, Lower.isPlainList, Lower.vE, plainDigest]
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
  obtain ⟨ext3, key⟩ := byteVar_sound d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "key") (v := vk) (by rfl) (hkey.mono (ext1.trans ext2)) e3
  obtain ⟨ext4, claim⟩ := byteVar_sound d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "claims") (v := vc) (by rfl) (hclaims.mono ((ext1.trans ext2).trans ext3)) e4
  obtain ⟨ext5, proof⟩ := byteVar_sound d enumLocal helperLocal field ops io checkedByteFn
    (env := locals) (name := "proof") (v := vp) (by rfl) (hproof.mono (((ext1.trans ext2).trans ext3).trans ext4)) e5
  have ed1 : InputDigest d _ ds _ := ⟨xs, eq1, rep1⟩
  have ed2 : InputDigest d _ dc _ := ⟨ys, eq2, rep2⟩
  exact ⟨_, _, _, _, _, _, (((ext1.trans ext2).trans ext3).trans ext4).trans ext5,
    ed1.mono (((ext2.trans ext3).trans ext4).trans ext5), ed2.mono ((ext3.trans ext4).trans ext5),
    key.mono (ext4.trans ext5), claim.mono ext5, proof, call.toEvalFn⟩

/-- An accepted generated entry supplies the original verifier with exactly the two public
digests and three private byte sequences in its checked representation. -/
theorem entry_calls_selected {s : Generic.Source F} {i : Nat} (d : Layout) (id : Fir.FunId)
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
    obtain ⟨sd, cd, key, claims, proof, mid, ext, hsd, hcd, hkey, hclaims, hproof, call⟩ :=
      bridge_sound d id digestLocal enumLocal helperLocal field ops io cf cb br hk hc hp inner
    exact ⟨k, c, p, sd, cd, key, claims, proof, mid,
      hlen32 k (by simp), hlen32 c (by simp), hlen32 p (by simp),
      extR.trans ext, hsd, hcd, hkey, hclaims, hproof, call⟩


/-- info: 'IxCC.AiurBackend.RecursiveEntry.entry_calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_calls_selected

end IxCC.AiurBackend.RecursiveEntry
