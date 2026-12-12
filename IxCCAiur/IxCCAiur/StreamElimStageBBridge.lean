import IxCCAiur.StreamElimStageB

/-! # Certified Stage A × Stage B Composition Bridge (`IxCCAiur.StreamElimStageBBridge`)

Completes the Stage A (`ByteList → Bytes::Stream`) × Stage B (`ixvm.bytes.*` + `ixvm.codec.*`)
certified composition chain on top of `IxCCAiur.StreamElimStageB` (Sections 1–3) without
modifying the audited standalone `IxCCAiur.StreamElimBridge`:

1. **Section 4 (`virtualOrigWorldAB` Transports, `BigLoweredWorld`, & `StreamWorldBridgeN`):**
   - `sameAuxWorld_virtualOrigWorldAB`, `vCodecWorld_virtualOrigWorldAB`,
     `worldRelAgreeOn_wOpt_virtualOrigWorldAB`, `evalFnN_virtualOrigWorldAB_to_wOpt`,
     `bigLoweredWorld_virtualOrigWorldAB`, `bigLoweredWorld_virtualOrigWorldAB_of_check`,
     `blake3LibraryWorld_virtualOrigWorldAB`, `u8FromFieldSpec_virtualOrigWorldAB`,
     `bytesPrimContracts_unfusedWorldExcept`, `codecPrimWorld_unfusedWorldExcept`,
     `codecPrimContracts_unfusedWorldExcept`, `codecPrimBaseContracts_virtualOrigWorldAB`,
     `codecHelperHeapFree_wOpt_wOrigAB`, `codecHelperHeapFree_wOrigAB_wOpt`,
     `prepReadTagU64Add_unfusedWorldExcept`.
   - Unified `bound_call_stageB_spec` discharging all **9 Stage B stream-typed bindings**
     (`digest_to_stream`, `prepend_digest`, `write_u32_le`, `read_tag0`, `read_tag2`,
     `read_tag4`, `read_addr32`, `read_bytes_slice`, `skip_bytes_n` — canonical & adapted
     monomorphic result structs) at exact depth `dOrig = dOpt` (`+0` depth slack, `+0` ROM slack).
   - `streamWorldBridgeN_of_virtualOrigWorldAB`: main Stage A × Stage B `StreamWorldBridgeN`
     constructor directly from `checkStreamElimStageABBridge = true`.
2. **Section 5 (`BigBoundSoundRelativeBelow` on `virtualOrigWorldAB` for All 9 Stage B Ops):**
   - Zero-adapter backward `BigBoundSoundRelativeBelow` soundness for all 9 Stage B ops on
     `virtualOrigWorldAB` (zero untouched-tail traversal, exact depth bound for
     `read_bytes_slice` & `skip_bytes_n`), plus `bigBoundHookBelow_virtualOrigWorldAB`.
3. **Section 6 (`#guard_msgs #print axioms` Fences):**
   - Pins every headline theorem strictly to `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimStageBBridge

open IxCC.AiurBackend
open IxCC.AiurBackend.StreamElimBridge
open IxCC.AiurBackend.StreamElimStageB
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.WitnessIO
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.Backward
open IxCC.Fir
open IxCC.Fir.Shape
open Aiur
open Aiur.Generic
open Aiur.Generic.SourceSemantics
open Blake3Spec

/-! ## Section 4: `virtualOrigWorldAB` Transports, `BigLoweredWorld`, & `StreamWorldBridgeN` -/

section StageBWorldTransports

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 Pure String & Subworld Helpers -/

omit [Field F] [DecidableEq F] in
private theorem qualified_inj_ab {a b : String} (h : qualified a = qualified b) : a = b := by
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [qualified, moduleName, String.toList_append] at h1
  exact String.ext h1

omit [Field F] [DecidableEq F] in
private theorem qualified_ne_of_ne_ab {a b : String} (h : a ≠ b) : qualified a ≠ qualified b :=
  fun heq => h (qualified_inj_ab heq)

omit [Field F] [DecidableEq F] in
private theorem vCodecLocalName_ne_toStream64_ab (d : DataByteListDesc) (sfx : String) :
    vCodecLocalName d sfx ≠ virtualToStream64Name d := by
  intro h
  have h1 := congrArg (fun s => s.toList.take 8) h
  simp [vCodecLocalName, virtualToStream64Name, String.toList_append] at h1

omit [Field F] [DecidableEq F] in
private theorem vCodecQual_ne_toStream64_ab (d : DataByteListDesc) (sfx : String) :
    vCodecQual d sfx ≠ qualified (virtualToStream64Name d) :=
  qualified_ne_of_ne_ab (vCodecLocalName_ne_toStream64_ab d sfx)

omit [Field F] [DecidableEq F] in
private theorem vCodecLocalName_inj_ab {d : DataByteListDesc} {s1 s2 : String}
    (h : vCodecLocalName d s1 = vCodecLocalName d s2) : s1 = s2 := by
  have h1 := congrArg
    (fun s => s.toList.drop ("_ixvm_v_codec_" ++ d.enumName ++ "_").toList.length) h
  simp only [vCodecLocalName, String.toList_append] at h1
  rw [List.drop_left, List.drop_left] at h1
  exact String.ext h1

omit [Field F] [DecidableEq F] in
private theorem vCodecQual_inj_ab {d : DataByteListDesc} {s1 s2 : String}
    (h : vCodecQual d s1 = vCodecQual d s2) : s1 = s2 :=
  vCodecLocalName_inj_ab (qualified_inj_ab h)

omit [Field F] [DecidableEq F] in
private theorem mem_vCodecLocalNames_ab (d : DataByteListDesc) {sfx : String}
    (hsfx : sfx ∈ vCodecSuffixes) : vCodecLocalName d sfx ∈ vCodecLocalNames d :=
  List.mem_map.mpr ⟨sfx, hsfx, rfl⟩

omit [DecidableEq F] in
private theorem find?_vCodecFns_none_of_not_mem_ab {d : DataByteListDesc} {nm : String}
    (h : ∀ sfx ∈ vCodecSuffixes, nm ≠ vCodecQual d sfx) :
    (vCodecFns (F := F) d).find? (fun e => nm == e.1) = none := by
  have h0 : nm ≠ vCodecQual d "read_u64_le" := h _ (by decide)
  have h1 : nm ≠ vCodecQual d "read_tag_u64_add" := h _ (by decide)
  have h2 : nm ≠ vCodecQual d "read_tag_wide" := h _ (by decide)
  have h3 : nm ≠ vCodecQual d "read_tag_tail" := h _ (by decide)
  have h4 : nm ≠ vCodecQual d "read_tag0" := h _ (by decide)
  have h5 : nm ≠ vCodecQual d "read_tag2" := h _ (by decide)
  have h6 : nm ≠ vCodecQual d "read_tag4" := h _ (by decide)
  have h7 : nm ≠ vCodecQual d "read_addr32" := h _ (by decide)
  have h8 : nm ≠ vCodecQual d "skip_bytes_n" := h _ (by decide)
  have h9 : nm ≠ vCodecQual d "read_bytes_slice" := h _ (by decide)
  simp [vCodecFns, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1,
    beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
    beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h7,
    beq_eq_false_iff_ne.mpr h8, beq_eq_false_iff_ne.mpr h9]

omit [Field F] [DecidableEq F] in
private theorem not_mem_vCodecLocalNames_to_ne_ab {d : DataByteListDesc} {localNm : String}
    (h : (vCodecLocalNames d).contains localNm = false) :
    ∀ sfx ∈ vCodecSuffixes, qualified localNm ≠ vCodecQual d sfx := by
  intro sfx hsfx heq
  have hloc : localNm = vCodecLocalName d sfx := qualified_inj_ab heq
  subst hloc
  have hc : (vCodecLocalNames d).contains (vCodecLocalName d sfx) = true :=
    List.contains_iff_mem.mpr (mem_vCodecLocalNames_ab d hsfx)
  rw [hc] at h; cases h

omit [Field F] [DecidableEq F] in
private theorem find?_eq_some_of_mem_nodup_ab {α : Type} {key : α → String}
    {xs : List α} {x : α} (hnd : (xs.map key).Nodup) (hx : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · simp
    · have hne : key hd ≠ key x := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨x, htl, rfl⟩)
      simp only [beq_eq_false_iff_ne.mpr hne]
      exact ih hnd.2 htl

omit [Field F] [DecidableEq F] in
private theorem find?_stageB_eq_some_ab {specs : List StageBSpec} {sp : StageBSpec}
    (hnd : (specs.map (·.fnName)).Nodup) (hsp : sp ∈ specs) :
    specs.find? (fun s => qualified sp.fnName == qualified s.fnName) = some sp := by
  induction specs with
  | nil => cases hsp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hsp with rfl | htl
    · simp
    · have hne : sp.fnName ≠ hd.fnName := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨sp, htl, rfl⟩)
      simp only [beq_eq_false_iff_ne.mpr (qualified_ne_of_ne_ab hne)]
      exact ih hnd.2 htl

omit [Field F] [DecidableEq F] in
private theorem find?_stageB_none_of_not_mem_ab {specs : List StageBSpec} {nm : String}
    (h : ∀ sp ∈ specs, nm ≠ qualified sp.fnName) :
    specs.find? (fun sp => nm == qualified sp.fnName) = none := by
  induction specs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.find?_cons,
      beq_eq_false_iff_ne.mpr (h hd List.mem_cons_self)]
    exact ih fun sp hsp => h sp (List.mem_cons_of_mem _ hsp)

omit [Field F] [DecidableEq F] in
private theorem find?_unbound_eq_some_ab {fns : List Fn} {boundNames : List String} {f : Fn}
    (hnd : (fns.map (·.name)).Nodup) (hf : f ∈ fns) (hUnb : f.name ∉ boundNames) :
    fns.find? (fun g => !boundNames.contains g.name && (qualified f.name == qualified g.name)) =
    some f := by
  induction fns with
  | nil => cases hf
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | hrest
    · have hnot : boundNames.contains f.name = false := by
        cases hc : boundNames.contains f.name with
        | false => rfl
        | true => exact False.elim (hUnb (List.contains_iff_mem.mp hc))
      simp only [hnot, Bool.not_false, beq_self_eq_true, Bool.and_self]
    · have hneG : f.name ≠ g.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨f, hrest, rfl⟩)
      simp only [beq_eq_false_iff_ne.mpr (qualified_ne_of_ne_ab hneG), Bool.and_false]
      exact ih hnd.2 hrest

omit [Field F] [DecidableEq F] in
private theorem absTyOfLower_named_of_any_ab {enums : List Aiur.Generic.EnumDecl} {nm : String}
    (h : enums.any (·.name == nm) = true) :
    absTyOfLower enums (.named nm []) = .enum nm := by
  simp [absTyOfLower, h]

omit [Field F] [DecidableEq F] in
private theorem qualifyName_eq_qualified_of_noColon_ab {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm := by
  simp [qualifyName, h]

omit [Field F] [DecidableEq F] in
private theorem safeStageBEnumName_parts_ab {d : DataByteListDesc} {en : String}
    (h : safeStageBEnumName d en = true) :
    en ≠ d.enumName ∧ hasDoubleColon en.toList = false ∧
    qualified en ≠ qualified d.enumName ∧ qualified en ≠ Blake3Spec.byteStreamEnum := by
  unfold safeStageBEnumName at h
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨hneD, hnoCol⟩, _⟩ := h
  refine ⟨hneD, hnoCol, qualified_ne_of_ne_ab hneD, ?_⟩
  intro heq
  have h1 := congrArg (fun s => s.toList.head?) heq
  simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
    String.toList_append, String.toList_ofList] at h1

/-! ### 4.2 `virtualOrigWorldAB` Preparation & `VCodecWorld` -/

omit [DecidableEq F] in
theorem sameAuxWorld_virtualOrigWorldAB (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) :
    InlineFuseProof.SameAuxWorld
      (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs) wOpt :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_toStream64 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) (v : SourceValue F) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare
      (qualified (virtualToStream64Name d)) [v] =
    .ok ([], [("xs", v)], StreamElimBridge.virtualToStream64Body d) := by
  simp [virtualOrigWorldAB]

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) (v : SourceValue F) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames (some spec) stageBSpecs).prepare
      (qualified spec.fnName) [v] =
    .ok ([], [(spec.argNm, v)], StreamElimBridge.virtualF13Body F d spec) := by
  simp [virtualOrigWorldAB, qualified_ne_of_ne_ab hneTS]

omit [DecidableEq F] in
theorem virtualOrigWorldAB_hasFn_f13 (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (spec : F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hneTS : spec.fnName ≠ virtualToStream64Name d) :
    WorldHasFn (virtualOrigWorldAB wOpt lpOrig d boundNames (some spec) stageBSpecs)
      (qualified spec.fnName) [spec.argNm] (StreamElimBridge.virtualF13Body F d spec) := by
  intro args types locals expr hprep
  simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr (qualified_ne_of_ne_ab hneTS),
    beq_self_eq_true, ↓reduceIte] at hprep
  cases args with
  | nil => cases hprep
  | cons v rest =>
    cases rest with
    | cons _ _ => cases hprep
    | nil =>
      injection hprep with hEq
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq F] in
private theorem virtualOrigWorldAB_prepare_vCodec_aux (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hF13NoVC : ∀ spec, f13Spec? = some spec → (vCodecLocalNames d).contains spec.fnName = false)
    {sfx : String} (hsfx : sfx ∈ vCodecSuffixes)
    {ps : List String} {body : Aiur.Generic.Expr F}
    (hfind : (vCodecFns (F := F) d).find? (fun e => vCodecQual d sfx == e.1) =
      some (vCodecQual d sfx, ps, body))
    (args : List (SourceValue F)) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare
      (vCodecQual d sfx) args =
    if args.length == ps.length then .ok ([], ps.zip args, body)
    else .error (.unboundVariable (vCodecQual d sfx)) := by
  have hneTS := vCodecQual_ne_toStream64_ab d sfx
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hneTS, hfind,
      Bool.false_eq_true, ↓reduceIte]
  | some spec =>
    have hneF13 := Ne.symm (not_mem_vCodecLocalNames_to_ne_ab (hF13NoVC spec rfl) sfx hsfx)
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hneTS,
      beq_eq_false_iff_ne.mpr hneF13, hfind, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem vCodecWorld_virtualOrigWorldAB (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hF13NoVC : ∀ spec, f13Spec? = some spec → (vCodecLocalNames d).contains spec.fnName = false) :
    VCodecWorld (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs) d := by
  have hne : ∀ {s1 s2 : String}, s1 ≠ s2 → (vCodecQual d s1 == vCodecQual d s2) = false :=
    fun h => beq_eq_false_iff_ne.mpr fun heq => h (vCodecQual_inj_ab heq)
  have hEntry : ∀ entry ∈ vCodecFns (F := F) d, ∀ args : List (SourceValue F),
      (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare entry.1 args =
        if args.length == entry.2.1.length then .ok ([], entry.2.1.zip args, entry.2.2)
        else .error (.unboundVariable entry.1) := by
    intro entry hmem args
    simp only [vCodecFns, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide) (by simp [vCodecFns]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag_u64_add" ≠ "read_u64_le")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag_wide" ≠ "read_u64_le"),
          hne (by decide : "read_tag_wide" ≠ "read_tag_u64_add")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag_tail" ≠ "read_u64_le"),
          hne (by decide : "read_tag_tail" ≠ "read_tag_u64_add"),
          hne (by decide : "read_tag_tail" ≠ "read_tag_wide")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag0" ≠ "read_u64_le"),
          hne (by decide : "read_tag0" ≠ "read_tag_u64_add"),
          hne (by decide : "read_tag0" ≠ "read_tag_wide"),
          hne (by decide : "read_tag0" ≠ "read_tag_tail")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag2" ≠ "read_u64_le"),
          hne (by decide : "read_tag2" ≠ "read_tag_u64_add"),
          hne (by decide : "read_tag2" ≠ "read_tag_wide"),
          hne (by decide : "read_tag2" ≠ "read_tag_tail"),
          hne (by decide : "read_tag2" ≠ "read_tag0")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_tag4" ≠ "read_u64_le"),
          hne (by decide : "read_tag4" ≠ "read_tag_u64_add"),
          hne (by decide : "read_tag4" ≠ "read_tag_wide"),
          hne (by decide : "read_tag4" ≠ "read_tag_tail"),
          hne (by decide : "read_tag4" ≠ "read_tag0"),
          hne (by decide : "read_tag4" ≠ "read_tag2")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_addr32" ≠ "read_u64_le"),
          hne (by decide : "read_addr32" ≠ "read_tag_u64_add"),
          hne (by decide : "read_addr32" ≠ "read_tag_wide"),
          hne (by decide : "read_addr32" ≠ "read_tag_tail"),
          hne (by decide : "read_addr32" ≠ "read_tag0"),
          hne (by decide : "read_addr32" ≠ "read_tag2"),
          hne (by decide : "read_addr32" ≠ "read_tag4")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "skip_bytes_n" ≠ "read_u64_le"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag_u64_add"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag_wide"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag_tail"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag0"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag2"),
          hne (by decide : "skip_bytes_n" ≠ "read_tag4"),
          hne (by decide : "skip_bytes_n" ≠ "read_addr32")]) args
    · exact virtualOrigWorldAB_prepare_vCodec_aux wOpt lpOrig d boundNames f13Spec? stageBSpecs
        hF13NoVC (by decide)
        (by simp [vCodecFns, hne (by decide : "read_bytes_slice" ≠ "read_u64_le"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag_u64_add"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag_wide"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag_tail"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag0"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag2"),
          hne (by decide : "read_bytes_slice" ≠ "read_tag4"),
          hne (by decide : "read_bytes_slice" ≠ "read_addr32"),
          hne (by decide : "read_bytes_slice" ≠ "skip_bytes_n")]) args
  refine ⟨fun entry hmem args hlen => ?_, fun entry hmem args ts locs body hprep => ?_⟩
  · rw [hEntry entry hmem args, hlen]; simp
  · rw [hEntry entry hmem args] at hprep
    split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, beq_iff_eq.mp hlen, rfl, rfl⟩
    · cases hprep

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_stageB (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hNdSB : (stageBSpecs.map (·.fnName)).Nodup)
    {sp : StageBSpec} (hsp : sp ∈ stageBSpecs)
    (hneTS : sp.fnName ≠ virtualToStream64Name d)
    (hNoVC : (vCodecLocalNames d).contains sp.fnName = false)
    (hneF13 : ∀ f13, f13Spec? = some f13 → sp.fnName ≠ f13.fnName)
    {args : List (SourceValue F)} (hlen : args.length = sp.params.length) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare
      (qualified sp.fnName) args =
    .ok ([], sp.params.zip args, sp.virtualOrigBodyF d) := by
  have hTS := qualified_ne_of_ne_ab hneTS
  have hVCNone : (vCodecFns (F := F) d).find? (fun e => qualified sp.fnName == e.1) = none :=
    find?_vCodecFns_none_of_not_mem_ab (not_mem_vCodecLocalNames_to_ne_ab hNoVC)
  have hSBFind := find?_stageB_eq_some_ab hNdSB hsp
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS, hVCNone, hSBFind,
      hlen, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  | some f13 =>
    have hF13 := qualified_ne_of_ne_ab (hneF13 f13 rfl)
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS,
      beq_eq_false_iff_ne.mpr hF13, hVCNone, hSBFind,
      hlen, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem virtualOrigWorldAB_hasFn_stageB (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hNdSB : (stageBSpecs.map (·.fnName)).Nodup)
    {sp : StageBSpec} (hsp : sp ∈ stageBSpecs)
    (hneTS : sp.fnName ≠ virtualToStream64Name d)
    (hNoVC : (vCodecLocalNames d).contains sp.fnName = false)
    (hneF13 : ∀ f13, f13Spec? = some f13 → sp.fnName ≠ f13.fnName) :
    WorldHasFn (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs)
      (qualified sp.fnName) sp.params (sp.virtualOrigBodyF d) := by
  intro args ts locs expr hprep
  have hTS := qualified_ne_of_ne_ab hneTS
  have hVCNone : (vCodecFns (F := F) d).find? (fun e => qualified sp.fnName == e.1) = none :=
    find?_vCodecFns_none_of_not_mem_ab (not_mem_vCodecLocalNames_to_ne_ab hNoVC)
  have hSBFind := find?_stageB_eq_some_ab hNdSB hsp
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS, hVCNone, hSBFind,
      Bool.false_eq_true, ↓reduceIte] at hprep
    split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, beq_iff_eq.mp hlen, rfl, rfl⟩
    · cases hprep
  | some f13 =>
    have hF13 := qualified_ne_of_ne_ab (hneF13 f13 rfl)
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS,
      beq_eq_false_iff_ne.mpr hF13, hVCNone, hSBFind, Bool.false_eq_true, ↓reduceIte] at hprep
    split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, beq_iff_eq.mp hlen, rfl, rfl⟩
    · cases hprep

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    (hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames)
    {args : List (SourceValue F)} (hlen : args.length = f.params.length) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare
      (qualified f.name) args =
    .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
  have hTS := qualified_ne_of_ne_ab (hNoTS f hf)
  have hVCNone : (vCodecFns (F := F) d).find? (fun e => qualified f.name == e.1) = none :=
    find?_vCodecFns_none_of_not_mem_ab (not_mem_vCodecLocalNames_to_ne_ab (hNoVC f hf))
  have hSBNone : stageBSpecs.find? (fun sp => qualified f.name == qualified sp.fnName) = none :=
    find?_stageB_none_of_not_mem_ab fun sp hsp =>
      qualified_ne_of_ne_ab fun heq => hUnb (heq ▸ hSBInBound sp hsp)
  have hfind := find?_unbound_eq_some_ab hNdOrig hf hUnb
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS, hVCNone, hSBNone, hfind,
      hlen, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  | some spec =>
    have hF13 : qualified f.name ≠ qualified spec.fnName :=
      qualified_ne_of_ne_ab fun heq => hUnb (heq ▸ hF13InBound spec rfl)
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS,
      beq_eq_false_iff_ne.mpr hF13, hVCNone, hSBNone, hfind,
      hlen, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem virtualOrigWorldAB_hasFn_unbound (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames)
    (hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundNames)
    {f : Fn} (hf : f ∈ lpOrig.program.functions) (hUnb : f.name ∉ boundNames) :
    WorldHasFn (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs)
      (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body) := by
  intro args ts locs expr hprep
  have hTS := qualified_ne_of_ne_ab (hNoTS f hf)
  have hVCNone : (vCodecFns (F := F) d).find? (fun e => qualified f.name == e.1) = none :=
    find?_vCodecFns_none_of_not_mem_ab (not_mem_vCodecLocalNames_to_ne_ab (hNoVC f hf))
  have hSBNone : stageBSpecs.find? (fun sp => qualified f.name == qualified sp.fnName) = none :=
    find?_stageB_none_of_not_mem_ab fun sp hsp =>
      qualified_ne_of_ne_ab fun heq => hUnb (heq ▸ hSBInBound sp hsp)
  have hfind := find?_unbound_eq_some_ab hNdOrig hf hUnb
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS, hVCNone, hSBNone, hfind,
      Bool.false_eq_true, ↓reduceIte] at hprep
    split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, by simp [beq_iff_eq.mp hlen], rfl, rfl⟩
    · cases hprep
  | some spec =>
    have hF13 : qualified f.name ≠ qualified spec.fnName :=
      qualified_ne_of_ne_ab fun heq => hUnb (heq ▸ hF13InBound spec rfl)
    simp only [virtualOrigWorldAB, beq_eq_false_iff_ne.mpr hTS,
      beq_eq_false_iff_ne.mpr hF13, hVCNone, hSBNone, hfind,
      Bool.false_eq_true, ↓reduceIte] at hprep
    split at hprep
    · next hlen =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep; obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, by simp [beq_iff_eq.mp hlen], rfl, rfl⟩
    · cases hprep

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_other (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec)
    {nm : String}
    (hNotExcl : isExcludedVirtualProgNameAB lpOrig d boundNames f13Spec? stageBSpecs nm = false)
    (args : List (SourceValue F)) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare nm args =
    wOpt.prepare nm args := by
  unfold isExcludedVirtualProgNameAB StreamElimBridge.isExcludedVirtualProgName at hNotExcl
  simp only [Bool.or_eq_false_iff] at hNotExcl
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hVC⟩, hSB⟩ := hNotExcl
  have hVCNone : (vCodecFns (F := F) d).find? (fun e => nm == e.1) = none :=
    find?_vCodecFns_none_of_not_mem_ab fun sfx hsfx heq => by
      have ha : (vCodecSuffixes.any fun s => nm == vCodecQual d s) = true :=
        List.any_eq_true.mpr ⟨sfx, hsfx, beq_iff_eq.mpr heq⟩
      rw [ha] at hVC; cases hVC
  have hSBNone : stageBSpecs.find? (fun sp => nm == qualified sp.fnName) = none :=
    find?_stageB_none_of_not_mem_ab fun sp hsp heq => by
      have ha : (stageBSpecs.any fun s => nm == qualified s.fnName) = true :=
        List.any_eq_true.mpr ⟨sp, hsp, beq_iff_eq.mpr heq⟩
      rw [ha] at hSB; cases hSB
  have hfind : lpOrig.program.functions.find?
      (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = none := by
    cases hf : lpOrig.program.functions.find?
        (fun f => !boundNames.contains f.name && (nm == qualified f.name)) with
    | none => rfl
    | some f =>
      have ha : lpOrig.program.functions.any
          (fun f => !boundNames.contains f.name && (nm == qualified f.name)) = true :=
        List.any_eq_true.mpr ⟨f, List.mem_of_find?_eq_some hf,
          List.find?_some (p := fun (g : Fn) => !boundNames.contains g.name && (nm == qualified g.name)) hf⟩
      rw [ha] at h3; cases h3
  cases f13Spec? with
  | none =>
    simp only [virtualOrigWorldAB, h1, hVCNone, hSBNone, hfind, Bool.false_eq_true, ↓reduceIte]
  | some spec =>
    simp only [virtualOrigWorldAB, h1, h2, hVCNone, hSBNone, hfind, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem isExcludedVirtualProgNameAB_nonProg (lpOrig : LoweredProgram) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) {nm : String}
    (hnp : InlineFuseProof.isProgQName nm = false) :
    isExcludedVirtualProgNameAB lpOrig d boundNames f13Spec? stageBSpecs nm = false := by
  have hneQ : ∀ s : String, (nm == qualified s) = false := fun s =>
    beq_eq_false_iff_ne.mpr fun heq => by
      subst heq; rw [InlineFuseProof.isProgQName_qualified] at hnp; cases hnp
  unfold isExcludedVirtualProgNameAB
  rw [StreamElimBridge.isExcludedVirtualProgName_nonProg lpOrig d boundNames f13Spec? hnp]
  have hVC : (vCodecSuffixes.any fun sfx => nm == vCodecQual d sfx) = false := by
    cases ha : vCodecSuffixes.any (fun sfx => nm == vCodecQual d sfx) with
    | false => rfl
    | true =>
      obtain ⟨sfx, _, hc⟩ := List.any_eq_true.mp ha
      rw [vCodecQual, hneQ] at hc; cases hc
  have hSB : (stageBSpecs.any fun sp => nm == qualified sp.fnName) = false := by
    cases ha : stageBSpecs.any (fun sp => nm == qualified sp.fnName) with
    | false => rfl
    | true =>
      obtain ⟨sp, _, hc⟩ := List.any_eq_true.mp ha
      rw [hneQ] at hc; cases hc
  simp [hVC, hSB]

omit [DecidableEq F] in
theorem virtualOrigWorldAB_prepare_nonProg (wOpt : World F) (lpOrig : LoweredProgram)
    (d : DataByteListDesc) (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) {nm : String}
    (hnp : InlineFuseProof.isProgQName nm = false) (args : List (SourceValue F)) :
    (virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs).prepare nm args =
    wOpt.prepare nm args :=
  virtualOrigWorldAB_prepare_other wOpt lpOrig d boundNames f13Spec? stageBSpecs
    (isExcludedVirtualProgNameAB_nonProg lpOrig d boundNames f13Spec? stageBSpecs hnp) args

/-! ### 4.3 Subworld Closure, `BigLoweredWorld`, `WorldRelAgreeOn`, & Stage B Library Transports -/

end StageBWorldTransports

section SubworldAuxAB

variable {F : Type}

mutual

private theorem exprCallsInSub_map_ab {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (e : Aiur.Generic.Expr α), exprCallsInSub subNames (e.map f) = exprCallsInSub subNames e
  | .literal _ | .var _ | .global _ _ => by simp [Aiur.Generic.Expr.map, exprCallsInSub]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map_ab subNames f xs]
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map_ab subNames f v]
  | .letValue _ v b => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map_ab subNames f v,
      exprCallsInSub_map_ab subNames f b]
  | .binary _ l r => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map_ab subNames f l,
      exprCallsInSub_map_ab subNames f r]
  | .call _ _ xs => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprListCallsInSub_map_ab subNames f xs]
  | .matchValue s arms => by
    simp [Aiur.Generic.Expr.map, exprCallsInSub, exprCallsInSub_map_ab subNames f s,
      exprArmsCallsInSub_map_ab subNames f arms]

private theorem exprListCallsInSub_map_ab {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (xs : List (Aiur.Generic.Expr α)),
      exprListCallsInSub subNames (xs.map (Aiur.Generic.Expr.map f)) =
      exprListCallsInSub subNames xs
  | [] => rfl
  | x :: xs => by
    simp [exprListCallsInSub, exprCallsInSub_map_ab subNames f x,
      exprListCallsInSub_map_ab subNames f xs]

private theorem exprArmsCallsInSub_map_ab {α β : Type} (subNames : List String) (f : α → β) :
    ∀ (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      exprArmsCallsInSub subNames (arms.map fun (p, b) => (p.map f, b.map f)) =
      exprArmsCallsInSub subNames arms
  | [] => rfl
  | (_, b) :: rest => by
    simp [exprArmsCallsInSub, exprCallsInSub_map_ab subNames f b,
      exprArmsCallsInSub_map_ab subNames f rest]

end

mutual

private theorem exprCallsInSub_to_exprPredClosed_ab {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      ExprPredClosed (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsInSub_to_exprPredClosed_ab h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprPredClosed_ab (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed_ab h.1, exprCallsInSub_to_exprPredClosed_ab h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed_ab h.1, exprCallsInSub_to_exprPredClosed_ab h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprPredClosed_ab h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed_ab h.1, exprArmsCallsInSub_to_exprPredClosed_ab h.2⟩

private theorem exprListCallsInSub_to_exprPredClosed_ab {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      ExprPredClosedList (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed_ab h.1, exprListCallsInSub_to_exprPredClosed_ab h.2⟩

private theorem exprArmsCallsInSub_to_exprPredClosed_ab {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      ExprPredClosedArms (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprPredClosed_ab h.1, exprArmsCallsInSub_to_exprPredClosed_ab h.2⟩

end

mutual

private theorem exprCallsInSub_to_exprCallsSatisfy_ab {subNames : List String} :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsInSub subNames e = true →
      InlineFuseDriverBridge.exprCallsSatisfy (subworldPred subNames) [] e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h =>
    exprListCallsInSub_to_exprCallsSatisfy_ab h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsInSub_to_exprCallsSatisfy_ab (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy_ab h.1, exprCallsInSub_to_exprCallsSatisfy_ab h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy_ab h.1, exprCallsInSub_to_exprCallsSatisfy_ab h.2⟩
  | .call nm targs _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    refine ⟨?_, exprListCallsInSub_to_exprCallsSatisfy_ab h.2⟩
    rcases Bool.or_eq_true _ _ |>.mp h.1 with hnp | hsub
    · left
      exact InlineFuseDriverBridge.isProgQName_instanceName_false [] targs
        (by simpa [Bool.not_eq_true'] using hnp)
    · right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsub
      rcases hsub.1 with rfl | rfl
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
      · simpa [instanceName, Aiur.Generic.Instance.symbol] using hsub.2
  | .matchValue _ _, h => by
    simp only [exprCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy_ab h.1, exprArmsCallsInSub_to_exprCallsSatisfy_ab h.2⟩

private theorem exprListCallsInSub_to_exprCallsSatisfy_ab {subNames : List String} :
    ∀ {xs : List (Aiur.Generic.Expr F)}, exprListCallsInSub subNames xs = true →
      InlineFuseDriverBridge.exprListCallsSatisfy (subworldPred subNames) [] xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy_ab h.1, exprListCallsInSub_to_exprCallsSatisfy_ab h.2⟩

private theorem exprArmsCallsInSub_to_exprCallsSatisfy_ab {subNames : List String} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsInSub subNames arms = true →
      InlineFuseDriverBridge.exprArmsCallsSatisfy (subworldPred subNames) [] arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsInSub, Bool.and_eq_true] at h
    exact ⟨exprCallsInSub_to_exprCallsSatisfy_ab h.1, exprArmsCallsInSub_to_exprCallsSatisfy_ab h.2⟩

end

mutual

private theorem exprCallsSatisfy_to_exprPredClosed_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e → ExprPredClosed Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h =>
    exprListCallsSatisfy_to_exprPredClosed_ab himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_to_exprPredClosed_ab himp (e := v) h
  | .letValue _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed_ab himp h.1, exprCallsSatisfy_to_exprPredClosed_ab himp h.2⟩
  | .binary _ _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed_ab himp h.1, exprCallsSatisfy_to_exprPredClosed_ab himp h.2⟩
  | .call _ _ _, h => ⟨himp _ h.1, exprListCallsSatisfy_to_exprPredClosed_ab himp h.2⟩
  | .matchValue _ _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed_ab himp h.1, exprArmsCallsSatisfy_to_exprPredClosed_ab himp h.2⟩

private theorem exprListCallsSatisfy_to_exprPredClosed_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs → ExprPredClosedList Q types xs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed_ab himp h.1,
      exprListCallsSatisfy_to_exprPredClosed_ab himp h.2⟩

private theorem exprArmsCallsSatisfy_to_exprPredClosed_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms → ExprPredClosedArms Q types arms
  | [], _ => trivial
  | (_, _) :: _, h =>
    ⟨exprCallsSatisfy_to_exprPredClosed_ab himp h.1,
      exprArmsCallsSatisfy_to_exprPredClosed_ab himp h.2⟩

end

mutual

private theorem exprCallsSatisfy_mono_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {e : Aiur.Generic.Expr F},
      InlineFuseDriverBridge.exprCallsSatisfy P types e →
      InlineFuseDriverBridge.exprCallsSatisfy Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsSatisfy_mono_ab himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_mono_ab himp (e := v) h
  | .letValue _ _ _, h => ⟨exprCallsSatisfy_mono_ab himp h.1, exprCallsSatisfy_mono_ab himp h.2⟩
  | .binary _ _ _, h => ⟨exprCallsSatisfy_mono_ab himp h.1, exprCallsSatisfy_mono_ab himp h.2⟩
  | .call _ _ _, h => ⟨himp _ h.1, exprListCallsSatisfy_mono_ab himp h.2⟩
  | .matchValue _ _, h => ⟨exprCallsSatisfy_mono_ab himp h.1, exprArmsCallsSatisfy_mono_ab himp h.2⟩

private theorem exprListCallsSatisfy_mono_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprListCallsSatisfy P types xs →
      InlineFuseDriverBridge.exprListCallsSatisfy Q types xs
  | [], _ => trivial
  | _ :: _, h => ⟨exprCallsSatisfy_mono_ab himp h.1, exprListCallsSatisfy_mono_ab himp h.2⟩

private theorem exprArmsCallsSatisfy_mono_ab {P Q : String → Prop}
    (himp : ∀ x, P x → Q x) {types : Types} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      InlineFuseDriverBridge.exprArmsCallsSatisfy P types arms →
      InlineFuseDriverBridge.exprArmsCallsSatisfy Q types arms
  | [], _ => trivial
  | (_, _) :: _, h => ⟨exprCallsSatisfy_mono_ab himp h.1, exprArmsCallsSatisfy_mono_ab himp h.2⟩

end

end SubworldAuxAB

section StageBWorldTransports2

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] in
private theorem stripProgAndSkipWorld_body_noProgCalls_ab {skip : List String}
    {s : Generic.Source F}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
      .ok (ts, locs, body)) :
    InlineFuseDriverBridge.exprCallsSatisfy (fun x => InlineFuseProof.isProgQName x = false) ts body := by
  simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprep
    cases hlm : Aiur.lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok c =>
      rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
  | some key =>
    rw [hof] at hprep; dsimp only at hprep
    cases hpf : InlineFuseProof.isProgQName key.name with
    | true => simp only [hpf, Bool.true_or, ↓reduceIte] at hprep; cases hprep
    | false =>
      cases hsf0 : skip.contains key.name with
      | true => simp only [hsf0, Bool.or_true, ↓reduceIte] at hprep; cases hprep
      | false =>
        simp only [hpf, hsf0, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        simp only [Source.world, sourceWorld] at hprep
        cases hsf : s.program.sourceFunction? m with
        | none =>
          rw [hsf] at hprep
          simp only [bind, Except.bind, pure, Except.pure] at hprep
          cases hlm : Aiur.lookupMap s.tables m a with
          | error _ => rw [hlm] at hprep; cases hprep
          | ok c =>
            rw [hlm] at hprep; simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
        | some sf =>
          rw [hsf] at hprep
          simp only [SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, rfl, rfl⟩ := hprep
            obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ :=
              InlineFuseDriverBridge.sourceFunction?_eq_some hsf
            rw [hof] at hof'; cases hof'; subst hsfEq
            have hmem := List.mem_of_find?_eq_some hfn
            have hname : sfn.name = key.name := by simpa using List.find?_some hfn
            have hall := List.all_eq_true.mp hlib sfn hmem
            rw [hname, hpf, hsf0] at hall
            simp only [Bool.false_or] at hall
            exact InlineFuseDriverBridge.exprCallsSatisfy_of_bool
              (fun _ cts hcb => by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
                exact InlineFuseDriverBridge.isProgQName_instanceName_false tenv cts hcb.1)
              hall
          · cases hprep

omit [DecidableEq F] in
private theorem unfusedWorldExcept_prepare_nonProg_sub_ab {skip : List String} {w : World F}
    {fnsRun : List Fn} {nm : String} {args : List (SourceValue F)} {res : _}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (hprep : (InlineFuseDriverBridge.unfusedWorldExcept skip w fnsRun).prepare nm args = .ok res) :
    w.prepare nm args = .ok res := by
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args] at hprep
  simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => rw [hof] at hprep; exact hprep
  | some key =>
    rw [hof] at hprep; dsimp only at hprep
    cases hb : InlineFuseProof.isProgQName key.name || skip.contains key.name with
    | true => rw [hb] at hprep; simp at hprep
    | false => rw [hb] at hprep; simpa using hprep

omit [Field F] [DecidableEq F] in
private theorem wellFormed_eq_of_heapValRel_ab {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} :
    ∀ {v1 v2 : SourceValue F}, HeapValRel h1 h2 v1 v2 →
      Generic.wellFormed enums v1 = Generic.wellFormed enums v2
  | _, _, .field _ => rfl
  | _, _, .ptr _ _ _ _ _ => by simp [Generic.wellFormed]
  | _, _, .tuple items => by
    simp only [Generic.wellFormed]
    have go : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b →
          Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    exact go items (fun _ _ _ h => wellFormed_eq_of_heapValRel_ab h)
  | _, _, .construct items => by
    simp only [Generic.wellFormed]
    have hty : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys → xs.map Value.type = ys.map Value.type := by
      intro xs ys hfl
      induction hfl with
      | nil => rfl
      | cons hd _ ihr => simp [hd.type_eq, ihr]
    have hwf : ∀ {xs ys : List (SourceValue F)},
        List.Forall₂ (HeapValRel h1 h2) xs ys →
        (∀ a ∈ xs, ∀ b, HeapValRel h1 h2 a b →
          Generic.wellFormed enums a = Generic.wellFormed enums b) →
        (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
      intro xs ys hfl ih
      induction hfl with
      | nil => rfl
      | cons hd _ ihr =>
        simp only [List.map_cons, List.all_cons, id_eq]
        rw [ih _ List.mem_cons_self _ hd, ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
    cases enums _ >>= fun d => d.constructors.find? _ with
    | none => rfl
    | some c =>
      simp only [hty items, hwf items (fun _ _ _ h => wellFormed_eq_of_heapValRel_ab h)]

omit [Field F] [DecidableEq F] in
private theorem pointerFree_of_toConstant?_some_ab :
    ∀ {v : SourceValue F} {c : Constant F}, v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ∀ {ds : List (Constant F)}, ys.mapM Value.toConstant? = some ds →
            (ys.map Value.pointerFree).all id = true := by
        intro ys ih ds hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_ab hd) hmapM
  | .construct _ _ xs, _, h => by
    simp only [Value.toConstant?] at h
    cases hmapM : xs.mapM Value.toConstant? with
    | none => rw [hmapM] at h; cases h
    | some cs =>
      simp only [Value.pointerFree]
      have go : ∀ {ys : List (SourceValue F)},
          (∀ y ∈ ys, ∀ d, y.toConstant? = some d → y.pointerFree = true) →
          ∀ {ds : List (Constant F)}, ys.mapM Value.toConstant? = some ds →
            (ys.map Value.pointerFree).all id = true := by
        intro ys ih ds hm
        induction ys generalizing ds with
        | nil => rfl
        | cons y rest ihr =>
          simp only [List.mapM_cons, bind, Option.bind, pure] at hm
          cases h1 : y.toConstant? with
          | none => rw [h1] at hm; cases hm
          | some d1 =>
            rw [h1] at hm; dsimp only at hm
            cases h2 : rest.mapM Value.toConstant? with
            | none => rw [h2] at hm; cases hm
            | some ds' =>
              rw [h2] at hm; simp only [Option.some.injEq] at hm; subst hm
              simp [ih y List.mem_cons_self d1 h1, ihr (fun z hz => ih z (List.mem_cons_of_mem _ hz)) h2]
      exact go (fun y hy _ hd =>
        have _ := List.sizeOf_lt_of_mem hy
        pointerFree_of_toConstant?_some_ab hd) hmapM
termination_by v _ _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem envRel_zip_ab {h1 h2 : Heap F} :
    ∀ {ps : List String} {xs ys : List (SourceValue F)},
      List.Forall₂ (HeapValRel h1 h2) xs ys →
      EnvRel h1 h2 (ps.zip xs) (ps.zip ys)
  | [], _, _, _ => .nil
  | _ :: _, [], [], .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hd tl => .cons ⟨rfl, hd⟩ (envRel_zip_ab tl)

omit [Field F] [DecidableEq F] in
private theorem map_type_eq_of_heapValRel_list_ab {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    xs.map Value.type = ys.map Value.type := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [hd.type_eq, ih]

omit [Field F] [DecidableEq F] in
private theorem map_wellFormed_eq_of_heapValRel_list_ab {h1 h2 : Heap F}
    (enum? : String → Option Aiur.EnumDecl)
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    (xs.map (Generic.wellFormed enum?)).all id =
    (ys.map (Generic.wellFormed enum?)).all id := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    rw [wellFormed_eq_of_heapValRel_ab hd, ih]

omit [Field F] [DecidableEq F] in
private theorem eq_of_heapValRel_list_pointerFree_ab {h1 h2 : Heap F}
    {xs ys : List (SourceValue F)} (h : List.Forall₂ (HeapValRel h1 h2) xs ys)
    (hpf : (xs.map Value.pointerFree).all id = true) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hpf
    rw [hd.eq_of_pointerFree hpf.1, ih hpf.2]

/-- Exact-depth equality transport (`virtualOrigWorldAB` → `wOpt`) on the shared call-closed
subworld `subworldPred subNames` (all non-`Prog` library functions + all non-special bound fns). -/
theorem evalFnN_virtualOrigWorldAB_to_wOpt {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hPred : subworldPred subNames nm)
    (ev : EvalFnN (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs) depth nm args h r h') :
    EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) depth nm args h r h' := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  simp only [checkProgSubClosedAB, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorldAB_prepare_nonProg wOpt lpOrig d boundNames f13Spec? stageBSpecs hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorldAB_prepare_other wOpt lpOrig d boundNames f13Spec? stageBSpecs hne a
  refine InlineFuseDriverBridge.evalFnN_transfer_closed (P := subworldPred subNames)
    (sameAuxWorld_virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs)
    (fun m a res hm hp => by rwa [hPrepEq m a hm] at hp)
    (fun m a ts locs body hm hp => ?_) hPred ev
  rw [hPrepEq m a hm] at hp
  cases hnp : InlineFuseProof.isProgQName m with
  | false =>
    dsimp only [wOpt] at hp
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp a] at hp
    exact exprCallsSatisfy_mono_ab (fun x hx => Or.inl hx)
      (stripProgAndSkipWorld_body_noProgCalls_ab hlib hp)
  | true =>
    have hsub : subNames.contains m = true := by
      rcases hm with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hp
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hp
    cases hf : fnsRun.find? (fun f => qualified f.name == m) with
    | some f =>
      rw [hf] at hp; dsimp only at hp
      split at hp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = m := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map_ab] using hSubF
        exact exprCallsInSub_to_exprCallsSatisfy_ab hMap
      · cases hp
    | none =>
      rw [hf] at hp
      have hbad : (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world).prepare m a =
          .error (.unboundVariable m) := by
        have hnd : m.toList.head? ≠ some '$' := by
          intro hhd
          unfold InlineFuseProof.isProgQName at hnp
          cases hl : m.toList with
          | nil => rw [hl] at hhd; cases hhd
          | cons c cs =>
            rw [hl] at hhd hnp
            simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            simp [List.take] at hnp
        have hof : (Instance.ofSymbol m).toOption = some ⟨m, []⟩ := by
          cases hl : m.toList with
          | nil => simp [Instance.ofSymbol, hl, Except.toOption]
          | cons c cs =>
            rw [hl] at hnd
            have hc : c ≠ '$' := by simpa using hnd
            simp [Instance.ofSymbol, hl, hc, Except.toOption]
        simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp]
      rw [hbad] at hp; cases hp

/-- Exact-depth transport of non-`"Prog::"` calls from `virtualOrigWorldAB` back to `s.world`. -/
theorem evalFnN_virtualOrigWorldAB_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    {depth : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFnN (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs) depth nm args h r h') :
    EvalFnN s.world depth nm args h r h' :=
  InlineFuseDriverBridge.evalFnN_unfusedWorldExcept_to_source hlib fnsRun hnp
    (evalFnN_virtualOrigWorldAB_to_wOpt hlib hSubClosed (Or.inl hnp) ev)

theorem evalFn_virtualOrigWorldAB_nonProg_to_source {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnp : InlineFuseProof.isProgQName nm = false)
    (ev : EvalFn (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  obtain ⟨k, evN⟩ := EvalFnN.ofEvalFn ev
  exact (evalFnN_virtualOrigWorldAB_nonProg_to_source hlib hSubClosed hnp evN).toEvalFn

/-- Discharge `BigLoweredWorld` for `virtualOrigWorldAB` directly from computable checks. -/
theorem bigLoweredWorld_virtualOrigWorldAB (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Fn}
    {d : DataByteListDesc} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (htier : InlineFuseDriverBridge.checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d)
    (hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false)
    (hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundFids.map funName)
    (hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundFids.map funName)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d (boundFids.map funName) f13Spec? stageBSpecs subNames = true) :
    BigLoweredWorld P cert sched lpOrig plan
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
      boundFids := by
  have htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorldAB_nonProg_to_source hlib hSubClosed hnp ev
  refine ⟨hlow, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    apply InlineFuseDriverBridge.byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact TypedGadgets.byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply InlineFuseDriverBridge.u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact Gadgets.U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply InlineFuseDriverBridge.u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [InlineFuseDriverBridge.checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2
  · intro hne
    apply BigNatChainBridge.kernelPrimContracts_transfer htr
    exact KernelPrimSpec.KernelPrimContracts.ofCheck fc.toFieldCompatible (hKp hne)
  · intro g hg hUnb
    have hNotIn : g.name ∉ boundFids.map funName := by
      intro hm
      obtain ⟨fid, hfid, heq⟩ := List.mem_map.mp hm
      exact (hUnb fid hfid).1 heq.symm
    exact virtualOrigWorldAB_hasFn_unbound _ lpOrig d (boundFids.map funName) f13Spec? stageBSpecs
      hNdOrig hNoTS hNoVC hF13InBound hSBInBound hg hNotIn

/-- Direct `BigLoweredWorld` constructor on `virtualOrigWorldAB` from
`checkStreamElimStageABBridge = true`. -/
theorem bigLoweredWorld_virtualOrigWorldAB_of_check (fc : FieldCompatible64 F)
    {skip : List String} {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Fn}
    {d : DataByteListDesc} {closed extSet subNames : List String}
    {retCert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (htier : InlineFuseDriverBridge.checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hBridgeChk : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      (boundFids.map funName) closed extSet subNames retCert f13Spec? stageBSpecs = true) :
    BigLoweredWorld P cert sched lpOrig plan
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
      boundFids := by
  unfold checkStreamElimStageABBridge at hBridgeChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hBridgeChk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hNdOrig⟩, _⟩, _⟩, hOrigNames⟩, _⟩, _⟩, _⟩, _⟩,
    hSubClosed⟩, _⟩, hF13Chk⟩, hSBChk⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hBridgeChk
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := by
    intro f hf
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact h.1
  have hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false := by
    intro f hf
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.2
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundFids.map funName := by
    intro spec hsp
    rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true] at hF13Chk
    have h1 := hF13Chk.1
    unfold checkF13StageA at h1
    simp only [Bool.and_eq_true] at h1
    exact List.contains_iff_mem.mp h1.1.1.1.1.1.1.1
  have hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundFids.map funName := by
    intro sp hsp
    have h := List.all_eq_true.mp hSBChk sp hsp
    unfold checkStageBSpec at h
    simp only [Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1.1.1.1.1
  exact bigLoweredWorld_virtualOrigWorldAB fc hlow htier hKp hlib hNdOrig hNoTS hNoVC
    hF13InBound hSBInBound hSubClosed

theorem blake3LibraryWorld_virtualOrigWorldAB {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    Blake3Spec.Blake3LibraryWorld
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) :=
  blake3LibraryWorld_transfer
    ((sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun))
    (fun _ _ _ hnp hp => by
      rw [virtualOrigWorldAB_prepare_nonProg _ lpOrig d boundNames f13Spec? stageBSpecs hnp] at hp
      exact unfusedWorldExcept_prepare_nonProg_sub_ab hnp hp)
    (fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorldAB_nonProg_to_source hlib hSubClosed hnp ev)
    hb3

theorem u8FromFieldSpec_virtualOrigWorldAB {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hSkipU8 : skip.contains "UInt8::from_field" = false)
    (hU8Map : checkU8FromFieldMap s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    (hb3 : Blake3Spec.Blake3LibraryWorld s.world) :
    U8FromFieldSpec
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) := by
  refine U8FromFieldSpec.of_prepare_and_lib (u8FromFieldSpec_of_check hU8Map hb3) (fun b => ?_)
    (blake3LibraryWorld_virtualOrigWorldAB hlib hSubClosed hb3)
  rw [virtualOrigWorldAB_prepare_nonProg _ lpOrig d boundNames f13Spec? stageBSpecs (by decide),
      ← InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fnsRun (by decide),
      InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
        skip s.world (by decide) hSkipU8]

/-- Construct `WorldRelAgreeOn wOpt virtualOrigWorldAB (subworldPred subNames)`. -/
theorem worldRelAgreeOn_wOpt_virtualOrigWorldAB {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true) :
    WorldRelAgreeOn
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (subworldPred subNames) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  simp only [checkProgSubClosedAB, Bool.and_eq_true] at hSubClosed
  obtain ⟨hNotExclAll, hFnsSub⟩ := hSubClosed
  have hPrepEq : ∀ m a, subworldPred subNames m → wOrig.prepare m a = wOpt.prepare m a := by
    intro m a hm
    rcases hm with hnp | hsub
    · exact virtualOrigWorldAB_prepare_nonProg wOpt lpOrig d boundNames f13Spec? stageBSpecs hnp a
    · have hne := List.all_eq_true.mp hNotExclAll m (List.contains_iff_mem.mp hsub)
      simp only [Bool.not_eq_true'] at hne
      exact virtualOrigWorldAB_prepare_other wOpt lpOrig d boundNames f13Spec? stageBSpecs hne a
  refine ⟨fun _ _ h => h, fun _ _ _ h => h, Nat.le_refl _, ?_⟩
  intro nm h1 h2 args1 args2 types locals1 body hPred hArgs hprep1
  rw [hPrepEq nm args2 hPred]
  cases hnp : InlineFuseProof.isProgQName nm with
  | false =>
    dsimp only [wOpt] at hprep1 ⊢
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args1] at hprep1
    rw [InlineFuseDriverBridge.unfusedWorldExcept,
        InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args2]
    have hClosed : ExprPredClosed (subworldPred subNames) types body :=
      exprCallsSatisfy_to_exprPredClosed_ab (fun x hx => Or.inl hx)
        (stripProgAndSkipWorld_body_noProgCalls_ab hlib hprep1)
    refine ⟨hClosed, ?_⟩
    simp only [InlineFuseDriverBridge.stripProgAndSkipWorld] at hprep1 ⊢
    have hSrcRel : ∀ {hprepS : s.world.prepare nm args1 = .ok (types, locals1, body)},
        ∃ locals2, EnvRel h1 h2 locals1 locals2 ∧
          s.world.prepare nm args2 = .ok (types, locals2, body) := by
      intro hprepS
      cases hsf : s.program.sourceFunction? nm with
      | some sfn =>
        simp only [Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprepS ⊢
        split at hprepS
        · next hcond =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          have hTypesEq : args1.map Value.type = args2.map Value.type :=
            map_type_eq_of_heapValRel_list_ab hArgs
          have hWfEq : (args1.map (Generic.wellFormed s.program.enum?)).all id =
              (args2.map (Generic.wellFormed s.program.enum?)).all id :=
            map_wellFormed_eq_of_heapValRel_list_ab s.program.enum? hArgs
          have hcond2 : sfn.params.map Prod.snd = args2.map Value.type ∧
              (args2.map (Generic.wellFormed s.program.enum?)).all id = true :=
            ⟨hcond.1.trans hTypesEq, hWfEq ▸ hcond.2⟩
          simp only [hcond2]
          exact ⟨(sfn.params.map Prod.fst).zip args2, envRel_zip_ab hArgs, rfl⟩
        · cases hprepS
      | none =>
        simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hprepS ⊢
        cases hlm : Aiur.lookupMap s.tables nm args1 with
        | error _ => rw [hlm] at hprepS; cases hprepS
        | ok c =>
          rw [hlm] at hprepS
          simp only [Except.ok.injEq, Prod.mk.injEq] at hprepS
          obtain ⟨rfl, rfl, rfl⟩ := hprepS
          obtain ⟨_, key, _, _, _, hConst, _, _⟩ := Aiur.lookupMap_spec hlm
          have hPfAll : (Value.tuple args1).pointerFree = true :=
            pointerFree_of_toConstant?_some_ab hConst
          simp only [Value.pointerFree] at hPfAll
          have hEqArgs : args1 = args2 :=
            eq_of_heapValRel_list_pointerFree_ab hArgs hPfAll
          rw [← hEqArgs, hlm]
          exact ⟨[], .nil, rfl⟩
    cases hof : (Instance.ofSymbol nm).toOption with
    | none =>
      rw [hof] at hprep1; exact hSrcRel (hprepS := hprep1)
    | some key =>
      rw [hof] at hprep1; dsimp only at hprep1 ⊢
      cases hbad : InlineFuseProof.isProgQName key.name || skip.contains key.name with
      | true => rw [hbad] at hprep1; simp at hprep1
      | false =>
        rw [hbad] at hprep1; simp only [Bool.false_eq_true, ↓reduceIte] at hprep1 ⊢
        exact hSrcRel (hprepS := hprep1)
  | true =>
    have hsub : subNames.contains nm = true := by
      rcases hPred with h1 | h2
      · rw [hnp] at h1; cases h1
      · exact h2
    dsimp only [wOpt] at hprep1 ⊢
    simp only [InlineFuseDriverBridge.unfusedWorldExcept, InlineFuseProof.overlayWorld] at hprep1 ⊢
    cases hf : fnsRun.find? (fun f => qualified f.name == nm) with
    | some f =>
      rw [hf] at hprep1; dsimp only at hprep1 ⊢
      split at hprep1
      · next hlen =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hprep1
        obtain ⟨rfl, rfl, rfl⟩ := hprep1
        have hfMem : f ∈ fnsRun := List.mem_of_find?_eq_some hf
        have hqEq : qualified f.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hf)
        have hSubF := List.all_eq_true.mp hFnsSub f hfMem
        rw [hqEq, hsub] at hSubF
        simp only [Bool.not_true, Bool.false_or] at hSubF
        have hMap : exprCallsInSub subNames (qualifyExprF F f.body) = true := by
          simpa [qualifyExprF, exprCallsInSub_map_ab] using hSubF
        have hlen2 : (args2.length == f.params.length) = true := by
          rw [← hArgs.length_eq]; exact hlen
        refine ⟨exprCallsInSub_to_exprPredClosed_ab hMap, (f.params.map Prod.fst).zip args2,
          envRel_zip_ab hArgs, by simp [hlen2]⟩
      · cases hprep1
    | none =>
      rw [hf] at hprep1
      have hnd : nm.toList.head? ≠ some '$' := by
        intro hhd
        unfold InlineFuseProof.isProgQName at hnp
        cases hl : nm.toList with
        | nil => rw [hl] at hhd; cases hhd
        | cons c cs =>
          rw [hl] at hhd hnp
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          simp [List.take] at hnp
      have hof : (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
        cases hl : nm.toList with
        | nil => simp [Instance.ofSymbol, hl, Except.toOption]
        | cons c cs =>
          rw [hl] at hnd
          have hc : c ≠ '$' := by simpa using hnd
          simp [Instance.ofSymbol, hl, hc, Except.toOption]
      simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp] at hprep1

/-! ### 4.4 Stage B Library Worlds & Contracts on `wOpt` and `virtualOrigWorldAB` -/

omit [Field F] [DecidableEq F] in
private theorem isProgQName_false_of_prefix_ab {nm : String}
    (h : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
      strHasPrefix "IxCodec::" nm = true) :
    InlineFuseProof.isProgQName nm = false := by
  have aux : ∀ pfx : String, InlineFuseProof.isProgQName pfx = false → pfx.toList.length ≥ 6 →
      strHasPrefix pfx nm = true → InlineFuseProof.isProgQName nm = false := by
    intro pfx hnp hlen hpre
    unfold strHasPrefix at hpre
    have htake : nm.toList.take pfx.toList.length = pfx.toList := beq_iff_eq.mp hpre
    have h6 : nm.toList.take 6 = pfx.toList.take 6 := by
      rw [← htake, List.take_take, Nat.min_eq_left hlen]
    unfold InlineFuseProof.isProgQName at hnp ⊢
    rw [h6]; exact hnp
  rcases h with h1 | h2 | h3
  · exact aux "UInt8::" (by decide) (by decide) h1
  · exact aux "BytesPrim::" (by decide) (by decide) h2
  · exact aux "IxCodec::" (by decide) (by decide) h3

omit [Field F] [DecidableEq F] in
private theorem noDollar_of_prefix_ab {nm : String}
    (h : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
      strHasPrefix "IxCodec::" nm = true) :
    nm.toList.head? ≠ some '$' := by
  have aux : ∀ pfx : String, pfx.toList.head? ≠ some '$' → pfx.toList ≠ [] →
      strHasPrefix pfx nm = true → nm.toList.head? ≠ some '$' := by
    intro pfx hne hnn hpre
    unfold strHasPrefix at hpre
    have htake : nm.toList.take pfx.toList.length = pfx.toList := beq_iff_eq.mp hpre
    cases hp : pfx.toList with
    | nil => exact False.elim (hnn hp)
    | cons c cs =>
      cases hn : nm.toList with
      | nil => rw [hn, hp] at htake; simp at htake
      | cons d ds =>
        rw [hn, hp] at htake
        rw [hp] at hne
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at htake
        rw [htake.1]; exact hne
  rcases h with h1 | h2 | h3
  · exact aux "UInt8::" (by decide) (by decide) h1
  · exact aux "BytesPrim::" (by decide) (by decide) h2
  · exact aux "IxCodec::" (by decide) (by decide) h3

private theorem unfusedWorldExcept_prepare_stageBLib_eq {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hSkip : checkSkipNoStageBLib skip = true)
    {nm : String}
    (hpre : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
      strHasPrefix "IxCodec::" nm = true)
    (args : List (SourceValue F)) :
    (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun).prepare nm args =
    s.world.prepare nm args := by
  have hnp := isProgQName_false_of_prefix_ab hpre
  have hnotSkip := checkSkipNoStageBLib_not_mem hSkip hpre
  have hnd := noDollar_of_prefix_ab hpre
  rw [InlineFuseDriverBridge.unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg _ fnsRun hnp args]
  have hof : (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
    cases hl : nm.toList with
    | nil =>
      rcases hpre with h1 | h2 | h3
      · simp [strHasPrefix, hl] at h1
      · simp [strHasPrefix, hl] at h2
      · simp [strHasPrefix, hl] at h3
    | cons c cs =>
      rw [hl] at hnd
      have hc : c ≠ '$' := by simpa using hnd
      simp [Instance.ofSymbol, hl, hc, Except.toOption]
  have hnotMem : nm ∉ skip := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hnotSkip; cases hnotSkip
  simp [InlineFuseDriverBridge.stripProgAndSkipWorld, hof, hnp, hnotMem]

theorem bytesPrimContracts_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hbp : BytesPrimSpec.BytesPrimContracts s.world) :
    BytesPrimSpec.BytesPrimContracts
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) := by
  have htr : ∀ {nm args h r h'}, InlineFuseProof.isProgQName nm = false →
      EvalFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun hnp ev => InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev
  exact
    { word_to_u8s := fun ev => hbp.word_to_u8s (htr (by decide) ev)
      cons4_u8 := fun htl ev => hbp.cons4_u8 htl (htr (by decide) ev)
      addr_eq := fun ha hb ev => hbp.addr_eq ha hb (htr (by decide) ev)
      digest_words_eq := fun ev => hbp.digest_words_eq (htr (by decide) ev)
      byte_crumbs4 := fun ev => hbp.byte_crumbs4 (htr (by decide) ev)
      digest_to_addr := fun ev => hbp.digest_to_addr (htr (by decide) ev)
      addr_to_digest := fun ha ev => hbp.addr_to_digest ha (htr (by decide) ev)
      prepend_digest := fun htl ev => hbp.prepend_digest htl (htr (by decide) ev)
      digest_to_stream := fun ev => hbp.digest_to_stream (htr (by decide) ev)
      addr_to_stream := fun ha ev => hbp.addr_to_stream ha (htr (by decide) ev)
      take7 := fun hbs ev => hbp.take7 hbs (htr (by decide) ev)
      bytes_eq_8 := fun ha hb ev => hbp.bytes_eq_8 ha hb (htr (by decide) ev)
      u64_to_le := fun ev => hbp.u64_to_le (htr (by decide) ev)
      u64_from_le := fun ev => hbp.u64_from_le (htr (by decide) ev)
      u64_to_stream := fun htl ev => hbp.u64_to_stream htl (htr (by decide) ev)
      u64_from_stream := fun hbs ev => hbp.u64_from_stream hbs (htr (by decide) ev)
      blake3_hash_leaf33 := fun ev => hbp.blake3_hash_leaf33 (htr (by decide) ev)
      blake3_hash_node65 := fun ev => hbp.blake3_hash_node65 (htr (by decide) ev)
      blake3_hash_proj := fun ev => hbp.blake3_hash_proj (htr (by decide) ev) }

theorem codecPrimBaseContracts_transfer {w1 w2 : World F}
    (htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (hb : CodecPrimSpec.CodecPrimBaseContracts w1) :
    CodecPrimSpec.CodecPrimBaseContracts w2 where
  u8_to_field := fun _ _ _ _ ev => hb.u8_to_field _ _ _ _ (htr _ _ _ _ _ (by decide) ev)
  u8_from_field := fun _ _ _ _ ev => hb.u8_from_field _ _ _ _ (htr _ _ _ _ _ (by decide) ev)
  u8_from_fields := fun _ _ _ _ _ ev => hb.u8_from_fields _ _ _ _ _ (htr _ _ _ _ _ (by decide) ev)
  u8_bit_decomposition := fun _ _ _ _ ev =>
    hb.u8_bit_decomposition _ _ _ _ (htr _ _ _ _ _ (by decide) ev)
  u8_raw_add := fun _ _ _ _ _ ev => hb.u8_raw_add _ _ _ _ _ (htr _ _ _ _ _ (by decide) ev)
  u8_raw_lt := fun _ _ _ _ _ ev => hb.u8_raw_lt _ _ _ _ _ (htr _ _ _ _ _ (by decide) ev)

theorem codecPrimWorld_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hcw : CodecPrimSpec.CodecPrimWorld s.world) :
    CodecPrimSpec.CodecPrimWorld
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) where
  base := codecPrimBaseContracts_transfer
    (fun _ _ _ _ _ hnp ev =>
      InlineFuseDriverBridge.evalFn_unfusedWorldExcept_to_source hlib fnsRun hnp ev)
    hcw.base
  hasFn := fun entry hmem args ts locs body hprep => by
    have hnp : InlineFuseProof.isProgQName entry.1 = false := by
      simp only [CodecPrimSpec.expectedCodecPrimFns, CodecPrimSpec.expectedCodecPrimFnsNat,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [InlineFuseProof.isProgQName]; decide)
    exact hcw.hasFn entry hmem args ts locs body (unfusedWorldExcept_prepare_nonProg_sub_ab hnp hprep)

theorem codecPrimContracts_unfusedWorldExcept (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F} {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecPrimSpec.CodecPrimContracts
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) :=
  CodecPrimSpec.CodecPrimContracts.ofWorld fc
    (codecPrimWorld_unfusedWorldExcept hlib (CodecPrimSpec.codecPrimWorld_of_check hchk))

theorem codecPrimBaseContracts_virtualOrigWorldAB {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecPrimSpec.CodecPrimBaseContracts
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) :=
  codecPrimBaseContracts_transfer
    (fun _ _ _ _ _ hnp ev => evalFn_virtualOrigWorldAB_nonProg_to_source hlib hSubClosed hnp ev)
    (CodecPrimSpec.codecPrimWorld_of_check hchk).base

theorem codecHelperHeapFree_wOpt_wOrigAB {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hSkip : checkSkipNoStageBLib skip = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecHelperHeapFree
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) := by
  refine codecHelperHeapFree_of_check
    (sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _).symm
    (fun nm args hpre => unfusedWorldExcept_prepare_stageBLib_eq hSkip
      (hpre.elim Or.inl (Or.inr ∘ Or.inr)) args)
    (fun nm args hpre => by
      have hpre3 : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
          strHasPrefix "IxCodec::" nm = true := hpre.elim Or.inl (Or.inr ∘ Or.inr)
      rw [virtualOrigWorldAB_prepare_nonProg _ lpOrig d boundNames f13Spec? stageBSpecs
        (isProgQName_false_of_prefix_ab hpre3) args]
      exact unfusedWorldExcept_prepare_stageBLib_eq hSkip hpre3 args)
    hchk

theorem codecHelperHeapFree_wOrigAB_wOpt {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hSkip : checkSkipNoStageBLib skip = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecHelperHeapFree
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) := by
  refine codecHelperHeapFree_of_check
    (sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _)
    (fun nm args hpre => by
      have hpre3 : strHasPrefix "UInt8::" nm = true ∨ strHasPrefix "BytesPrim::" nm = true ∨
          strHasPrefix "IxCodec::" nm = true := hpre.elim Or.inl (Or.inr ∘ Or.inr)
      rw [virtualOrigWorldAB_prepare_nonProg _ lpOrig d boundNames f13Spec? stageBSpecs
        (isProgQName_false_of_prefix_ab hpre3) args]
      exact unfusedWorldExcept_prepare_stageBLib_eq hSkip hpre3 args)
    (fun nm args hpre => unfusedWorldExcept_prepare_stageBLib_eq hSkip
      (hpre.elim Or.inl (Or.inr ∘ Or.inr)) args)
    hchk

/-- Proof-only world overriding ONLY `"IxCodec::read_tag_u64_add"` on top of `wS` so that
`PrepReadTagU64Add` holds unconditionally while preserving `CodecPrimWorld` and all `UInt8::*`
heap-free helper transports (requires zero changes to `CodecPrimSpec`). -/
def withReadTagU64Add (wS : World F) : World F where
  prepare nm args :=
    if nm == "IxCodec::read_tag_u64_add" then
      match args with
      | [vh, vs] =>
        .ok ([], [("h", vh), ("s", vs)], elabNatExpr (CodecPrimSpec.codecReadTagU64AddBody .field))
      | _ => .error (.unboundVariable nm)
    else wS.prepare nm args
  typed := wS.typed
  constant := wS.constant
  constDepth := wS.constDepth

omit [DecidableEq F] in
theorem prepReadTagU64Add_withReadTagU64Add (wS : World F) :
    PrepReadTagU64Add (withReadTagU64Add wS) := by
  intro args hlen
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · simp [withReadTagU64Add]
  · simp at hlen

omit [DecidableEq F] in
private theorem withReadTagU64Add_prepare_ne (wS : World F) {nm : String}
    (hne : nm ≠ "IxCodec::read_tag_u64_add") (args : List (SourceValue F)) :
    (withReadTagU64Add wS).prepare nm args = wS.prepare nm args := by
  dsimp only [withReadTagU64Add]
  rw [beq_eq_false_iff_ne.mpr hne]
  rfl

private def isCodecU8Closed (nm : String) : Bool :=
  isCodecU8Helper nm ||
  nm == "UInt8::raw_bit_decomposition" || nm == "UInt8::range_pair" || nm == "UInt8::raw_sub"

private theorem u8Helper_evalFnN_from_withReadTagU64Add {s : Generic.Source F} {wS : World F}
    (hprep : ∀ nm args, isCodecU8Closed nm = true → wS.prepare nm args = s.world.prepare nm args)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    ∀ {d nm args h r h'}, isCodecU8Closed nm = true →
      EvalFnN (withReadTagU64Add wS) d nm args h r h' → EvalFnN wS d nm args h r h' := by
  have hneU8 : ∀ nm, isCodecU8Closed nm = true → nm ≠ "IxCodec::read_tag_u64_add" := by
    intro nm h
    unfold isCodecU8Closed isCodecU8Helper at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  simp only [CodecPrimSpec.checkCodecPrimWorld, CodecPrimSpec.checkCodecPrimBaseTables,
    CodecPrimSpec.checkCodecPrimBaseFns, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoFF, hNoRBD⟩, hNoRP⟩, hNoAdd⟩, hNoSub⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨⟨hToF, hFFs⟩, hBD⟩, hRLt⟩⟩, _⟩ := hchk
  have hMapBody : ∀ nm a ts locs body, World.checkNoFunction s nm = true →
      s.world.prepare nm a = .ok (ts, locs, body) →
      InlineFuseDriverBridge.exprCallsSatisfy (fun m => isCodecU8Closed m = true) ts body := by
    intro nm a ts locs body hno hp
    have hsf := World.checkNoFunction_sound hno
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hp
    cases hlm : Aiur.lookupMap s.tables nm a with
    | error _ => rw [hlm] at hp; cases hp
    | ok c =>
      rw [hlm] at hp; simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
  have hFnBody : ∀ nm ps b a ts locs body,
      WorldHasFn s.world nm ps b → s.world.prepare nm a = .ok (ts, locs, body) →
      ts = [] ∧ body = b := by
    intro nm ps b a ts locs body hwf hp
    obtain ⟨hts, _, _, hbd⟩ := hwf a ts locs body hp
    exact ⟨hts, hbd⟩
  intro d nm args h r h' hu8 ev
  refine InlineFuseDriverBridge.evalFnN_transfer_closed
    (w1 := withReadTagU64Add wS) (w2 := wS) (P := fun m => isCodecU8Closed m = true)
    ⟨rfl, rfl, rfl⟩
    (fun m a res hm hp => by rwa [withReadTagU64Add_prepare_ne wS (hneU8 m hm)] at hp)
    (fun m a ts locs body hm hp => ?_) hu8 ev
  rw [withReadTagU64Add_prepare_ne wS (hneU8 m hm), hprep m a hm] at hp
  unfold isCodecU8Closed isCodecU8Helper at hm
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hToF) hp
    simp [CodecPrimSpec.u8ToFieldBody, InlineFuseDriverBridge.exprCallsSatisfy]
  · exact hMapBody _ _ _ _ _ hNoFF hp
  · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hFFs) hp
    simp [CodecPrimSpec.u8FromFieldsBody, InlineFuseDriverBridge.exprCallsSatisfy,
      InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
      isCodecU8Closed, isCodecU8Helper]
  · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hBD) hp
    simp [CodecPrimSpec.u8BitDecompBody, InlineFuseDriverBridge.exprCallsSatisfy,
      InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
      isCodecU8Closed, isCodecU8Helper]
  · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hRLt) hp
    simp [CodecPrimSpec.u8RawLtBody, InlineFuseDriverBridge.exprCallsSatisfy,
      InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
      isCodecU8Closed, isCodecU8Helper]
  · exact hMapBody _ _ _ _ _ hNoAdd hp
  · exact hMapBody _ _ _ _ _ hNoRBD hp
  · exact hMapBody _ _ _ _ _ hNoRP hp
  · exact hMapBody _ _ _ _ _ hNoSub hp

theorem codecPrimWorld_withReadTagU64Add_unfusedWorldExcept {skip : List String}
    {s : Generic.Source F} {fnsRun : List Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSkip : checkSkipNoStageBLib skip = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecPrimSpec.CodecPrimWorld
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  have hcwOpt := codecPrimWorld_unfusedWorldExcept (skip := skip) (fnsRun := fnsRun) hlib
    (CodecPrimSpec.codecPrimWorld_of_check hchk)
  have hU8Pre : ∀ nm, isCodecU8Closed nm = true → strHasPrefix "UInt8::" nm = true := by
    intro nm h; unfold isCodecU8Closed isCodecU8Helper at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  have hU8Tr : ∀ nm args h r h', isCodecU8Closed nm = true →
      EvalFn (withReadTagU64Add wOpt) nm args h r h' → EvalFn wOpt nm args h r h' := by
    intro nm args h r h' hu8 ev
    obtain ⟨k, evN⟩ := EvalFnN.ofEvalFn ev
    exact (u8Helper_evalFnN_from_withReadTagU64Add
      (fun m a hm => unfusedWorldExcept_prepare_stageBLib_eq hSkip (Or.inl (hU8Pre m hm)) a)
      hchk hu8 evN).toEvalFn
  refine ⟨?_, ?_⟩
  · exact
      { u8_to_field := fun _ _ _ _ ev => hcwOpt.base.u8_to_field _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev)
        u8_from_field := fun _ _ _ _ ev => hcwOpt.base.u8_from_field _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev)
        u8_from_fields := fun _ _ _ _ _ ev => hcwOpt.base.u8_from_fields _ _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev)
        u8_bit_decomposition := fun _ _ _ _ ev =>
          hcwOpt.base.u8_bit_decomposition _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev)
        u8_raw_add := fun _ _ _ _ _ ev => hcwOpt.base.u8_raw_add _ _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev)
        u8_raw_lt := fun _ _ _ _ _ ev => hcwOpt.base.u8_raw_lt _ _ _ _ _ (hU8Tr _ _ _ _ _ (by decide) ev) }
  · intro entry hmem args ts locs body hprep
    by_cases heq : entry.1 = "IxCodec::read_tag_u64_add"
    · simp only [CodecPrimSpec.expectedCodecPrimFns, CodecPrimSpec.expectedCodecPrimFnsNat,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp at heq; done)
      simp only [withReadTagU64Add, beq_self_eq_true, ↓reduceIte] at hprep
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases hprep
      · cases hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases hprep
    · rw [withReadTagU64Add_prepare_ne wOpt heq] at hprep
      exact hcwOpt.hasFn entry hmem args ts locs body hprep

theorem codecHelperHeapFree_wOrigAB_withReadTagU64Add {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundNames : List String} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hSkip : checkSkipNoStageBLib skip = true)
    (hchk : CodecPrimSpec.checkCodecPrimWorld s = true) :
    CodecHelperHeapFree
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  have hHF := codecHelperHeapFree_wOrigAB_wOpt (skip := skip) (s := s) (lpOrig := lpOrig)
    (fnsRun := fnsRun) (d := d) (boundNames := boundNames) (f13Spec? := f13Spec?)
    (stageBSpecs := stageBSpecs) hSkip hchk
  have hU8Pre : ∀ nm, isCodecU8Closed nm = true → strHasPrefix "UInt8::" nm = true := by
    intro nm h; unfold isCodecU8Closed isCodecU8Helper at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  have hneU8 : ∀ nm, isCodecU8Closed nm = true → nm ≠ "IxCodec::read_tag_u64_add" := by
    intro nm h; unfold isCodecU8Closed isCodecU8Helper at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  have hcw := CodecPrimSpec.codecPrimWorld_of_check hchk
  simp only [CodecPrimSpec.checkCodecPrimWorld, CodecPrimSpec.checkCodecPrimBaseTables,
    CodecPrimSpec.checkCodecPrimBaseFns, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoFF, hNoRBD⟩, hNoRP⟩, hNoAdd⟩, hNoSub⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨⟨hToF, hFFs⟩, hBD⟩, hRLt⟩⟩, _⟩ := hchk
  have hMapBody : ∀ nm a ts locs body, World.checkNoFunction s nm = true →
      s.world.prepare nm a = .ok (ts, locs, body) →
      InlineFuseDriverBridge.exprCallsSatisfy (fun m => isCodecU8Closed m = true) ts body := by
    intro nm a ts locs body hno hp
    have hsf := World.checkNoFunction_sound hno
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind, pure, Except.pure] at hp
    cases hlm : Aiur.lookupMap s.tables nm a with
    | error _ => rw [hlm] at hp; cases hp
    | ok c =>
      rw [hlm] at hp; simp only [Except.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] c
  have hFnBody : ∀ nm ps b a ts locs body,
      WorldHasFn s.world nm ps b → s.world.prepare nm a = .ok (ts, locs, body) →
      ts = [] ∧ body = b := by
    intro nm ps b a ts locs body hwf hp
    obtain ⟨hts, _, _, hbd⟩ := hwf a ts locs body hp
    exact ⟨hts, hbd⟩
  have hU8Calls : ∀ m a ts locs body, isCodecU8Closed m = true →
      s.world.prepare m a = .ok (ts, locs, body) →
      InlineFuseDriverBridge.exprCallsSatisfy (fun x => isCodecU8Closed x = true) ts body := by
    intro m a ts locs body hm hp
    unfold isCodecU8Closed isCodecU8Helper at hm
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hToF) hp
      simp [CodecPrimSpec.u8ToFieldBody, InlineFuseDriverBridge.exprCallsSatisfy]
    · exact hMapBody _ _ _ _ _ hNoFF hp
    · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hFFs) hp
      simp [CodecPrimSpec.u8FromFieldsBody, InlineFuseDriverBridge.exprCallsSatisfy,
        InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
        isCodecU8Closed, isCodecU8Helper]
    · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hBD) hp
      simp [CodecPrimSpec.u8BitDecompBody, InlineFuseDriverBridge.exprCallsSatisfy,
        InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
        isCodecU8Closed, isCodecU8Helper]
    · obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ (World.worldHasFn_of_check s (by decide) hRLt) hp
      simp [CodecPrimSpec.u8RawLtBody, InlineFuseDriverBridge.exprCallsSatisfy,
        InlineFuseDriverBridge.exprListCallsSatisfy, instanceName, Instance.symbol,
        isCodecU8Closed, isCodecU8Helper]
    · exact hMapBody _ _ _ _ _ hNoAdd hp
    · exact hMapBody _ _ _ _ _ hNoRBD hp
    · exact hMapBody _ _ _ _ _ hNoRP hp
    · exact hMapBody _ _ _ _ _ hNoSub hp
  have hTrU8 : ∀ {d nm args h r h'}, isCodecU8Closed nm = true →
      EvalFnN wOpt d nm args h r h' → EvalFnN (withReadTagU64Add wOpt) d nm args h r h' := by
    intro d nm args h r h' hu8 ev
    refine InlineFuseDriverBridge.evalFnN_transfer_closed
      (w1 := wOpt) (w2 := withReadTagU64Add wOpt) (P := fun m => isCodecU8Closed m = true)
      ⟨rfl, rfl, rfl⟩
      (fun m a res hm hp => by rw [withReadTagU64Add_prepare_ne wOpt (hneU8 m hm)]; exact hp)
      (fun m a ts locs body hm hp => ?_) hu8 ev
    rw [unfusedWorldExcept_prepare_stageBLib_eq hSkip (Or.inl (hU8Pre m hm))] at hp
    exact hU8Calls m a ts locs body hm hp
  refine ⟨fun nm hu8 => fun ev => ?_, fun ev => ?_⟩
  · obtain ⟨rfl, evOpt⟩ := hHF.u8 nm hu8 ev
    have hu8c : isCodecU8Closed nm = true := by simp [isCodecU8Closed, hu8]
    exact ⟨rfl, hTrU8 hu8c evOpt⟩
  · obtain ⟨rfl, evOpt⟩ := hHF.split56 ev
    refine ⟨rfl, ?_⟩
    -- Transfer `IxCodec::split_56_8_to_32_32` from `wOpt` to `withReadTagU64Add wOpt`
    have hSpWf : WorldHasFn s.world "IxCodec::split_56_8_to_32_32" ["lo56", "hi8"]
        (elabNatExpr (F := F) CodecPrimSpec.codecSplit568To3232Body) :=
      hcw.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    refine InlineFuseDriverBridge.evalFnN_transfer_closed
      (w1 := wOpt) (w2 := withReadTagU64Add wOpt)
      (P := fun m => m = "IxCodec::split_56_8_to_32_32" ∨ isCodecU8Closed m = true)
      ⟨rfl, rfl, rfl⟩
      (fun m a res hm hp => by
        have hne : m ≠ "IxCodec::read_tag_u64_add" :=
          hm.elim (fun h => h ▸ by decide) (hneU8 m)
        rw [withReadTagU64Add_prepare_ne wOpt hne]; exact hp)
      (fun m a ts locs body hm hp => ?_) (Or.inl rfl) evOpt
    rcases hm with rfl | hu8
    · rw [unfusedWorldExcept_prepare_stageBLib_eq hSkip (Or.inr (Or.inr (by decide)))] at hp
      obtain ⟨rfl, rfl⟩ := hFnBody _ _ _ _ _ _ _ hSpWf hp
      simp [CodecPrimSpec.codecSplit568To3232Body, elabNatExpr, seqE, CodecPrimSpec.pack7F,
        CodecPrimSpec.pack4F, CodecPrimSpec.pack3F, CodecPrimSpec.pack2F, CodecPrimSpec.mulE,
        addE, litE, callE, vE, InlineFuseDriverBridge.exprCallsSatisfy,
        InlineFuseDriverBridge.exprListCallsSatisfy, Aiur.Generic.Expr.map, List.map,
        instanceName, Instance.symbol, isCodecU8Closed, isCodecU8Helper]
    · rw [unfusedWorldExcept_prepare_stageBLib_eq hSkip (Or.inl (hU8Pre m hu8))] at hp
      exact exprCallsSatisfy_mono_ab (fun _ hx => Or.inr hx) (hU8Calls m a ts locs body hu8 hp)

end StageBWorldTransports2

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]

/-! #### `qualifyExprF` Identities for Stage B Expressions -/

omit [DecidableEq F] in
private theorem qualifyExprF_stageBWrapBool (k : CodecPrimLink.BoolRepKind) (e : Lower.Expr)
    (hno : match k with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false) :
    qualifyExprF F (stageBWrapBoolE k e) = stageBWrapBoolF k (qualifyExprF F e) := by
  cases k with
  | field => rfl
  | boolEnum bd =>
    have hq := qualifyName_eq_qualified_of_noColon_ab hno
    simp [stageBWrapBoolE, stageBWrapBoolF, matchE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hq]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBWrapWords8 (k : CodecPrimLink.Words8RepKind) (wsVar : String)
    (hno : match k with | .array8 => True | .digestStruct dd => hasDoubleColon dd.enumName.toList = false) :
    qualifyExprF F (stageBWrapWords8E k wsVar) = stageBWrapWords8F k wsVar := by
  cases k with
  | array8 =>
    simp [stageBWrapWords8E, stageBWrapWords8F, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
  | digestStruct dd =>
    have hq := qualifyName_eq_qualified_of_noColon_ab hno
    simp [stageBWrapWords8E, stageBWrapWords8F, letE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hq]

omit [DecidableEq F] in
private theorem qualifyExprF_letValue_ab (p : Lower.Pat) (a b : Lower.Expr) :
    qualifyExprF F (.letValue p a b) =
    .letValue (qualifyPatF F p) (qualifyExprF F a) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, qualifyPatF, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_letE_ab (nm : String) (a b : Lower.Expr) :
    qualifyExprF F (letE nm a b) =
    .letValue (.bind nm) (qualifyExprF F a) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, letE, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]

omit [DecidableEq F] in
private theorem qualifyExprF_callE_ab (nm : String) (xs : List Lower.Expr) :
    qualifyExprF F (callE nm xs) =
    .call (qualifyName nm) (some []) (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, callE, Aiur.Generic.Expr.map, List.map_map]

omit [DecidableEq F] in
private theorem qualifyExprF_construct_ab (en ctor : String) (xs : List Lower.Expr) :
    qualifyExprF F (.construct en (some []) ctor xs) =
    .construct (qualifyName en) (some []) ctor (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map]

omit [DecidableEq F] in
private theorem qualifyExprF_vE_ab (nm : String) :
    qualifyExprF F (vE nm) = .var nm := by
  simp [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_litE_ab (n : Nat) :
    qualifyExprF F (litE n) = .literal (n : F) := by
  simp [qualifyExprF, qualifyExpr, litE, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBTagCont (td : StageBTagDesc) (fromFlagVar : Bool)
    (hnoTd : hasDoubleColon td.enumName.toList = false)
    (hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false) :
    qualifyExprF F (stageBTagContE td fromFlagVar) = stageBTagContF td fromFlagVar := by
  rcases td with ⟨en, mk, hasF, okK, sp⟩
  have hqTd := qualifyName_eq_qualified_of_noColon_ab hnoTd
  have hqSp : qualifyName "IxCodec::split_56_8_to_32_32" = "IxCodec::split_56_8_to_32_32" := by decide
  have hOk := qualifyExprF_stageBWrapBool (F := F) okK (vE "_c_ok") hnoOk
  rw [qualifyExprF_vE_ab] at hOk
  unfold stageBTagContE stageBTagContF
  cases sp <;> cases fromFlagVar <;> cases hasF <;>
    simp [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
      qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyExprF_litE_ab,
      qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqTd, hqSp, hOk]

omit [DecidableEq F] in
private theorem qualifyExprF_stageBUnpackDigest (dw : BytesPrimLink.DigestWordsDesc)
    (pfx : String) (e : Lower.Expr) (k : Lower.Expr → Lower.Expr)
    (hnoDw : hasDoubleColon dw.enumName.toList = false) :
    qualifyExprF F (stageBUnpackDigestE dw pfx e k) =
      stageBUnpackDigestF dw pfx (qualifyExprF F e)
        (fun _ => qualifyExprF F (k (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map vE)))) := by
  have hqDw := qualifyName_eq_qualified_of_noColon_ab hnoDw
  unfold stageBUnpackDigestE stageBUnpackDigestF
  cases dw.boxed <;>
    simp [matchE, qualifyExprF, qualifyExpr, qualifyPat, Lower.qualifyTy, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, List.range_succ, List.range_zero, hqDw]

/-! #### Pure Value / Pattern Helpers for Forward Stage B Bridge -/

private theorem evalExprN_var_eq_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : loc.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN w d [] loc (.var nm) h r h') :
    h = h' ∧ v = r := by
  obtain ⟨hlk', rfl⟩ := Backward.evalExprN_var_inv ev
  rw [hf] at hlk'; injection hlk' with hEq
  exact ⟨rfl, (Prod.mk.inj hEq).2⟩

private theorem evalExprN_let_bind_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {e body : Aiur.Generic.Expr F} {v r : SourceValue F} {h h1 h2 : Heap F}
    (ev1 : EvalExprN w d [] loc e h v h1)
    (ev2 : EvalExprN w d [] ((nm, v) :: loc) body h1 r h2) :
    EvalExprN w d [] loc (.letValue (.bind nm) e body) h r h2 :=
  .letValue ev1 (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]; rfl) ev2

private theorem evalExprN_let_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' := by
  cases ev with
  | letValue ev1 hm ev2 => exact ⟨_, _, _, ev1, hm, ev2⟩

private theorem evalExprN_construct_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.construct ty (some []) ctor es) h r h') :
    ∃ vs, EvalArgsN w d [] loc es h vs h' ∧ r = .construct ty ctor vs := by
  cases ev with
  | construct ha =>
    have hinst : instanceName [] ty (some []) = ty := by simp [instanceName, Instance.symbol]
    rw [hinst]
    exact ⟨_, ha, rfl⟩

private theorem evalExprN_construct_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    (ha : EvalArgsN w d [] loc es h vs h') :
    EvalExprN w d [] loc (.construct ty (some []) ctor es) h (.construct ty ctor vs) h' := by
  have hinst : instanceName [] ty (some []) = ty := by simp [instanceName, Instance.symbol]
  have h := EvalExprN.construct (name := ty) (typeArgs := some []) (ctor := ctor) ha
  rwa [hinst] at h

private theorem evalExprN_array8_vars_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7))
    (ev : EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7]) h r h') :
    h' = h ∧ r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] := by
  cases ev with
  | array ha =>
    rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h0 e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h1 e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h2 e2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h3 e3
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h4 e4
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h5 e5
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h6 e6
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab h7 e7
    exact ⟨rfl, rfl⟩

private theorem evalExprN_array8_vars_mk_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F} {h : Heap F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7)) :
    EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) h :=
  .array (.cons (.var h0) <| .cons (.var h1) <| .cons (.var h2) <| .cons (.var h3) <|
    .cons (.var h4) <| .cons (.var h5) <| .cons (.var h6) <| .cons (.var h7) .nil)

omit [DecidableEq F] in
private theorem streamValRel_list_eq_fields_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {xsOpt xsOrig : List (SourceValue F)} {fs : List F}
    (hrel : List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig)
    (heq : xsOpt = fs.map .field) :
    xsOrig = fs.map .field := by
  subst heq
  induction fs generalizing xsOrig with
  | nil => cases hrel; rfl
  | cons f rest ih =>
    cases hrel with
    | cons hd tl =>
      cases hd with
      | field => exact congrArg (Value.field f :: ·) (ih tl)
      | byteList hbs _ => cases hbs

omit [DecidableEq F] in
private theorem streamValRel_byteList_inv_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    (hrel : StreamValRel d hOpt hOrig vOpt vOrig)
    (hty : ValHasAbsTy2 d enums closed hOpt (.enum d.enumName) vOpt) :
    ∃ bs, ByteStreamRel hOpt bs vOpt ∧
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig := by
  have hbs : ∃ bs, ByteStreamRel hOpt bs vOpt := by
    cases hty with
    | byteList hs => exact ⟨_, hs⟩
    | noD hno _ => simp [absTyNoDClosed] at hno
    | «enum» hne _ _ _ => exact False.elim (hne rfl)
  obtain ⟨bs, hs⟩ := hbs
  cases hrel with
  | byteList hs' hd' => exact ⟨_, hs', hd'⟩
  | field => cases hs
  | tuple => cases hs
  | construct => cases hs
  | ptr hno htyEq _ _ _ _ _ =>
    cases hs with
    | nil _ | cons _ _ _ =>
      exact False.elim (rewriteCoreTy_ne_byteStreamEnum' d hno htyEq.symm)

omit [DecidableEq F] in
private theorem streamValRel_field_inv_ab {d : DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F} {x : F}
    (hrel : StreamValRel d hOpt hOrig vOpt vOrig) (heq : vOpt = .field x) :
    vOrig = .field x := by
  subst heq
  cases hrel with
  | field => rfl
  | byteList hbs _ => cases hbs

omit [Field F] [DecidableEq F] in
private theorem streamValRel_valNoStreamOrD_field_ab {d : DataByteListDesc} {hOpt : Heap F}
    {x : F} : ValNoStreamOrD d hOpt (.field x) := .field x

omit [DecidableEq F] in
private theorem valHasAbsTy2_field_ab {d : DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {closed : List String} {hOpt : Heap F} (x : F) :
    ValHasAbsTy2 d enums closed hOpt .pf (.field x) :=
  .noD rfl (.field x)

omit [DecidableEq F] in
private theorem valHasAbsTy2_array8_fields_ab {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String} {hOpt : Heap F}
    {xs : List F} :
    ValHasAbsTy2 d enums closed hOpt .pf (.tuple (xs.map .field)) :=
  .noD rfl (.tuple fun v hv => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hv; exact .field f)

/-- 1. Forward wrapper for `stageBWrapBoolF` (0 heap allocs, preserves `StreamValRel` & `ValHasAbsTy2`). -/
private theorem evalExprN_stageBWrapBool_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {k : CodecPrimLink.BoolRepKind} {tOk : Lower.Ty} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {okF : F} {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hChk : checkStageBBoolRep enums d k tOk = true)
    (hLkOpt : locOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkOrig : locOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBWrapBoolF k (.var "_c_ok")) hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    EvalExprN wOrig d' [] locOrig (stageBWrapBoolF k (.var "_c_ok")) hOrig rOpt hOrig ∧
    StreamValRel d hOpt hOrig rOpt rOpt ∧
    ValHasAbsTy2 d enums closed hOpt (absTyOfLower enums tOk) rOpt := by
  cases k with
  | field =>
    simp only [checkStageBBoolRep, beq_iff_eq] at hChk; subst hChk
    simp only [stageBWrapBoolF] at evOpt ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOpt
    exact ⟨rfl, .var hLkOrig, .field okF, valHasAbsTy2_field_ab okF⟩
  | boolEnum bd =>
    simp only [checkStageBBoolRep, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hSafe, hTOk⟩, hEd⟩ := hChk
    subst hTOk
    obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
    cases hFindEd : enums.find? (·.name == bd.enumName) with
    | none => rw [hFindEd] at hEd; cases hEd
    | some ed =>
      rw [hFindEd] at hEd
      simp only [Bool.and_eq_true] at hEd
      obtain ⟨⟨_, hCF⟩, hCT⟩ := hEd
      have hEnAny : enums.any (·.name == bd.enumName) = true :=
        List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
      cases hFindF : ed.constructors.find? (·.name == bd.falseCtor) with
      | none => rw [hFindF] at hCF; cases hCF
      | some cF =>
        rw [hFindF] at hCF
        cases hFindT : ed.constructors.find? (·.name == bd.trueCtor) with
        | none => rw [hFindT] at hCT; cases hCT
        | some cT =>
          rw [hFindT] at hCT
          have hCFNil : cF.fields = [] := List.isEmpty_iff.mp hCF
          have hCTNil : cT.fields = [] := List.isEmpty_iff.mp hCT
          simp only [stageBWrapBoolF] at evOpt ⊢
          obtain ⟨vOk, h1, bs, armBody, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evOpt
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOk
          have hselOrig : SourceSemantics.selectArm wOrig [] hOrig (.field okF)
              [ (.literal 0, .construct (qualified bd.enumName) (some []) bd.falseCtor [])
              , (.wildcard, .construct (qualified bd.enumName) (some []) bd.trueCtor []) ] =
              .ok (some (bs, armBody)) := by
            simpa [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              Aiur.Pattern.bindings, bind, Except.bind, pure, Except.pure] using hsel
          rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm0, rfl⟩ | ⟨hno0, hselW⟩
          · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm0
            split at hm0
            · simp only [Except.ok.injEq, Option.some.injEq] at hm0; subst hm0
              obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evArm
              cases ha
              refine ⟨rfl, .matchValue (.var hLkOrig) hselOrig (evalExprN_construct_mk_ab .nil),
                .construct hQNeD hQNeBS .nil, ?_⟩
              rw [absTyOfLower_named_of_any_ab hEnAny]
              exact .enum hneD hFindEd hFindF (by simp [hCFNil, absTyOfLowerList])
            · cases hm0
          · rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hselNil⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
              obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evArm
              cases ha
              refine ⟨rfl, .matchValue (.var hLkOrig) hselOrig (evalExprN_construct_mk_ab .nil),
                .construct hQNeD hQNeBS .nil, ?_⟩
              rw [absTyOfLower_named_of_any_ab hEnAny]
              exact .enum hneD hFindEd hFindT (by simp [hCTNil, absTyOfLowerList])
            · exact False.elim (Blake3Spec.selectArm_nil_inv hselNil)

/-- 2. Forward wrapper for `stageBWrapWords8F` (0 heap allocs, preserves `StreamValRel` & `ValHasAbsTy2`). -/
private theorem evalExprN_stageBWrapWords8_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {k : CodecPrimLink.Words8RepKind} {tW : Lower.Ty} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {fs : List F} {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hChk : checkStageBWords8Rep enums d k tW = true)
    (hLen8 : fs.length = 8)
    (hLkOpt : locOpt.find? (·.1 == "_c_ws") = some ("_c_ws", .tuple (fs.map .field)))
    (hLkOrig : locOrig.find? (·.1 == "_c_ws") = some ("_c_ws", .tuple (fs.map .field)))
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBWrapWords8F k "_c_ws") hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    EvalExprN wOrig d' [] locOrig (stageBWrapWords8F k "_c_ws") hOrig rOpt hOrig ∧
    StreamValRel d hOpt hOrig rOpt rOpt ∧
    ValHasAbsTy2 d enums closed hOpt (absTyOfLower enums tW) rOpt := by
  rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hLen8; done)
  cases k with
  | array8 =>
    simp only [checkStageBWords8Rep, beq_iff_eq] at hChk; subst hChk
    simp only [stageBWrapWords8F] at evOpt ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evOpt
    have hRel : StreamValRel d hOpt hOrig
        (.tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field))
        (.tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) :=
      .tuple (.cons (.field f0) <| .cons (.field f1) <| .cons (.field f2) <| .cons (.field f3) <|
        .cons (.field f4) <| .cons (.field f5) <| .cons (.field f6) <| .cons (.field f7) .nil)
    exact ⟨rfl, .var hLkOrig, hRel, by simpa [absTyOfLower] using valHasAbsTy2_array8_fields_ab (d := d) (enums := enums) (closed := closed) (hOpt := hOpt) (xs := [f0, f1, f2, f3, f4, f5, f6, f7])⟩
  | digestStruct dd =>
    simp only [checkStageBWords8Rep, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨hSafe, hTW⟩, hEd⟩ := hChk
    subst hTW
    obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
    cases hFindEd : enums.find? (·.name == dd.enumName) with
    | none => rw [hFindEd] at hEd; cases hEd
    | some ed =>
      rw [hFindEd] at hEd
      simp only [Bool.and_eq_true] at hEd
      have hEnAny : enums.any (·.name == dd.enumName) = true :=
        List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
      cases hFindC : ed.constructors.find? (·.name == dd.mkCtor) with
      | none => rw [hFindC] at hEd; cases hEd.2
      | some c =>
        rw [hFindC] at hEd
        have hcFields : c.fields = List.replicate 8 .field := beq_iff_eq.mp hEd.2
        unfold stageBWrapWords8F at evOpt ⊢
        have idxStep : ∀ {loc : Environment F Nat} {i : Nat} {v : SourceValue F} {h1 h2 : Heap F},
            loc.find? (·.1 == "_c_ws") =
              some ("_c_ws", .tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) →
            EvalExprN wOpt d' [] loc (.index (.var "_c_ws") i) h1 v h2 →
            h2 = h1 ∧ ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? = some v := by
          intro loc i v h1 h2 hlk e
          cases e with
          | index evV hp =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk evV
            simp only [projectValue] at hp
            cases hget : ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? with
            | none => rw [hget] at hp; cases hp
            | some x => rw [hget] at hp; simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp; exact ⟨rfl, rfl⟩
        obtain ⟨v0, _, e0, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h0⟩ := idxStep hLkOpt e0; simp at h0; subst h0
        obtain ⟨v1, _, e1, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h1⟩ := idxStep (by simp [hLkOpt]) e1; simp at h1; subst h1
        obtain ⟨v2, _, e2, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h2⟩ := idxStep (by simp [hLkOpt]) e2; simp at h2; subst h2
        obtain ⟨v3, _, e3, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h3⟩ := idxStep (by simp [hLkOpt]) e3; simp at h3; subst h3
        obtain ⟨v4, _, e4, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h4⟩ := idxStep (by simp [hLkOpt]) e4; simp at h4; subst h4
        obtain ⟨v5, _, e5, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h5⟩ := idxStep (by simp [hLkOpt]) e5; simp at h5; subst h5
        obtain ⟨v6, _, e6, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h6⟩ := idxStep (by simp [hLkOpt]) e6; simp at h6; subst h6
        obtain ⟨v7, _, e7, evOpt⟩ := Backward.evalExprN_let_bind_inv evOpt
        obtain ⟨rfl, h7⟩ := idxStep (by simp [hLkOpt]) e7; simp at h7; subst h7
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evOpt
        rcases ha with _ | ⟨ev0, _ | ⟨ev1, _ | ⟨ev2, _ | ⟨ev3, _ | ⟨ev4, _ | ⟨ev5, _ | ⟨ev6, _ | ⟨ev7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev5
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev6
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) ev7
        have mkIdx : ∀ {loc : Environment F Nat} {i : Nat} {fi : F},
            loc.find? (·.1 == "_c_ws") =
              some ("_c_ws", .tuple ([f0, f1, f2, f3, f4, f5, f6, f7].map .field)) →
            ([f0, f1, f2, f3, f4, f5, f6, f7].map Value.field)[i]? = some (.field fi) →
            EvalExprN wOrig d' [] loc (.index (.var "_c_ws") i) hOrig (.field fi) hOrig :=
          fun hlk hget => .index (.var hlk) (by simp only [projectValue]; rw [hget]; rfl)
        have evOrig : EvalExprN wOrig d' [] locOrig
            (.letValue (.bind "_c_w0") (.index (.var "_c_ws") 0) <|
             .letValue (.bind "_c_w1") (.index (.var "_c_ws") 1) <|
             .letValue (.bind "_c_w2") (.index (.var "_c_ws") 2) <|
             .letValue (.bind "_c_w3") (.index (.var "_c_ws") 3) <|
             .letValue (.bind "_c_w4") (.index (.var "_c_ws") 4) <|
             .letValue (.bind "_c_w5") (.index (.var "_c_ws") 5) <|
             .letValue (.bind "_c_w6") (.index (.var "_c_ws") 6) <|
             .letValue (.bind "_c_w7") (.index (.var "_c_ws") 7) <|
             .construct (qualified dd.enumName) (some []) dd.mkCtor
               [.var "_c_w0", .var "_c_w1", .var "_c_w2", .var "_c_w3",
                .var "_c_w4", .var "_c_w5", .var "_c_w6", .var "_c_w7"])
            hOrig (.construct (qualified dd.enumName) dd.mkCtor
              [.field f0, .field f1, .field f2, .field f3,
               .field f4, .field f5, .field f6, .field f7]) hOrig :=
          evalExprN_let_bind_mk_ab (mkIdx hLkOrig rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_let_bind_mk_ab (mkIdx (by simp [hLkOrig]) rfl) <|
          evalExprN_construct_mk_ab
            (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) <|
             .cons (.var (by simp)) <| .cons (.var (by simp)) .nil)
        refine ⟨rfl, evOrig, .construct hQNeD hQNeBS
          (.cons (.field f0) <| .cons (.field f1) <| .cons (.field f2) <| .cons (.field f3) <|
           .cons (.field f4) <| .cons (.field f5) <| .cons (.field f6) <| .cons (.field f7) .nil), ?_⟩
        rw [absTyOfLower_named_of_any_ab hEnAny]
        exact .enum hneD hFindEd hFindC (by
          simp only [hcFields, List.replicate, absTyOfLowerList, absTyOfLower]
          exact .cons (valHasAbsTy2_field_ab f0) <| .cons (valHasAbsTy2_field_ab f1) <|
            .cons (valHasAbsTy2_field_ab f2) <| .cons (valHasAbsTy2_field_ab f3) <|
            .cons (valHasAbsTy2_field_ab f4) <| .cons (valHasAbsTy2_field_ab f5) <|
            .cons (valHasAbsTy2_field_ab f6) <| .cons (valHasAbsTy2_field_ab f7) .nil)

/-- 3. Forward wrapper for `stageBTagContF` (0 heap allocs, transfers optional
`IxCodec::split_56_8_to_32_32` via `hHF.split56`, preserves `StreamValRel` & `ValHasAbsTy2`). -/
private theorem evalExprN_stageBTagCont_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {closed : List String}
    {td : StageBTagDesc} {fromFlagVar : Bool} {d' : Nat}
    {locOpt locOrig : Environment F Nat}
    {okF loF hiF : F} {restBs : List UInt8} {sRestOpt vRestOrig rOpt : SourceValue F}
    {hOpt hOpt' hOrig : Heap F}
    (hHF : CodecHelperHeapFree wOpt wOrig)
    (hCodecC : CodecPrimSpec.CodecPrimContracts wOpt)
    (hSafe : safeStageBEnumName d td.enumName = true)
    (hEnAnyD : enums.any (·.name == d.enumName) = true)
    {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl} {tOk : Lower.Ty}
    (hFindEd : enums.find? (·.name == td.enumName) = some ed)
    (hFindC : ed.constructors.find? (·.name == td.mkCtor) = some c)
    (hCFields : c.fields =
      if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
      else [tOk, .field, .field, .named d.enumName []])
    (hOkRep : checkStageBBoolRep enums d td.okKind tOk = true)
    (hFromFlag : fromFlagVar = true → td.hasFlag = true ∧
      ∃ flF : F, locOpt.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
        locOrig.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF))
    (hLkOkOpt : locOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkOkOrig : locOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF))
    (hLkLoOpt : locOpt.find? (·.1 == "_c_lo") = some ("_c_lo", .field loF))
    (hLkLoOrig : locOrig.find? (·.1 == "_c_lo") = some ("_c_lo", .field loF))
    (hLkHiOpt : locOpt.find? (·.1 == "_c_hi") = some ("_c_hi", .field hiF))
    (hLkHiOrig : locOrig.find? (·.1 == "_c_hi") = some ("_c_hi", .field hiF))
    (hLkRestOpt : locOpt.find? (·.1 == "_c_rest") = some ("_c_rest", sRestOpt))
    (hLkRestOrig : locOrig.find? (·.1 == "_c_rest") = some ("_c_rest", vRestOrig))
    (hBS : ByteStreamRel hOpt restBs sRestOpt)
    (hDL : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig)
    (evOpt : EvalExprN wOpt d' [] locOpt (stageBTagContF td fromFlagVar) hOpt rOpt hOpt') :
    hOpt' = hOpt ∧
    ∃ rOrig,
      EvalExprN wOrig d' [] locOrig (stageBTagContF td fromFlagVar) hOrig rOrig hOrig ∧
      StreamValRel d hOpt hOrig rOpt rOrig ∧
      ValHasAbsTy2 d enums closed hOpt (.enum td.enumName) rOpt := by
  obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
  have mkOutStep : ∀ {loVar hiVar : String} {loV hiV : F} {lOpt lOrig : Environment F Nat},
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      lOpt.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF) →
      lOrig.find? (·.1 == "_c_ok") = some ("_c_ok", .field okF) →
      lOpt.find? (·.1 == "_c_rest") = some ("_c_rest", sRestOpt) →
      lOrig.find? (·.1 == "_c_rest") = some ("_c_rest", vRestOrig) →
      lOpt.find? (·.1 == loVar) = some (loVar, .field loV) →
      lOrig.find? (·.1 == loVar) = some (loVar, .field loV) →
      lOpt.find? (·.1 == hiVar) = some (hiVar, .field hiV) →
      lOrig.find? (·.1 == hiVar) = some (hiVar, .field hiV) →
      (fromFlagVar = true → td.hasFlag = true ∧
        ∃ flF : F, lOpt.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
          lOrig.find? (·.1 == "_c_flag") = some ("_c_flag", .field flF)) →
      EvalExprN wOpt d' [] lOpt
        (.letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
         .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
         if fromFlagVar then
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
         else if td.hasFlag then
           .letValue (.bind "_c_fl0") (.literal 0) <|
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
         else
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hOpt rOpt hOpt' →
      hOpt' = hOpt ∧ ∃ rOrig,
        EvalExprN wOrig d' [] lOrig
          (.letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
           .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
           if fromFlagVar then
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
           else if td.hasFlag then
             .letValue (.bind "_c_fl0") (.literal 0) <|
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
           else
             .construct (qualified td.enumName) (some []) td.mkCtor
               [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hOrig rOrig hOrig ∧
        StreamValRel d hOpt hOrig rOpt rOrig ∧
        ValHasAbsTy2 d enums closed hOpt (.enum td.enumName) rOpt := by
    intro loVar hiVar loV hiV lOpt lOrig hlo1 hlo2 hlo3 hhi1 hhi2 hhi3
      hOkO hOkR hReO hReR hLoO hLoR hHiO hHiR hFlF evM
    obtain ⟨vOkB, h1, evOkB, evM1⟩ := Backward.evalExprN_let_bind_inv evM
    obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
      evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := enums) (closed := closed)
        hOkRep hOkO hOkR evOkB
    obtain ⟨vRW, h2, evRW, evM2⟩ := Backward.evalExprN_let_bind_inv evM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hReO]; rfl) evRW
    have hLo2O : (("_c_rest_w", sRestOpt) :: ("_c_ok_b", vOkB) :: lOpt).find? (·.1 == loVar) =
        some (loVar, .field loV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoO]
    have hLo2R : (("_c_rest_w", vRestOrig) :: ("_c_ok_b", vOkB) :: lOrig).find? (·.1 == loVar) =
        some (loVar, .field loV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoR]
    have hHi2O : (("_c_rest_w", sRestOpt) :: ("_c_ok_b", vOkB) :: lOpt).find? (·.1 == hiVar) =
        some (hiVar, .field hiV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiO]
    have hHi2R : (("_c_rest_w", vRestOrig) :: ("_c_ok_b", vOkB) :: lOrig).find? (·.1 == hiVar) =
        some (hiVar, .field hiV) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiR]
    cases fromFlagVar with
    | true =>
      obtain ⟨hHasFl, flF, hFlO, hFlR⟩ := hFlF rfl
      simp only [↓reduceIte] at evM2 ⊢
      obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
      rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩
      cases hnil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hFlO]; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2O e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2O e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
      refine ⟨rfl, _,
        evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]))
          (evalExprN_construct_mk_ab
            (.cons (.var (by simp)) <| .cons (.var (by simp [hFlR])) <|
             .cons (.var hLo2R) <| .cons (.var hHi2R) <| .cons (.var (by simp)) .nil))),
        .construct hQNeD hQNeBS
          (.cons hRelOkB <| .cons (.field flF) <| .cons (.field loV) <| .cons (.field hiV) <|
           .cons (.byteList hBS hDL) .nil),
        .enum hneD hFindEd hFindC (by
          simp only [hCFields, hHasFl, ↓reduceIte, absTyOfLowerList, absTyOfLower, hEnAnyD]
          exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab flF) <|
            .cons (valHasAbsTy2_field_ab loV) <| .cons (valHasAbsTy2_field_ab hiV) <|
            .cons (.byteList hBS) .nil)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evM2 ⊢
      cases hHasFl : td.hasFlag with
      | true =>
        rw [hHasFl] at evM2
        simp only [↓reduceIte] at evM2 ⊢
        obtain ⟨vFl0, _, eFl0, evM3⟩ := Backward.evalExprN_let_bind_inv evM2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eFl0
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM3
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2O]; rfl) e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2O]; rfl) e3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
        refine ⟨rfl, _,
          evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]; rfl))
            (evalExprN_let_bind_mk_ab .literal
              (evalExprN_construct_mk_ab
                (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                 .cons (.var (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2R])) <|
                 .cons (.var (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2R])) <|
                 .cons (.var (by simp)) .nil)))),
          .construct hQNeD hQNeBS
            (.cons hRelOkB <| .cons (.field 0) <| .cons (.field loV) <| .cons (.field hiV) <|
             .cons (.byteList hBS hDL) .nil),
          .enum hneD hFindEd hFindC (by
            simp only [hCFields, hHasFl, ↓reduceIte, absTyOfLowerList, absTyOfLower, hEnAnyD]
            exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab 0) <|
              .cons (valHasAbsTy2_field_ab loV) <| .cons (valHasAbsTy2_field_ab hiV) <|
              .cons (.byteList hBS) .nil)⟩
      | false =>
        rw [hHasFl] at evM2
        simp only [Bool.false_eq_true, ↓reduceIte] at evM2 ⊢
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, hnil⟩⟩⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2O e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2O e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
        refine ⟨rfl, _,
          evalExprN_let_bind_mk_ab evOkBOrig (evalExprN_let_bind_mk_ab (.var (by simp [hReR]))
            (evalExprN_construct_mk_ab
              (.cons (.var (by simp)) <| .cons (.var hLo2R) <|
               .cons (.var hHi2R) <| .cons (.var (by simp)) .nil))),
          .construct hQNeD hQNeBS
            (.cons hRelOkB <| .cons (.field loV) <| .cons (.field hiV) <|
             .cons (.byteList hBS hDL) .nil),
          .enum hneD hFindEd hFindC (by
            simp only [hCFields, hHasFl, Bool.false_eq_true, ↓reduceIte, absTyOfLowerList,
              absTyOfLower, hEnAnyD]
            exact .cons hTyOkB <| .cons (valHasAbsTy2_field_ab loV) <|
              .cons (valHasAbsTy2_field_ab hiV) <| .cons (.byteList hBS) .nil)⟩
  unfold stageBTagContF at evOpt ⊢
  cases hSplit : td.splitTagToU32 with
  | false =>
    rw [hSplit] at evOpt
    simp only [Bool.false_eq_true, ↓reduceIte] at evOpt ⊢
    exact mkOutStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hLkOkOpt hLkOkOrig hLkRestOpt hLkRestOrig hLkLoOpt hLkLoOrig hLkHiOpt hLkHiOrig hFromFlag evOpt
  | true =>
    rw [hSplit] at evOpt
    simp only [↓reduceIte] at evOpt ⊢
    obtain ⟨vSp, h1, bindsSp, evSp, hmSp, evRest⟩ := evalExprN_let_inv_ab evOpt
    obtain ⟨dSub, vLo', vHi', _, _, hltD, eLo, eHi, calSp⟩ := KernelPrimSpec.evalExprN_call2_inv evSp
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkLoOpt eLo
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkHiOpt eHi
    obtain ⟨rfl, lo56, hi8, _, _, _, _, rfl⟩ := hCodecC.split_56_8_to_32_32 _ _ _ _ _ calSp.toEvalFn
    obtain ⟨_, calSpOrig⟩ := hHF.split56 calSp
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
      pure, Except.pure] at hmSp
    subst hmSp
    simp only [List.cons_append, List.nil_append] at evRest
    have hFl2 : fromFlagVar = true → td.hasFlag = true ∧
        ∃ flF : F,
          (("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)) ::
           ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)) :: locOpt).find?
            (·.1 == "_c_flag") = some ("_c_flag", .field flF) ∧
          (("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)) ::
           ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)) :: locOrig).find?
            (·.1 == "_c_flag") = some ("_c_flag", .field flF) := by
      intro hfr; obtain ⟨h1, flF, h2, h3⟩ := hFromFlag hfr; exact ⟨h1, flF, by simp [h2], by simp [h3]⟩
    obtain ⟨rfl, rOrig, evRestOrig, hRelR, hTyR⟩ :=
      mkOutStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [hLkOkOpt]) (by simp [hLkOkOrig])
        (by simp [hLkRestOpt]) (by simp [hLkRestOrig])
        (by simp; rfl) (by simp) (by simp; rfl) (by simp) hFl2 evRest
    have hinst : instanceName [] "IxCodec::split_56_8_to_32_32" (some []) =
        "IxCodec::split_56_8_to_32_32" := by simp [instanceName, Instance.symbol]
    have evSpOrig : EvalExprN wOrig d' [] locOrig
        (.call "IxCodec::split_56_8_to_32_32" (some []) [.var "_c_lo", .var "_c_hi"]) hOrig
        (.tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                 .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)]) hOrig :=
      .call hltD (.cons (.var hLkLoOrig) (.cons (.var hLkHiOrig) .nil)) (by rw [hinst]; exact calSpOrig)
    have hmSpOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
        (.tuple [.field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F),
                 .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F)]) =
        .ok (some [("_c_lo32", .field (((lo56 + natLimit * hi8) % 4294967296 : Nat) : F)),
                   ("_c_hi32", .field (((lo56 + natLimit * hi8) / 4294967296 : Nat) : F))]) := by
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
    exact ⟨rfl, rOrig, .letValue evSpOrig hmSpOrig (by simpa using evRestOrig), hRelR, hTyR⟩

/-- 4. Forward wrapper for `stageBUnpackDigestF` (extracts 8-element `digestWordsVal ws` in both
`wOpt` and `wOrig` for both boxed and unboxed `DigestWordsDesc` inputs). -/
private theorem evalExprN_stageBUnpackDigest_inv_fwd {wOpt wOrig : World F} {d : DataByteListDesc}
    {dw : BytesPrimLink.DigestWordsDesc} {dNm : String} {d' : Nat}
    {locOpt locOrig : Environment F Nat} {vOpt vOrig : SourceValue F}
    {kOpt kOrig : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hSafe : safeStageBEnumName d dw.enumName = true)
    (hLkOpt : locOpt.find? (·.1 == dNm) = some (dNm, vOpt))
    (hLkOrig : locOrig.find? (·.1 == dNm) = some (dNm, vOrig))
    (hRelV : StreamValRel d hOpt hOrig vOpt vOrig)
    (evOpt : EvalExprN wOpt d' [] locOpt
      (stageBUnpackDigestF dw "d" (.var dNm) kOpt) hOpt rOpt hOpt') :
    ∃ (vsOpt vsOrig : List (SourceValue F)),
      vsOpt.length = 8 ∧
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig ∧
      let bNames := (List.range 8).map fun i => s!"_bp_d_{i}"
      let arrE : Aiur.Generic.Expr F := .array (bNames.map .var)
      EvalExprN wOpt d' [] (bNames.zip vsOpt ++ locOpt) (kOpt arrE) hOpt rOpt hOpt' ∧
      (∀ (hOrig' : Heap F) (rOrig : SourceValue F),
        EvalExprN wOrig d' [] (bNames.zip vsOrig ++ locOrig) (kOrig arrE) hOrig rOrig hOrig' →
        EvalExprN wOrig d' [] locOrig (stageBUnpackDigestF dw "d" (.var dNm) kOrig) hOrig rOrig hOrig') := by
  obtain ⟨hneD, _, hQNeD, hQNeBS⟩ := safeStageBEnumName_parts_ab hSafe
  unfold stageBUnpackDigestF at evOpt ⊢
  obtain ⟨vScr, h1, binds, armBody, evScr, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evOpt
  have hScr : h1 = hOpt ∧ ∃ vScrOrig,
      EvalExprN wOrig d' [] locOrig (if dw.boxed then .load (.var dNm) else .var dNm) hOrig vScrOrig hOrig ∧
      StreamValRel d hOpt hOrig vScr vScrOrig := by
    cases hbox : dw.boxed with
    | false =>
      rw [hbox] at evScr
      simp only [Bool.false_eq_true, ↓reduceIte] at evScr ⊢
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evScr
      exact ⟨rfl, vOrig, .var hLkOrig, hRelV⟩
    | true =>
      rw [hbox] at evScr
      simp only [↓reduceIte] at evScr ⊢
      cases evScr with
      | load evP hgetOpt =>
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkOpt evP
        cases hRelV with
        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hgetOpt
        | ptr _ _ hgetO' hgetR' htyO htyR hRelU =>
          simp [loadValue, hgetO', htyO, bind, Except.bind, pure, Except.pure] at hgetOpt
          subst hgetOpt
          exact ⟨rfl, _, .load (.var hLkOrig)
            (by simp [loadValue, hgetR', htyR, bind, Except.bind, pure, Except.pure]), hRelU⟩
        | byteList hbs _ =>
          -- ByteStreamRel points to Lists::Node<$Field>, never qualified dw.enumName
          cases hbs with
          | nil hgetN | cons hgetN _ _ =>
            simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hgetOpt
            subst hgetOpt
            rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hnil⟩
            · simp [World.matchPattern, matchPatternWith, constructorName, Generic.Ty.toCore,
                Instance.symbol, pure, Except.pure] at hm
            · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
  obtain ⟨rfl, vScrOrig, evScrOrig, hRelScr⟩ := hScr
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hnil⟩
  · have hctor : constructorName [] (.named (qualified dw.enumName) []) = qualified dw.enumName := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    cases vScr with
    | field _ | ptr _ _ | tuple _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | construct ty ctor xsOpt =>
      simp only [World.matchPattern, matchPatternWith, hctor] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, hLenEq⟩
        have hRelCons : ∃ xsOrig, vScrOrig = .construct (qualified dw.enumName) dw.ctorName xsOrig ∧
            List.Forall₂ (StreamValRel d h1 hOrig) xsOpt xsOrig := by
          cases hRelScr with
          | construct _ _ hfl => exact ⟨_, rfl, hfl⟩
          | byteList hbs _ => cases hbs
        obtain ⟨xsOrig, rfl, hflXs⟩ := hRelCons
        have hB8 : ((List.range 8).map fun i => s!"_bp_{"d"}_{i}") =
            ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
        rw [hB8] at hm hLenEq
        rcases xsOpt with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLenEq; done)
        simp only [List.map] at hm
        simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
        subst hm
        have hB8' : ((List.range 8).map fun i => s!"_bp_d_{i}") =
            ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
        have hlenOrig : xsOrig.length = 8 := hflXs.length_eq.symm
        rcases xsOrig with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hlenOrig; done)
        refine ⟨[x0, x1, x2, x3, x4, x5, x6, x7], [y0, y1, y2, y3, y4, y5, y6, y7], rfl, hflXs,
          by rw [hB8] at evArm; rw [hB8']; simpa using evArm, ?_⟩
        intro hOrig' rOrig evBodyOrig
        have hselOrig : SourceSemantics.selectArm wOrig [] hOrig
            (.construct (qualified dw.enumName) dw.ctorName [y0, y1, y2, y3, y4, y5, y6, y7])
            [ (.construct (.named (qualified dw.enumName) []) dw.ctorName
                (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map .bind),
               kOrig (.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map .var))) ] =
            .ok (some ((((List.range 8).map fun i => s!"_bp_d_{i}").zip
                [y0, y1, y2, y3, y4, y5, y6, y7]),
              kOrig (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)))) := by
          rw [hB8, hB8']
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
            matchListWith, bind, Except.bind, pure, Except.pure]
        exact .matchValue evScrOrig hselOrig evBodyOrig
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-- 5. Shape lemma for `IxCodec::skip_bytes_n` on arbitrary `x : F` (no `n < natLimit` needed):
recovers `h' = h` and `r = .tuple [.field okF, sRes]` with `ByteStreamRel h bsRes sRes`. -/
private theorem skip_bytes_n_shape_ab {wS : World F}
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS) :
    ∀ (dSub : Nat) {x : F} {bs : List UInt8} {sPtr rS : SourceValue F} {hS hS' : Heap F},
      ByteStreamRel hS bs sPtr →
      EvalFnN wS dSub "IxCodec::skip_bytes_n" [.field x, sPtr] hS rS hS' →
      hS' = hS ∧ ∃ (okF : F) (bsRes : List UInt8) (sRes : SourceValue F),
        ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro x bs sPtr rS hS hS' hs ev
    have hfn : WorldHasFn wS "IxCodec::skip_bytes_n" ["n", "s"]
        (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
      hCodecS.hasFn _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    have hplain : isPlainExpr (elabNatExpr (F := F)
        (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
      rw [elabNatExpr, isPlainExpr_map]; rfl
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain ev
    simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
    obtain ⟨vn, _, bs_b, armBody_b, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
    have popKShape : ∀ (k : Nat) (bVars : List String) (loc : Environment F Nat)
        {bs0 : List UInt8} {s0 r0 : SourceValue F} {h1 : Heap F}
        (failE contE : Aiur.Generic.Expr Nat),
        bVars.length = k →
        loc.find? (·.1 == "s") = some ("s", sPtr) →
        ByteStreamRel hS bs0 s0 →
        (∀ l1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          EvalExprN wS dSub [] l1 (elabNatExpr failE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        (∀ l1 bs1 s1, l1.find? (·.1 == "s") = some ("s", sPtr) →
          l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
          EvalExprN wS dSub [] l1 (elabNatExpr contE) hS r0 h1 →
          h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes]) →
        ∀ curVar, loc.find? (·.1 == curVar) = some (curVar, s0) →
        curVar ≠ "s" ∨ s0 = sPtr →
        ("s" ∉ bVars ∧ "s" ≠ "rest" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
        ("rest" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "rest" ≠ b ++ "_r") →
        EvalExprN wS dSub [] loc
          (elabNatExpr (CodecPrimSpec.popBytesE .field failE bVars (vE curVar) "rest" contE)) hS r0 h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ r0 = .tuple [.field okF, sRes] := by
      intro k bVars
      induction bVars generalizing k with
      | nil =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 _ hCont curVar hCur _ hSFr _ evP
        simp only [CodecPrimSpec.popBytesE, letE, vE, elabNatExpr, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evP
        obtain ⟨vr, _, evV, evC⟩ := Backward.evalExprN_let_bind_inv evP
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evV
        exact hCont (("rest", s0) :: loc) bs0 s0
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hSFr.2.1), hSlk]) (by simp) hBS0 evC
      | cons b rest ihB =>
        intro loc bs0 s0 r0 h1 failE contE _ hSlk hBS0 hFail hCont curVar hCur _ hSFr hRFr evP
        cases rest with
        | nil =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
            | cons hgetC _ htl =>
              simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
              · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                  subst hmC
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBR : "rest" ≠ b := fun h => hRFr.1 (h ▸ List.mem_cons_self)
                  exact hCont _ _ _
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSlk])
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]) htl evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        | cons b2 rest2 =>
          simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
            Aiur.Generic.Expr.map, List.map] at evP
          obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
          cases evL with
          | load evC hget =>
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
            cases hBS0 with
            | nil hgetN =>
              simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                subst hmN; rw [List.nil_append] at evArmP
                exact hFail loc hSlk evArmP
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
            | cons hgetC _ htl =>
              simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
              rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
              · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                  Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
              · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                  subst hmC
                  have hneBS : "s" ≠ b := fun h => hSFr.1 (h ▸ List.mem_cons_self)
                  have hneBRS : "s" ≠ b ++ "_r" := hSFr.2.2 b (by simp [List.dropLast])
                  have hneBB : b ≠ b ++ "_r" := by
                    intro h; have := congrArg String.length h; simp at this
                  refine ihB (b2 :: rest2).length _ failE contE rfl
                    (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                              beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSlk])
                    htl hFail hCont (b ++ "_r")
                    (by simp [beq_eq_false_iff_ne.mpr hneBB])
                    (Or.inl (Ne.symm hneBRS))
                    ⟨fun h => hSFr.1 (List.mem_cons_of_mem _ h), hSFr.2.1,
                      fun x hx => hSFr.2.2 x (by simp [List.dropLast, hx])⟩
                    ⟨fun h => hRFr.1 (List.mem_cons_of_mem _ h),
                      fun x hx => hRFr.2 x (by simp [List.dropLast, hx])⟩
                    evArmP
                · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                    Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
    have hFail2 : ∀ (l1 : Environment F Nat) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 h1 hlk evF
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
      cases evF with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
    have hOk2 : ∀ (l1 : Environment F Nat) (bs1 : List UInt8) (s1 : SourceValue F) (h1 : Heap F),
        l1.find? (·.1 == "s") = some ("s", sPtr) →
        l1.find? (·.1 == "rest") = some ("rest", s1) → ByteStreamRel hS bs1 s1 →
        EvalExprN wS dSub [] l1 (elabNatExpr (.tuple [litE 1, vE "rest"])) hS rS h1 →
        h1 = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
      intro l1 bs1 s1 h1 _ hlk hBS1 evO
      simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evO
      cases evO with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk e1
        exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
    have matchLitStep : ∀ {v : SourceValue F} {c : F} {armE : Aiur.Generic.Expr F} {rest}
        {bsX armX},
        SourceSemantics.selectArm wS [] hS v ((.literal c, armE) :: rest) =
          .ok (some (bsX, armX)) →
        (bsX = [] ∧ armX = armE) ∨
        SourceSemantics.selectArm wS [] hS v rest = .ok (some (bsX, armX)) := by
      intro v c armE rest bsX armX h
      rcases Blake3Spec.selectArm_cons_inv h with ⟨hm, rfl⟩ | ⟨_, hr⟩
      · cases v with
        | field y =>
          simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
          split at hm
          · simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨hm.symm, rfl⟩
          · cases hm
        | ptr _ _ | tuple _ | construct _ _ _ =>
          simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
      · exact Or.inr hr
    rcases matchLitStep hsel with ⟨rfl, rfl⟩ | hsel1
    · rw [List.nil_append] at evArm
      cases evArm with
      | tuple ha =>
        rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
        cases hnil
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        exact ⟨rfl, 1, bs, sPtr, hs, by simp⟩
    rcases matchLitStep hsel1 with ⟨rfl, rfl⟩ | hsel2
    · exact popKShape 1 ["b0"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel2 with ⟨rfl, rfl⟩ | hsel3
    · exact popKShape 2 ["b0", "b1"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel3 with ⟨rfl, rfl⟩ | hsel4
    · exact popKShape 3 ["b0", "b1", "b2"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel4 with ⟨rfl, rfl⟩ | hsel5
    · exact popKShape 4 ["b0", "b1", "b2", "b3"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel5 with ⟨rfl, rfl⟩ | hsel6
    · exact popKShape 5 ["b0", "b1", "b2", "b3", "b4"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel6 with ⟨rfl, rfl⟩ | hsel7
    · exact popKShape 6 ["b0", "b1", "b2", "b3", "b4", "b5"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases matchLitStep hsel7 with ⟨rfl, rfl⟩ | hselW
    · exact popKShape 7 ["b0", "b1", "b2", "b3", "b4", "b5", "b6"] _ (.tuple [litE 0, vE "s"]) (.tuple [litE 1, vE "rest"]) rfl (by simp) hs
        (fun l1 hlk e => hFail2 l1 _ hlk e) (fun l1 bs1 s1 h1 h2 hb e => hOk2 l1 bs1 s1 _ h1 h2 hb e)
        "s" (by simp) (Or.inr rfl) (by decide) (by decide) evArm
    rcases Blake3Spec.selectArm_cons_inv hselW with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
      rw [List.nil_append] at evArm
      -- Recursive 8-byte step
      have hPop8 : ∀ (l : Environment F Nat),
          l.find? (·.1 == "s") = some ("s", sPtr) →
          l.find? (·.1 == "n") = some ("n", .field x) →
          EvalExprN wS dSub [] l
            (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"])
              ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8"
              (.letValue (.tuple [.bind "ok", .bind "rest"])
                (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                   (.wildcard, .tuple [litE 0, vE "s"])]))))
            hS rS hS' →
          hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
        intro l hSl hNl evP
        have hPopR8 : ∀ (bVars : List String) (loc : Environment F Nat)
            {bs0 : List UInt8} {s0 : SourceValue F} (curVar : String),
            bVars ≠ [] →
            loc.find? (·.1 == "s") = some ("s", sPtr) →
            loc.find? (·.1 == "n") = some ("n", .field x) →
            loc.find? (·.1 == curVar) = some (curVar, s0) →
            ByteStreamRel hS bs0 s0 →
            ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
            ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
            ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
            EvalExprN wS dSub [] loc
              (elabNatExpr (CodecPrimSpec.popBytesE .field (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                (.letValue (.tuple [.bind "ok", .bind "rest"])
                  (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                  (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                     (.wildcard, .tuple [litE 0, vE "s"])]))))
              hS rS hS' →
            hS' = hS ∧ ∃ okF bsRes sRes, ByteStreamRel hS bsRes sRes ∧ rS = .tuple [.field okF, sRes] := by
          intro bVars
          induction bVars with
          | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
          | cons b rest ihR =>
            intro loc bs0 s0 curVar _ hSl0 hNl0 hCur hBS0 hSF hNF hRF evQ
            cases rest with
            | nil =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBR : "r8" ≠ b := fun h => hRF.1 (h ▸ List.mem_cons_self)
                      simp only [callE, subE, Aiur.Generic.Expr.map,
                        Aiur.Generic.Pattern.map, List.map] at evArmP
                      obtain ⟨vRec, hRec, bindsRec, evRec, hmRec, evMRec⟩ := evalExprN_let_inv_ab evArmP
                      obtain ⟨d1, vsub, vr8, _, _, hlt1, eSub, eR8, calRec⟩ :=
                        KernelPrimSpec.evalExprN_call2_inv evRec
                      obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl0]; rfl) eN'
                      simp only [litE, Aiur.Generic.Expr.map] at e8'
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBR)]; rfl) eR8
                      obtain ⟨rfl, ok1, bs1, s1, hBS1, rfl⟩ := ih d1 hlt1 htl calRec
                      simp [World.matchPattern, matchPatternWith, matchListWith, bind,
                        Except.bind, pure, Except.pure] at hmRec
                      subst hmRec
                      obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ :=
                        KernelPrimSpec.evalExprN_match_inv (by simpa using evMRec)
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evOk
                      rcases matchLitStep hselM with ⟨rfl, rfl⟩ | hselMW
                      · rw [List.nil_append] at evArmM
                        cases evArmM with
                        | tuple ha =>
                          rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                          cases hnil
                          simp only [litE, Aiur.Generic.Expr.map] at e0
                          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
                          exact ⟨rfl, 1, bs1, s1, hBS1, by simp⟩
                      · rcases Blake3Spec.selectArm_cons_inv hselMW with ⟨hmMW, rfl⟩ | ⟨_, hnilMW⟩
                        · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                            Except.ok.injEq, Option.some.injEq] at hmMW; subst hmMW
                          rw [List.nil_append] at evArmM
                          cases evArmM with
                          | tuple ha =>
                            rcases ha with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩
                            cases hnil
                            simp only [litE, Aiur.Generic.Expr.map] at e0
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS), hSl0]; rfl) e1
                            exact ⟨rfl, 0, bs, sPtr, hs, by simp⟩
                        · exact False.elim (Blake3Spec.selectArm_nil_inv hnilMW)
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
            | cons b2 rest2 =>
              simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                Aiur.Generic.Expr.map, List.map] at evQ
              obtain ⟨vL, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evQ
              cases evL with
              | load evC hget =>
                obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                cases hBS0 with
                | nil hgetN =>
                  simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                    subst hmN; rw [List.nil_append] at evArmP
                    exact hFail2 loc hS' hSl0 (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                | cons hgetC _ htl =>
                  simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                  rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                  · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                      Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                  · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                      subst hmC
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                      have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                      have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                      have hneBB : b ≠ b ++ "_r" := by
                        intro h; have := congrArg String.length h; simp at this
                      exact ihR _ (b ++ "_r") (by simp)
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl0])
                        (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                  beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl0])
                        (by simp [beq_eq_false_iff_ne.mpr hneBB])
                        htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                          fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                        ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                          fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                        evArmP
                    · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                        matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                        Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
        exact hPopR8 ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] l "s" (by simp)
          hSl hNl hSl hs (by decide) (by decide) (by decide) evP
      exact hPop8 [("n", .field x), ("s", sPtr)] (by simp) (by simp) evArm
    · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-! #### Unified Stage B `bound_call` Discharge (`bound_call_stageB_spec`) -/

set_option maxHeartbeats 800000 in
/-- **Unified Forward Stage B `bound_call` Theorem (`bound_call_stageB_spec`):**
discharges all 9 Stage B stream-typed bindings (`digest_to_stream`, `prepend_digest`,
`write_u32_le`, `read_tag0`, `read_tag2`, `read_tag4`, `read_addr32`, `read_bytes_slice`,
`skip_bytes_n` — both canonical and adapted monomorphic result structs) at exact depth
`dOrig = dOpt` (`+0` depth slack, `+0` ROM slack). -/
theorem bound_call_stageB_spec (fc : FieldCompatible F)
    {s : Generic.Source F} {wOpt wOrig : World F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {closed boundNames : List String}
    {f13Spec? : Option F13StageASpec} {sp : StageBSpec} {f : Fn}
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hHasRun : ∀ g ∈ fnsRun, WorldHasFn wOpt (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body))
    (hPrepOrig : ∀ args, args.length = sp.params.length →
      wOrig.prepare (qualified sp.fnName) args = .ok ([], sp.params.zip args, sp.virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt)
    (hCodecW : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : sp.kind.needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hSpChk : checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp = true)
    (hfMem : f ∈ lpOrig.program.functions)
    (hFnEq : f.name = sp.fnName)
    {d' : Nat} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt)
      (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evOpt : EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN wOrig d' (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  unfold checkStageBSpec at hSpChk
  simp only [Bool.and_eq_true] at hSpChk
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hOrigMatch⟩, hRunMatch⟩ := hSpChk
  have hFindOrig : lpOrig.program.functions.find? (·.name == sp.fnName) = some f := by
    rw [← hFnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hfMem
  rw [hFindOrig] at hOrigMatch
  cases hFindRun : fnsRun.find? (·.name == sp.fnName) with
  | none => rw [hFindRun] at hRunMatch; cases hRunMatch
  | some fRun =>
    rw [hFindRun] at hRunMatch
    cases hExp : sp.expectedRunBody with
    | none => rw [hExp] at hRunMatch; cases hRunMatch
    | some expBody =>
      rw [hExp] at hRunMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
      obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
      have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
      have hRunNm : fRun.name = sp.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
      have hwfRun : WorldHasFn wOpt (qualified sp.fnName) sp.params (qualifyExprF F expBody) := by
        have h := hHasRun fRun hRunMem
        rwa [hRunNm, hRunPs, hRunBody] at h
      rw [hFnEq] at evOpt ⊢
      obtain ⟨_, evRunBody⟩ := Backward.evalFnN_plain_inv hwfRun
        (by
          -- Every expectedRunBody is plain; we extract via evalFnN_inv directly below if needed
          rw [isPlainExpr_qualifyExprF]
          rcases sp with ⟨fnNm, ps, kind⟩
          dsimp only [StageBSpec.expectedRunBody] at hExp
          cases kind with
          | digestToStream dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | _⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | prependDigest dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | writeU32Le =>
            rcases ps with _ | ⟨wNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
          | readTag0 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              simp at hExp; subst hExp
              cases spT <;> cases hasF <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE, litE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readTag2 td? | readTag4 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              cases hasF <;> simp at hExp
              subst hExp
              cases spT <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readAddr32 ad? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases ad? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some ad =>
              rcases ad with ⟨en, mk, okK, wK⟩
              simp at hExp; subst hExp
              cases okK <;> cases wK <;>
                simp [stageBWrapBoolE, stageBWrapWords8E, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readBytesSlice bd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases bd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some bd =>
              rcases bd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms]
          | skipBytesN sd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases sd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some sd =>
              rcases sd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms])
        evOpt
      unfold checkStageBOrigSig at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOrigMatch
      obtain ⟨⟨⟨hOrigPs, hSafePs⟩, hNodupPs⟩, hSigMatch⟩ := hOrigMatch
      rcases sp with ⟨fnNm, ps, kind⟩
      dsimp only [StageBSpec.expectedRunBody, StageBSpec.virtualOrigBodyF] at hExp hPrepOrig hSigMatch hOrigPs hSafePs hNodupPs hwfRun evRunBody hBytesC hCodecW hCodecC hHF ⊢
      -- Dispatch on all 9 `StageBOpKind`s
      cases kind with
      | digestToStream dw =>
        rcases hFP : f.params with _ | ⟨⟨dNm, dT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        simp only [Option.some.injEq] at hExp; subst hExp
        obtain ⟨hDigChk, hResEq⟩ := hSigMatch
        have hSafeDw : safeStageBEnumName d dw.enumName = true := by
          unfold checkStageBDigestIn at hDigChk; simp only [Bool.and_eq_true] at hDigChk; exact hDigChk.1.1
        obtain ⟨_, hNoColDw, _, _⟩ := safeStageBEnumName_parts_ab hSafeDw
        have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOpt0, _ | _⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrig0, _ | _⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons _ hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRel0 hRelNil =>
        cases hRelNil
        have hqBody := qualifyExprF_stageBUnpackDigest (F := F) dw "d" (vE dNm)
          (fun ed => callE "BytesPrim::digest_to_stream" [ed]) hNoColDw
        have hqCall : qualifyExprF F (callE "BytesPrim::digest_to_stream"
            [.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map vE)]) =
            .call "BytesPrim::digest_to_stream" (some [])
              [.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)] := by
          have hq : qualifyName "BytesPrim::digest_to_stream" = "BytesPrim::digest_to_stream" := by decide
          simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            List.range_succ, List.range_zero, hq]; decide
        rw [hqBody, qualifyExprF_vE_ab, hqCall] at evRunBody
        obtain ⟨vsOpt, vsOrig, hLen8, hflVs, evCallOpt, mkOrig⟩ :=
          evalExprN_stageBUnpackDigest_inv_fwd (wOrig := wOrig) (dNm := dNm)
            (locOpt := [(dNm, aOpt0)]) (locOrig := [(dNm, aOrig0)])
            (kOrig := fun ed => vPrependDigest8F d ed (dataNilF d))
            hSafeDw (by simp) (by simp) hRel0 evRunBody
        rcases vsOpt with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen8; done)
        obtain ⟨dSub, vArr, hArr, hltD, evArr, calB⟩ := KernelPrimSpec.evalExprN_call1_inv evCallOpt
        simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
        obtain ⟨rfl, rfl⟩ := evalExprN_array8_vars_inv_ab
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
        obtain ⟨extOpt, ws, hWsEq, hBSOut⟩ := (hBytesC rfl).digest_to_stream calB.toEvalFn
        have hVsOptEq : [v0, v1, v2, v3, v4, v5, v6, v7] = ws.toList.map (fun w => .field (w.toNat : F)) := by
          simpa [BytesPrimSpec.digestWordsVal] using Value.tuple.inj hWsEq
        have hVsOrigEq : vsOrig = ws.toList.map (fun w => .field (w.toNat : F)) := by
          have h := streamValRel_list_eq_fields_ab (fs := ws.toList.map fun w => (w.toNat : F)) hflVs
            (by simpa [List.map_map, Function.comp_def] using hVsOptEq)
          simpa [List.map_map, Function.comp_def] using h
        have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
        have hBSApp : ByteStreamRel hOpt' ((Blake3.Pure.cvBytes ws).toList ++ []) rOpt := by
          simpa using hBSOut
        have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
        have evArrOrig : EvalExprN wOrig d' []
            (((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig ++ [(dNm, aOrig0)])
            (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var))
            hOrig (BytesPrimSpec.digestWordsVal ws) hOrig := by
          rw [hVsOrigEq]
          rcases hwl : ws.toList with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals try (have := congrArg List.length hwl; simp at this; done)
          simpa [BytesPrimSpec.digestWordsVal, hwl, List.range_succ, List.range_zero, List.zip] using
            evalExprN_array8_vars_mk_ab (w := wOrig) (d := d')
              (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp)
        obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
          evalExprN_vPrependDigest8F_fwd_shadow hDepthPos hTypedOrig hU8Orig evArrOrig hBSApp
            (fun locExt _ => evalExprN_construct_mk_ab .nil) .nil hshOpt'
        have hDLOut' : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig'
            (Blake3.Pure.cvBytes ws).toList vOutD := by simpa using hDLOut
        refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) (mkOrig hOrig' vOutD evPrepOrig),
          extOpt, extOrig, .byteList hBSOut hDLOut', ?_, hsh'⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
        exact .byteList hBSOut
      | prependDigest dw =>
        rcases hFP : f.params with _ | ⟨⟨dNm, dT⟩, _ | ⟨⟨tNm, tT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        simp only [Option.some.injEq] at hExp; subst hExp
        obtain ⟨⟨hDigChk, hTT⟩, hResEq⟩ := hSigMatch
        subst hTT
        have hSafeDw : safeStageBEnumName d dw.enumName = true := by
          unfold checkStageBDigestIn at hDigChk; simp only [Bool.and_eq_true] at hDigChk; exact hDigChk.1.1
        obtain ⟨_, hNoColDw, _, _⟩ := safeStageBEnumName_parts_ab hSafeDw
        have hNeDT : dNm ≠ tNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
        have hSafeT : safeStageBParamName tNm = true := by
          simp only [List.all_cons, Bool.and_eq_true] at hSafePs; exact hSafePs.2.1
        have hNotBpT : strHasPrefix "_bp_" tNm = false := by
          unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
          exact hSafeT.1.1.2
        have hNotSbT : strHasPrefix "_sb_" tNm = false := by
          unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
          exact hSafeT.1.1.1
        have hNeBp : ∀ sfx : String, tNm ≠ "_bp_d_" ++ sfx := fun sfx heq => by
          subst heq
          have : strHasPrefix "_bp_" ("_bp_d_" ++ sfx) = true := by
            unfold strHasPrefix; simp [String.toList_append]
          rw [this] at hNotBpT; cases hNotBpT
        have hBp0 : "_bp_d_0" ≠ tNm := Ne.symm (hNeBp "0")
        have hBp1 : "_bp_d_1" ≠ tNm := Ne.symm (hNeBp "1")
        have hBp2 : "_bp_d_2" ≠ tNm := Ne.symm (hNeBp "2")
        have hBp3 : "_bp_d_3" ≠ tNm := Ne.symm (hNeBp "3")
        have hBp4 : "_bp_d_4" ≠ tNm := Ne.symm (hNeBp "4")
        have hBp5 : "_bp_d_5" ≠ tNm := Ne.symm (hNeBp "5")
        have hBp6 : "_bp_d_6" ≠ tNm := Ne.symm (hNeBp "6")
        have hBp7 : "_bp_d_7" ≠ tNm := Ne.symm (hNeBp "7")
        have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOpt0, _ | ⟨aOptT, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrig0, _ | ⟨aOrigT, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons _ hTy1 =>
        cases hTy1 with | cons hTyT hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRel0 hRel1 =>
        cases hRel1 with | cons hRelT hRelNil =>
        cases hRelNil
        rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyT
        obtain ⟨tailBs, hBSTail, hDLTail⟩ := streamValRel_byteList_inv_ab hRelT hTyT
        have hqBody := qualifyExprF_stageBUnpackDigest (F := F) dw "d" (vE dNm)
          (fun ed => callE "BytesPrim::prepend_digest" [ed, vE tNm]) hNoColDw
        have hqCall : qualifyExprF F (callE "BytesPrim::prepend_digest"
            [.array (((List.range 8).map fun i => s!"_bp_{"d"}_{i}").map vE), vE tNm]) =
            .call "BytesPrim::prepend_digest" (some [])
              [.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var), .var tNm] := by
          have hq : qualifyName "BytesPrim::prepend_digest" = "BytesPrim::prepend_digest" := by decide
          simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
            List.range_succ, List.range_zero, hq]; decide
        rw [hqBody, qualifyExprF_vE_ab, hqCall] at evRunBody
        obtain ⟨vsOpt, vsOrig, hLen8, hflVs, evCallOpt, mkOrig⟩ :=
          evalExprN_stageBUnpackDigest_inv_fwd (wOrig := wOrig) (dNm := dNm)
            (locOpt := [(dNm, aOpt0), (tNm, aOptT)]) (locOrig := [(dNm, aOrig0), (tNm, aOrigT)])
            (kOrig := fun ed => vPrependDigest8F d ed (.var tNm))
            hSafeDw (by simp) (by simp) hRel0 evRunBody
        rcases vsOpt with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen8; done)
        obtain ⟨dSub, vArr, vTl', _, _, hltD, evArr, evTl, calB⟩ :=
          KernelPrimSpec.evalExprN_call2_inv evCallOpt
        simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr evTl
        obtain ⟨rfl, rfl⟩ := evalExprN_array8_vars_inv_ab
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
          (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
        have hLkTOpt : (("_bp_d_0", v0) :: ("_bp_d_1", v1) :: ("_bp_d_2", v2) :: ("_bp_d_3", v3) ::
            ("_bp_d_4", v4) :: ("_bp_d_5", v5) :: ("_bp_d_6", v6) :: ("_bp_d_7", v7) ::
            [(dNm, aOpt0), (tNm, aOptT)]).find? (·.1 == tNm) = some (tNm, aOptT) := by
          simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkTOpt evTl
        obtain ⟨extOpt, ws, hWsEq, hBSOut⟩ := (hBytesC rfl).prepend_digest hBSTail calB.toEvalFn
        have hVsOptEq : [v0, v1, v2, v3, v4, v5, v6, v7] = ws.toList.map (fun w => .field (w.toNat : F)) := by
          simpa [BytesPrimSpec.digestWordsVal] using Value.tuple.inj hWsEq
        have hVsOrigEq : vsOrig = ws.toList.map (fun w => .field (w.toNat : F)) := by
          have h := streamValRel_list_eq_fields_ab (fs := ws.toList.map fun w => (w.toNat : F)) hflVs
            (by simpa [List.map_map, Function.comp_def] using hVsOptEq)
          simpa [List.map_map, Function.comp_def] using h
        have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
        have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
        rcases hwl : ws.toList with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (have := congrArg List.length hwl; simp at this; done)
        have evArrOrig : EvalExprN wOrig d' []
            (((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig ++ [(dNm, aOrig0), (tNm, aOrigT)])
            (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var))
            hOrig (BytesPrimSpec.digestWordsVal ws) hOrig := by
          rw [hVsOrigEq]
          simpa [BytesPrimSpec.digestWordsVal, hwl, List.range_succ, List.range_zero, List.zip] using
            evalExprN_array8_vars_mk_ab (w := wOrig) (d := d')
              (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp)
        have hLkTOrig : ((((List.range 8).map fun i => s!"_bp_d_{i}").zip vsOrig) ++ [(dNm, aOrig0), (tNm, aOrigT)]).find?
            (·.1 == tNm) = some (tNm, aOrigT) := by
          have hB8 : ((List.range 8).map fun i => s!"_bp_d_{i}") =
              ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
          rw [hB8, hVsOrigEq, hwl]
          simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
        obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
          evalExprN_vPrependDigest8F_fwd_shadow hDepthPos hTypedOrig hU8Orig evArrOrig hBSOut
            (fun locExt hpres => .var (by rw [hpres tNm (by simp [hNotSbT])]; exact hLkTOrig))
            hDLTail hshOpt'
        refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) (mkOrig hOrig' vOutD evPrepOrig),
          extOpt, extOrig, .byteList hBSOut hDLOut, ?_, hsh'⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
        exact .byteList hBSOut
      | writeU32Le =>
        rcases hFP : f.params with _ | ⟨⟨wNm, wT⟩, _ | ⟨⟨tNm, tT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        simp only [Option.some.injEq] at hExp; subst hExp
        obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
        have hNeWT : wNm ≠ tNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
        have hSafeT : safeStageBParamName tNm = true := by
          simp only [List.all_cons, Bool.and_eq_true] at hSafePs; exact hSafePs.2.1
        have hNotSbT : strHasPrefix "_sb_" tNm = false := by
          unfold safeStageBParamName at hSafeT; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSafeT
          exact hSafeT.1.1.1
        have hTNeSb : ∀ sfx : String, tNm ≠ "_sb_u32" ++ sfx := by
          intro sfx heq; subst heq
          have : strHasPrefix "_sb_" ("_sb_u32" ++ sfx) = true := by
            unfold strHasPrefix; simp [String.toList_append]
          rw [this] at hNotSbT; cases hNotSbT
        have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptW, _ | ⟨aOptT, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigW, _ | ⟨aOrigT, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons _ hTy1 =>
        cases hTy1 with | cons hTyT hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelW hRel1 =>
        cases hRel1 with | cons hRelT hRelNil =>
        cases hRelNil
        rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyT
        obtain ⟨tailBs, hBSTail, hDLTail⟩ := streamValRel_byteList_inv_ab hRelT hTyT
        have hqCall : qualifyExprF F (callE "IxCodec::write_u32_le" [vE wNm, vE tNm]) =
            .call "IxCodec::write_u32_le" (some []) [.var wNm, .var tNm] := by
          have hq : qualifyName "IxCodec::write_u32_le" = "IxCodec::write_u32_le" := by decide
          simp [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq]
        rw [hqCall] at evRunBody
        obtain ⟨dSub, vW', vTl', _, _, hltD, evW, evTl, calW⟩ :=
          KernelPrimSpec.evalExprN_call2_inv evRunBody
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evW
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeWT]; rfl) evTl
        obtain ⟨n, hnLt, hWEq, extOpt, hBSOut⟩ := (hCodecC rfl).write_u32_le _ _ _ _ _ _ hBSTail calW.toEvalFn
        have hWOrigEq := streamValRel_field_inv_ab hRelW hWEq
        subst hWEq; subst hWOrigEq
        have hDepthPos : 0 < d' := Nat.lt_of_le_of_lt (Nat.zero_le _) hltD
        have hshOpt' : ShadowHeap d hOpt' hOrig := hsh.mono_opt extOpt
        have h0 : "_sb_u32_0" ≠ tNm := Ne.symm (hTNeSb "_0")
        have h1 : "_sb_u32_1" ≠ tNm := Ne.symm (hTNeSb "_1")
        have h2 : "_sb_u32_2" ≠ tNm := Ne.symm (hTNeSb "_2")
        have h3 : "_sb_u32_3" ≠ tNm := Ne.symm (hTNeSb "_3")
        have hw : "_sb_u32_w" ≠ tNm := Ne.symm (hTNeSb "_w")
        obtain ⟨vOutD, hOrig', extOrig, hDLOut, hsh', evPrepOrig⟩ :=
          evalExprN_vPrependWord4F_fwd_shadow (pfx := "_sb_u32")
            (locD := [(wNm, .field (n : F)), (tNm, aOrigT)])
            (wExpr := .var wNm) (tailExpr := .var tNm) hDepthPos hTypedOrig hU8Orig hnLt
            (.var (by simp)) hBSOut
            (.var (by simp [h0, h1, h2, h3, hw, hNeWT]))
            hDLTail hshOpt'
        refine ⟨vOutD, hOrig', EvalFnN.intro (hPrepOrig _ rfl) evPrepOrig,
          extOpt, extOrig, .byteList hBSOut hDLOut, ?_, hsh'⟩
        rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyD]
        exact .byteList hBSOut
      | readTag0 td? =>
        rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::read_tag0" = "IxCodec::read_tag0" := by decide
        cases td? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨rfl, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
          obtain ⟨rfl, rD, hrD, calOrig⟩ :=
            vCodec_read_tag0_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
          have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
              (absTyOfLower lpOrig.program.enums f.result) rOpt := by
            rw [hResEq]
            have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .named d.enumName []]) =
                .tuple [.pf, .pf, .pf, .enum d.enumName] := by
              simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
            rw [hTup]
            obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag0 _ _ _ _ _ hBS calT.toEvalFn
            cases hdec : CodecPrimSpec.decodeTagN0 bs with
            | none =>
              rw [hdec] at hCRes; subst hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
                .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
            | some p =>
              rcases p with ⟨v, restBs⟩; rw [hdec] at hCRes
              obtain ⟨_, restPtr, hBSR, rfl⟩ := hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
                .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
          have hinst : instanceName [] (vCodecQual d "read_tag0") (some []) = vCodecQual d "read_tag0" := by
            simp [instanceName, Instance.symbol]
          exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
        | some td =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨rfl, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              have hCData : ∃ tOk, c.fields =
                  (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
                   else [tOk, .field, .field, .named d.enumName []]) ∧
                  checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
                have hc := hEdMatch.2
                rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
                all_goals simp [hcf] at hc
                · cases t1 <;> cases t2 <;> simp at hc
                  obtain ⟨⟨hNF, hOk⟩, rfl⟩ := hc
                  exact ⟨t0, by simp [hNF], hOk⟩
                · cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
                  obtain ⟨⟨hHF', hOk⟩, rfl⟩ := hc
                  exact ⟨t0, by simp [hHF'], hOk⟩
              obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
              have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
                cases hk : td.okKind with
                | field => trivial
                | boolEnum bd =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqCont := qualifyExprF_stageBTagCont (F := F) td false
                (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
              have hqLet : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (callE "IxCodec::read_tag0" [vE sNm]) (stageBTagContE td false)) =
                  .letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                    (.call "IxCodec::read_tag0" (some []) [.var sNm]) (stageBTagContF td false) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
                  qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
              rw [hqLet] at evRunBody
              obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
              obtain ⟨rfl, rD, hrD, calOrig⟩ :=
                vCodec_read_tag0_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
              obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag0 _ _ _ _ _ hBS calT.toEvalFn
              have hResShape : ∃ okF loF hiF restBs sRestOpt vRestOrig,
                  vT = .tuple [.field okF, .field loF, .field hiF, sRestOpt] ∧
                  rD = .tuple [.field okF, .field loF, .field hiF, vRestOrig] ∧
                  ByteStreamRel h1 restBs sRestOpt ∧
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
                cases hdec : CodecPrimSpec.decodeTagN0 bs with
                | none =>
                  rw [hdec] at hCRes; subst hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, hnil⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd]
                  exact ⟨0, 0, 0, bs, _, _, rfl, rfl, hBS, r3.stream_inv_fwd fc hBS⟩
                | some p =>
                  rcases p with ⟨v, restBs⟩; rw [hdec] at hCRes
                  obtain ⟨_, restPtr, hBSR, rfl⟩ := hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, hnil⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd]
                  exact ⟨1, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r3.stream_inv_fwd fc hBSR⟩
              obtain ⟨okF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmT; subst hmT
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
                evalExprN_stageBTagCont_fwd
                  (locOrig := [("_c_ok", .field okF), ("_c_lo", .field loF), ("_c_hi", .field hiF),
                               ("_c_rest", vRestOrig), (sNm, aOrigS)])
                  (okF := okF) (loF := loF) (hiF := hiF)
                  (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
                  hCFields hOkRep (fun h => by cases h)
                  (by simp) (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
              have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "read_tag0") (some []) = vCodecQual d "read_tag0" := by
                simp [instanceName, Instance.symbol]
              have hmTOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (.tuple [.field okF, .field loF, .field hiF, vRestOrig]) =
                  .ok (some [("_c_ok", .field okF), ("_c_lo", .field loF), ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨rOrig, hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
                    hmTOrig (by simpa using evContOrig)),
                Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR
      | readTag2 td? =>
        rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::read_tag2" = "IxCodec::read_tag2" := by decide
        cases td? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨rfl, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
          obtain ⟨rfl, rD, hrD, calOrig⟩ :=
            vCodec_read_tag2_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
          have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
              (absTyOfLower lpOrig.program.enums f.result) rOpt := by
            rw [hResEq]
            have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .field, .named d.enumName []]) =
                .tuple [.pf, .pf, .pf, .pf, .enum d.enumName] := by
              simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
            rw [hTup]
            obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag2 _ _ _ _ _ hBS calT.toEvalFn
            cases hdec : CodecPrimSpec.decodeTagN2 bs with
            | none =>
              rw [hdec] at hCRes; subst hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
                .cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
            | some p =>
              rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
              obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
                .cons (valHasAbsTy2_field_ab _) <| .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
          have hinst : instanceName [] (vCodecQual d "read_tag2") (some []) = vCodecQual d "read_tag2" := by
            simp [instanceName, Instance.symbol]
          exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
        | some td =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨⟨rfl, hHasFl⟩, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          simp only [hHasFl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExp
          subst hExp
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              have hCData : ∃ tOk, c.fields =
                  (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
                   else [tOk, .field, .field, .named d.enumName []]) ∧
                  checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
                have hc := hEdMatch.2
                rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
                all_goals simp [hcf] at hc
                cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
                obtain ⟨hOk, rfl⟩ := hc
                exact ⟨t0, by simp [hHasFl], hOk⟩
              obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
              have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
                cases hk : td.okKind with
                | field => trivial
                | boolEnum bd =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqCont := qualifyExprF_stageBTagCont (F := F) td true
                (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
              have hqLet : qualifyExprF F (.letValue
                  (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (callE "IxCodec::read_tag2" [vE sNm]) (stageBTagContE td true)) =
                  .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                    (.call "IxCodec::read_tag2" (some []) [.var sNm]) (stageBTagContF td true) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
                  qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
              rw [hqLet] at evRunBody
              obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
              obtain ⟨rfl, rD, hrD, calOrig⟩ :=
                vCodec_read_tag2_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
              obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag2 _ _ _ _ _ hBS calT.toEvalFn
              have hResShape : ∃ okF flF loF hiF restBs sRestOpt vRestOrig,
                  vT = .tuple [.field okF, .field flF, .field loF, .field hiF, sRestOpt] ∧
                  rD = .tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig] ∧
                  ByteStreamRel h1 restBs sRestOpt ∧
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
                cases hdec : CodecPrimSpec.decodeTagN2 bs with
                | none =>
                  rw [hdec] at hCRes; subst hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
                  exact ⟨0, 0, 0, 0, bs, _, _, rfl, rfl, hBS, r4.stream_inv_fwd fc hBS⟩
                | some p =>
                  rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
                  obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
                  exact ⟨1, _, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r4.stream_inv_fwd fc hBSR⟩
              obtain ⟨okF, flF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmT; subst hmT
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
                evalExprN_stageBTagCont_fwd
                  (locOrig := [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                               ("_c_hi", .field hiF), ("_c_rest", vRestOrig), (sNm, aOrigS)])
                  (okF := okF) (loF := loF) (hiF := hiF)
                  (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
                  hCFields hOkRep (fun _ => ⟨hHasFl, flF, by simp, by simp⟩)
                  (by simp) (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
              have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "read_tag2") (some []) = vCodecQual d "read_tag2" := by
                simp [instanceName, Instance.symbol]
              have hmTOrig : wOrig.matchPattern [] hOrig
                  (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (.tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig]) =
                  .ok (some [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                             ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨rOrig, hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
                    hmTOrig (by simpa using evContOrig)),
                Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR
      | readTag4 td? =>
        rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::read_tag4" = "IxCodec::read_tag4" := by decide
        cases td? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨rfl, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
          obtain ⟨rfl, rD, hrD, calOrig⟩ :=
            vCodec_read_tag4_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
          have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
              (absTyOfLower lpOrig.program.enums f.result) rOpt := by
            rw [hResEq]
            have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .field, .field, .field, .named d.enumName []]) =
                .tuple [.pf, .pf, .pf, .pf, .enum d.enumName] := by
              simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
            rw [hTup]
            obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag4 _ _ _ _ _ hBS calT.toEvalFn
            cases hdec : CodecPrimSpec.decodeTagN4 bs with
            | none =>
              rw [hdec] at hCRes; subst hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <|
                .cons (valHasAbsTy2_field_ab 0) <| .cons (valHasAbsTy2_field_ab 0) <| .cons (.byteList hBS) .nil)
            | some p =>
              rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
              obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 1) <| .cons (valHasAbsTy2_field_ab _) <|
                .cons (valHasAbsTy2_field_ab _) <| .cons (valHasAbsTy2_field_ab _) <| .cons (.byteList hBSR) .nil)
          have hinst : instanceName [] (vCodecQual d "read_tag4") (some []) = vCodecQual d "read_tag4" := by
            simp [instanceName, Instance.symbol]
          exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
        | some td =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨⟨rfl, hHasFl⟩, hSafeTd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          simp only [hHasFl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExp
          subst hExp
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == td.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == td.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              have hCData : ∃ tOk, c.fields =
                  (if td.hasFlag then [tOk, .field, .field, .field, .named d.enumName []]
                   else [tOk, .field, .field, .named d.enumName []]) ∧
                  checkStageBBoolRep lpOrig.program.enums d td.okKind tOk = true := by
                have hc := hEdMatch.2
                rcases hcf : c.fields with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩⟩
                all_goals simp [hcf] at hc
                cases t1 <;> cases t2 <;> cases t3 <;> simp at hc
                obtain ⟨hOk, rfl⟩ := hc
                exact ⟨t0, by simp [hHasFl], hOk⟩
              obtain ⟨tOk, hCFields, hOkRep⟩ := hCData
              have hnoOk : match td.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
                cases hk : td.okKind with
                | field => trivial
                | boolEnum bd =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqCont := qualifyExprF_stageBTagCont (F := F) td true
                (safeStageBEnumName_parts_ab hSafeTd).2.1 hnoOk
              have hqLet : qualifyExprF F (.letValue
                  (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (callE "IxCodec::read_tag4" [vE sNm]) (stageBTagContE td true)) =
                  .letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                    (.call "IxCodec::read_tag4" (some []) [.var sNm]) (stageBTagContF td true) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_callE_ab, qualifyExprF_vE_ab,
                  qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map, hqC, hqCont]
              rw [hqLet] at evRunBody
              obtain ⟨vT, h1, bindsT, evT, hmT, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vS', _, hltD, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evT
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
              obtain ⟨rfl, rD, hrD, calOrig⟩ :=
                vCodec_read_tag4_fwd fc hNeCtor (hCodecW rfl) (hHF rfl) hU8Orig hVCOrig hBS hDL calT
              obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_tag4 _ _ _ _ _ hBS calT.toEvalFn
              have hResShape : ∃ okF flF loF hiF restBs sRestOpt vRestOrig,
                  vT = .tuple [.field okF, .field flF, .field loF, .field hiF, sRestOpt] ∧
                  rD = .tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig] ∧
                  ByteStreamRel h1 restBs sRestOpt ∧
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
                cases hdec : CodecPrimSpec.decodeTagN4 bs with
                | none =>
                  rw [hdec] at hCRes; subst hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
                  exact ⟨0, 0, 0, 0, bs, _, _, rfl, rfl, hBS, r4.stream_inv_fwd fc hBS⟩
                | some p =>
                  rcases p with ⟨fl, v, restBs⟩; rw [hdec] at hCRes
                  obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, hnil⟩⟩⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd, r1.field_inv_fwd, r2.field_inv_fwd, r3.field_inv_fwd]
                  exact ⟨1, _, _, _, restBs, restPtr, _, rfl, rfl, hBSR, r4.stream_inv_fwd fc hBSR⟩
              obtain ⟨okF, flF, loF, hiF, restBs, sRestOpt, vRestOrig, rfl, rfl, hBSR, hDLR⟩ := hResShape
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmT; subst hmT
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨rfl, rOrig, evContOrig, hRelR, hTyR⟩ :=
                evalExprN_stageBTagCont_fwd
                  (locOrig := [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                               ("_c_hi", .field hiF), ("_c_rest", vRestOrig), (sNm, aOrigS)])
                  (okF := okF) (loF := loF) (hiF := hiF)
                  (hHF rfl) (hCodecC rfl) hSafeTd hEnAnyD hFindEd hFindC
                  hCFields hOkRep (fun _ => ⟨hHasFl, flF, by simp, by simp⟩)
                  (by simp) (by simp) (by simp) (by simp)
                  (by simp) (by simp) (by simp) (by simp) hBSR hDLR evCont
              have hEnAnyTd : lpOrig.program.enums.any (·.name == td.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "read_tag4") (some []) = vCodecQual d "read_tag4" := by
                simp [instanceName, Instance.symbol]
              have hmTOrig : wOrig.matchPattern [] hOrig
                  (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
                  (.tuple [.field okF, .field flF, .field loF, .field hiF, vRestOrig]) =
                  .ok (some [("_c_ok", .field okF), ("_c_flag", .field flF), ("_c_lo", .field loF),
                             ("_c_hi", .field hiF), ("_c_rest", vRestOrig)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨rOrig, hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig))
                    hmTOrig (by simpa using evContOrig)),
                Heap.Extends.refl _, Heap.Extends.refl _, hRelR, ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyTd]; exact hTyR
      | readAddr32 ad? =>
        rcases hFP : f.params with _ | ⟨⟨sNm, sT⟩, _ | _⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hLenOpt : argsOpt.length = 1 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 1 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptS, _ | _⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigS, _ | _⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::read_addr32" = "IxCodec::read_addr32" := by decide
        cases ad? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨rfl, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vS', _, hltD, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
          obtain ⟨rfl, rD, hrD, calOrig⟩ :=
            vCodec_read_addr32_fwd fc hNeCtor (hCodecW rfl) hU8Orig hVCOrig hBS hDL calA
          have hTyR : ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
              (absTyOfLower lpOrig.program.enums f.result) rOpt := by
            rw [hResEq]
            have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .array .field 8, .named d.enumName []]) =
                .tuple [.pf, .pf, .enum d.enumName] := by
              simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
            rw [hTup]
            obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_addr32 _ _ _ _ _ hBS calA.toEvalFn
            cases hdec : CodecPrimSpec.decodeAddr32 bs with
            | none =>
              rw [hdec] at hCRes; subst hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 0) <|
                .cons (by simpa [List.replicate] using valHasAbsTy2_array8_fields_ab (d := d) (enums := lpOrig.program.enums) (closed := closed) (hOpt := hOpt') (xs := List.replicate 8 (0 : F))) <|
                .cons (.byteList hBS) .nil)
            | some p =>
              rcases p with ⟨ws, restBs⟩; rw [hdec] at hCRes
              obtain ⟨_, _, restPtr, hBSR, rfl⟩ := hCRes
              exact .tuple (.cons (valHasAbsTy2_field_ab 1) <|
                .cons valHasAbsTy2_array8_fields_ab <|
                .cons (.byteList hBSR) .nil)
          have hinst : instanceName [] (vCodecQual d "read_addr32") (some []) = vCodecQual d "read_addr32" := by
            simp [instanceName, Instance.symbol]
          exact ⟨rD, hOrig, EvalFnN.intro (hPrepOrig _ rfl) (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _, hrD.toStreamValRel, hTyR, hsh⟩
        | some ad =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨rfl, hSafeAd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          obtain ⟨hneAd, hNoColAd, hQAdNeD, hQAdNeBS⟩ := safeStageBEnumName_parts_ab hSafeAd
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == ad.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == ad.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tW, _ | ⟨tR, _ | _⟩⟩⟩
              all_goals simp [hcf] at hEdMatch
              obtain ⟨⟨hOkRep, hWRep⟩, rfl⟩ := hEdMatch.2
              have hnoOk : match ad.okKind with | .field => True | .boolEnum bd => hasDoubleColon bd.enumName.toList = false := by
                cases hk : ad.okKind with
                | field => trivial
                | boolEnum bd =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hnoW : match ad.wordsKind with | .array8 => True | .digestStruct dd => hasDoubleColon dd.enumName.toList = false := by
                cases hk : ad.wordsKind with
                | array8 => trivial
                | digestStruct dd =>
                  rw [hk] at hWRep; unfold checkStageBWords8Rep at hWRep; simp only [Bool.and_eq_true] at hWRep
                  exact (safeStageBEnumName_parts_ab hWRep.1.1).2.1
              have hqOk := qualifyExprF_stageBWrapBool (F := F) ad.okKind (vE "_c_ok") hnoOk
              rw [qualifyExprF_vE_ab] at hqOk
              have hqW := qualifyExprF_stageBWrapWords8 (F := F) ad.wordsKind "_c_ws" hnoW
              have hqAd := qualifyName_eq_qualified_of_noColon_ab hNoColAd
              have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
                  (callE "IxCodec::read_addr32" [vE sNm]) <|
                  letE "_c_ok_b" (stageBWrapBoolE ad.okKind (vE "_c_ok")) <|
                  letE "_c_ws_w" (stageBWrapWords8E ad.wordsKind "_c_ws") <|
                  letE "_c_rest_w" (vE "_c_rest") <|
                  .construct ad.enumName (some []) ad.mkCtor [vE "_c_ok_b", vE "_c_ws_w", vE "_c_rest_w"]) =
                  (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
                    (.call "IxCodec::read_addr32" (some []) [.var sNm]) <|
                  .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
                  .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
                  .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
                  .construct (qualified ad.enumName) (some []) ad.mkCtor
                    [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
                  qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
                  Aiur.Generic.Pattern.map, List.map, hqC, hqAd, hqOk, hqW]
              rw [hqBody] at evRunBody
              obtain ⟨vA, h1, bindsA, evA, hmA, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vS', _, hltD, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evA
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
              obtain ⟨rfl, rD, hrD, calOrig⟩ :=
                vCodec_read_addr32_fwd fc hNeCtor (hCodecW rfl) hU8Orig hVCOrig hBS hDL calA
              obtain ⟨_, hCRes⟩ := (hCodecC rfl).read_addr32 _ _ _ _ _ hBS calA.toEvalFn
              have hResShape : ∃ (okF : F) (fs : List F) (restBs : List UInt8)
                  (sRestOpt vRestOrig : SourceValue F),
                  fs.length = 8 ∧
                  vA = .tuple [.field okF, .tuple (fs.map .field), sRestOpt] ∧
                  rD = .tuple [.field okF, .tuple (fs.map .field), vRestOrig] ∧
                  ByteStreamRel h1 restBs sRestOpt ∧
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig restBs vRestOrig := by
                have hRelFs : ∀ {fs : List F} {uD : SourceValue F},
                    CodecValRel d h1 hOrig (.tuple (fs.map .field)) uD → uD = .tuple (fs.map .field) := by
                  intro fs uD h
                  exact (codecValRel_eq_of_fieldOnly_left (by simp [valIsFieldOnly, List.map_map]) h).symm
                cases hdec : CodecPrimSpec.decodeAddr32 bs with
                | none =>
                  rw [hdec] at hCRes; subst hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, hnil⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd]
                  have hrep : List.replicate 8 (Value.field (0 : F) : SourceValue F) =
                      (List.replicate 8 (0 : F)).map Value.field := by simp [List.replicate]
                  rw [hrep] at r1 ⊢
                  rw [hRelFs r1]
                  exact ⟨0, List.replicate 8 0, bs, _, _, rfl, rfl, rfl, hBS, r2.stream_inv_fwd fc hBS⟩
                | some p =>
                  rcases p with ⟨ws, restBs⟩; rw [hdec] at hCRes
                  obtain ⟨hlenW, _, restPtr, hBSR, rfl⟩ := hCRes
                  cases hrD with
                  | stream hBS' _ => cases hBS'
                  | tuple hfl =>
                  rcases hfl with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, hnil⟩⟩⟩; cases hnil
                  rw [r0.field_inv_fwd]
                  rw [hRelFs r1]
                  exact ⟨1, _, restBs, restPtr, _, by simpa using hlenW,
                    rfl, rfl, hBSR, r2.stream_inv_fwd fc hBSR⟩
              obtain ⟨okF, fs, restBs, sRestOpt, vRestOrig, hLenFs, rfl, rfl, hBSR, hDLR⟩ := hResShape
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmA; subst hmA
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
              obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
                evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
                  (closed := closed)
                  (locOrig := [("_c_ok", .field okF), ("_c_ws", .tuple (fs.map .field)),
                               ("_c_rest", vRestOrig), (sNm, aOrigS)])
                  (okF := okF) hOkRep (by simp) (by simp) evOkB
              obtain ⟨vWsW, _, evWsW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
              obtain ⟨rfl, evWsWOrig, hRelWsW, hTyWsW⟩ :=
                evalExprN_stageBWrapWords8_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
                  (closed := closed)
                  (locOrig := [("_c_ok_b", vOkB), ("_c_ok", .field okF),
                               ("_c_ws", .tuple (fs.map .field)), ("_c_rest", vRestOrig), (sNm, aOrigS)])
                  (fs := fs) hWRep hLenFs (by simp) (by simp) evWsW
              obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
              obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
              rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
              have hEnAnyAd : lpOrig.program.enums.any (·.name == ad.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "read_addr32") (some []) = vCodecQual d "read_addr32" := by
                simp [instanceName, Instance.symbol]
              have hmAOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
                  (.tuple [.field okF, .tuple (fs.map .field), vRestOrig]) =
                  .ok (some [("_c_ok", .field okF), ("_c_ws", .tuple (fs.map .field)), ("_c_rest", vRestOrig)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨.construct (qualified ad.enumName) ad.mkCtor [vOkB, vWsW, vRestOrig], hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) .nil) (by rw [hinst]; exact calOrig)) hmAOrig
                    (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                      (evalExprN_let_bind_mk_ab (by simpa using evWsWOrig)
                        (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                          (evalExprN_construct_mk_ab
                            (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                             .cons (.var (by simp)) .nil)))))),
                Heap.Extends.refl _, Heap.Extends.refl _,
                .construct hQAdNeD hQAdNeBS (.cons hRelOkB <| .cons hRelWsW <| .cons (.byteList hBSR hDLR) .nil),
                ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyAd]
              exact .enum hneAd hFindEd hFindC (by
                simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
                exact .cons hTyOkB <| .cons hTyWsW <| .cons (.byteList hBSR) .nil)
      | readBytesSlice bd? =>
        rcases hFP : f.params with _ | ⟨⟨nNm, nT⟩, _ | ⟨⟨sNm, sT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hNeNS : nNm ≠ sNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
        have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptN, _ | ⟨aOptS, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigN, _ | ⟨aOrigS, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyN hTy1 =>
        cases hTy1 with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelN hRel1 =>
        cases hRel1 with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::read_bytes_slice" = "IxCodec::read_bytes_slice" := by decide
        -- Helper: forward lockstep for `IxCodec::read_bytes_slice` on ANY `vNOpt`/`vNOrig` related by `StreamValRel`
        have hSliceCall : ∀ {dSub : Nat} {vNOpt vNOrig sPtr vD rS : SourceValue F}
            {bs : List UInt8} {hS hS' hD : Heap F},
            StreamValRel d hS hD vNOpt vNOrig →
            ByteStreamRel hS bs sPtr →
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
            ShadowHeap d hS hD →
            EvalFnN wOpt dSub "IxCodec::read_bytes_slice" [vNOpt, sPtr] hS rS hS' →
            ∃ okF sSlS vSlD sResS vResD bsSl bsRes hD',
              rS = .tuple [.field okF, sSlS, sResS] ∧
              Heap.Extends hS hS' ∧ Heap.Extends hD hD' ∧
              ByteStreamRel hS' bsSl sSlS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsSl vSlD ∧
              ByteStreamRel hS' bsRes sResS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD' bsRes vResD ∧
              ShadowHeap d hS' hD' ∧
              EvalFnN wOrig dSub (vCodecQual d "read_bytes_slice") [vNOrig, vD] hD
                (.tuple [.field okF, vSlD, vResD]) hD' := by
          intro dSub vNOpt vNOrig sPtr vD rS bs hS hS' hD hRN hBS0 hDL0 hsh0 evS0
          cases hVN : vNOpt with
          | field x =>
            rw [hVN] at hRN evS0
            have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
            exact vCodec_read_bytes_slice_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 hsh0 evS0
          | ptr _ _ | tuple _ | construct _ _ _ =>
            -- Non-field `n`: neither `vNOpt` nor `vNOrig` matches literals 0..7; both hit wildcard `_`,
            -- and if `bs.length ≥ 8`, `evalBinOp .sub vNOpt (.field 8)` fails — so `bs.length < 8`!
            have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := by rw [hVN]; intro c h; cases h
            have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
              intro c heq; subst heq; rw [hVN] at hRN
              cases hRN with | byteList _ hdl => cases hdl
            have hfnS : WorldHasFn wOpt "IxCodec::read_bytes_slice" ["n", "s"]
                (elabNatExpr (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) :=
              (hCodecW rfl).hasFn _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
            have hplainS : isPlainExpr (elabNatExpr (F := F)
                (CodecPrimSpec.codecReadBytesSliceBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
              rw [elabNatExpr, isPlainExpr_map]; rfl
            obtain ⟨_, bodyS⟩ := Backward.evalFnN_plain_inv hfnS hplainS evS0
            simp only [CodecPrimSpec.codecReadBytesSliceBody, matchE, vE, litE, subE, callE, elabNatExpr,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at bodyS
            obtain ⟨vn, _, _, _, evN, hselS, evArmS⟩ := KernelPrimSpec.evalExprN_match_inv bodyS
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
            have hSkipLit : ∀ {v : SourceValue F} {c : F} {eA : Aiur.Generic.Expr F} {rest}
                {w : World F} {h : Heap F},
                (∀ k : F, v ≠ .field k) →
                SourceSemantics.selectArm w [] h v ((.literal c, eA) :: rest) =
                SourceSemantics.selectArm w [] h v rest := by
              intro v c eA rest w h hnf
              have hm : w.matchPattern [] h (.literal c) v = .ok none := by
                cases hv : v with
                | field k => exact False.elim (hnf k hv)
                | ptr _ _ | tuple _ | construct _ _ _ =>
                  simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
              simp [SourceSemantics.selectArm, hm, bind, Except.bind]
            rw [hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
                hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
                hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt] at hselS
            rcases Blake3Spec.selectArm_cons_inv hselS with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
              rw [List.nil_append] at evArmS
              -- Invert `popBytesE` on 8 bytes: continuation is impossible because `subE (vE "n") 8` fails!
              have hPopFail : ∀ (bVars : List String) (loc : Environment F Nat)
                  {bs1 : List UInt8} {s1 : SourceValue F} (curVar : String),
                  bVars ≠ [] →
                  loc.find? (·.1 == "s") = some ("s", sPtr) →
                  loc.find? (·.1 == "n") = some ("n", vNOpt) →
                  loc.find? (·.1 == curVar) = some (curVar, s1) →
                  ByteStreamRel hS bs1 s1 →
                  ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
                  ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
                  ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
                  EvalExprN wOpt dSub [] loc
                    (elabNatExpr (CodecPrimSpec.popBytesE .field
                      (.tuple [litE 0, CodecPrimSpec.listNilE .field, vE "s"]) bVars (vE curVar) "r8"
                      (.letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
                        (callE ("IxCodec::" ++ "read_bytes_slice") [subE (vE "n") (litE 8), vE "r8"])
                        (matchE (vE "ok")
                          [(.literal 1, .tuple [litE 1, CodecPrimSpec.consVarsE .field ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "tl"), vE "rest"]),
                           (.wildcard, .tuple [litE 0, vE "tl", vE "s"])]))))
                    hS rS hS' →
                  bs1.length < bVars.length ∧
                  ∃ emptyPtr, Heap.Extends hS hS' ∧ ByteStreamRel hS' [] emptyPtr ∧
                    rS = .tuple [.field 0, emptyPtr, sPtr] := by
                intro bVars
                induction bVars with
                | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
                | cons b rest ihP =>
                  intro loc bs1 s1 curVar _ hSl hNl hCur hBS1 hSF hNF hRF evP
                  have hFailStep : ∀ (evF : EvalExprN wOpt dSub [] loc
                      (elabNatExpr (.tuple [litE 0, CodecPrimSpec.listNilE .field, vE "s"])) hS rS hS'),
                      ∃ emptyPtr, Heap.Extends hS hS' ∧ ByteStreamRel hS' [] emptyPtr ∧
                        rS = .tuple [.field 0, emptyPtr, sPtr] := by
                    intro evF
                    simp only [CodecPrimSpec.listNilE, litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
                    cases evF with
                    | tuple ha =>
                      rcases ha with _ | ⟨e0, _ | ⟨eNil, _ | ⟨eS, hnil⟩⟩⟩; cases hnil
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                      cases eNil with
                      | store evC =>
                        cases evC with
                        | construct haN =>
                          cases haN
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hSl eS
                          have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
                            Blake3Spec.byteStreamEnum_inst
                          simp only [hinst]
                          exact ⟨_, Heap.Extends.snoc _ _,
                            ByteStreamRel.allocNil (F := F) _, by simp⟩
                  cases rest with
                  | nil =>
                    simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                      Aiur.Generic.Expr.map, List.map] at evP
                    obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
                    cases evL with
                    | load evC hget =>
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                      cases hBS1 with
                      | nil hgetN =>
                        simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                          subst hmN; rw [List.nil_append] at evArmP
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, CodecPrimSpec.listNilE, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                      | cons hgetC _ htl =>
                        simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                        · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                            subst hmC
                            have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                            simp only [callE, subE, Aiur.Generic.Expr.map,
                              Aiur.Generic.Pattern.map, List.map] at evArmP
                            obtain ⟨_, _, _, evRec, _, _⟩ := evalExprN_let_inv_ab evArmP
                            obtain ⟨_, _, _, _, _, _, eSub, _, _⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
                            obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl]; rfl) eN'
                            simp only [litE, Aiur.Generic.Expr.map] at e8'
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                            cases hVN; simp [evalBinOp] at hopSub
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
                  | cons b2 rest2 =>
                    simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                      Aiur.Generic.Expr.map, List.map] at evP
                    obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
                    cases evL with
                    | load evC hget =>
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                      cases hBS1 with
                      | nil hgetN =>
                        simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                          subst hmN; rw [List.nil_append] at evArmP
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, CodecPrimSpec.listNilE, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                      | cons hgetC _ htl =>
                        simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                        · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                            subst hmC
                            have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                            have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                            have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                            have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                            have hneBB : b ≠ b ++ "_r" := by
                              intro h; have := congrArg String.length h; simp at this
                            obtain ⟨hltTl, hres⟩ := ihP _ (b ++ "_r") (by simp)
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                        beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl])
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                        beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl])
                              (by simp [beq_eq_false_iff_ne.mpr hneBB])
                              htl
                              ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                                fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                              ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                                fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                              ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                                fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                              evArmP
                            exact ⟨by simp only [List.length_cons] at hltTl ⊢; omega, hres⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
              obtain ⟨hlt8, emptyPtr, extS, hBSEmpty, rfl⟩ :=
                hPopFail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] [("n", vNOpt), ("s", sPtr)] "s"
                  (by simp) (by simp) (by simp) (by simp) hBS0 (by decide) (by decide) (by decide) evArmS
              -- Build matching short-stream failure on `wOrig` (`vCodecQual d "read_bytes_slice"`)
              have hBuildPopShort : ∀ (bVars : List String) (loc : Environment F Nat)
                  {bs1 : List UInt8} {v1 : SourceValue F} (curVar : String)
                  (failD contD : Aiur.Generic.Expr F),
                  bs1.length < bVars.length →
                  loc.find? (·.1 == "s") = some ("s", vD) →
                  loc.find? (·.1 == curVar) = some (curVar, v1) →
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs1 v1 →
                  ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ (∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") ∧ ∀ b ∈ bVars, b ≠ "_v_p") →
                  (∀ l1, l1.find? (·.1 == "s") = some ("s", vD) →
                    EvalExprN wOrig dSub [] l1 failD hD
                      (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD) →
                  EvalExprN wOrig dSub [] loc (popDBytesF d failD bVars (.var curVar) "r8" contD) hD
                    (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD := by
                intro bVars
                induction bVars with
                | nil => intro _ _ _ _ _ _ hlt; simp at hlt
                | cons b rest ihD =>
                  intro loc bs1 v1 curVar failD contD hlt hSl hCur hDL1 hSF hFailD
                  have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
                    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                  cases rest with
                  | nil =>
                    cases hDL1 with
                    | nil =>
                      simp only [popDBytesF, popDOneF]
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.nilCtor [])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind "r8") (.load (.var "_v_p")) contD) ] = .ok (some ([], failD)) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
                    | cons _ _ => simp at hlt
                  | cons b2 rest2 =>
                    cases hDL1 with
                    | nil =>
                      simp only [popDBytesF, popDOneF]
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.nilCtor [])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                          .ok (some ([], failD)) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
                    | @cons hd tl addr tailV hget htl =>
                      simp only [popDBytesF, popDOneF]
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2.1 b (by simp [List.dropLast])
                      have htyTail : tailV.type = .enum (qualified d.enumName) := by
                        cases htl <;> simp
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.consCtor [.field (hd.toNat : F), .ptr (.enum (qualified d.enumName)) addr])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                          .ok (some ([(b, .field (hd.toNat : F)), ("_v_p", .ptr (.enum (qualified d.enumName)) addr)],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD))) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      have hneBVp : b ≠ "_v_p" := hSF.2.2.2 b List.mem_cons_self
                      refine .matchValue (.var hCur) hsel
                        (evalExprN_let_bind_mk_ab
                          (.load (.var (by simp [hneBVp]; rfl))
                            (by simp [loadValue, hget, htyTail, bind, Except.bind, pure, Except.pure]; rfl)) ?_)
                      exact ihD _ (b ++ "_r") failD contD (by simp only [List.length_cons] at hlt ⊢; omega)
                        (by simp [Ne.symm hneBRS, Ne.symm hneBS, hSl])
                        (by simp) htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2.1 y (by simp [List.dropLast, hy]),
                          fun y hy => hSF.2.2.2 y (List.mem_cons_of_mem _ hy)⟩ hFailD
              have hprepVC : wOrig.prepare (vCodecQual d "read_bytes_slice") [vNOrig, vD] =
                  .ok ([], [("n", vNOrig), ("s", vD)], vCodecReadBytesSliceBodyF d) :=
                hVCOrig.prep (vCodecQual d "read_bytes_slice", ["n", "s"], vCodecReadBytesSliceBodyF d)
                  (by simp [vCodecFns]) [vNOrig, vD] rfl
              have hnoLit : ∀ (c : F), wOrig.matchPattern [] hD (.literal c) vNOrig = .ok none := by
                intro c; cases hv : vNOrig with
                | field k => exact False.elim (hNotFieldOrig k hv)
                | ptr _ _ | tuple _ | construct _ _ _ =>
                  simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
              have hSkipOrig : ∀ {c : F} {eA : Aiur.Generic.Expr F} {rest},
                  SourceSemantics.selectArm wOrig [] hD vNOrig ((.literal c, eA) :: rest) =
                  SourceSemantics.selectArm wOrig [] hD vNOrig rest := by
                intro c eA rest
                simp [SourceSemantics.selectArm, hnoLit c, bind, Except.bind]
              have evBodyOrig : EvalExprN wOrig dSub [] [("n", vNOrig), ("s", vD)]
                  (vCodecReadBytesSliceBodyF d) hD
                  (.tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], vD]) hD := by
                unfold vCodecReadBytesSliceBodyF
                refine .matchValue (.var (by simp; rfl)) (bindings := []) (by
                  rw [hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig]
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]; rfl) ?_
                rw [List.nil_append]
                exact hBuildPopShort ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
                  [("n", vNOrig), ("s", vD)] "s" _ _ (by simpa using hlt8) (by simp) (by simp) hDL0
                  (by decide) (fun l1 hSl1 =>
                    .tuple (.cons .literal (.cons (evalExprN_construct_mk_ab .nil) (.cons (.var hSl1) .nil))))
              exact ⟨0, emptyPtr, .construct (qualified d.enumName) d.nilCtor [], sPtr, vD, [], bs, hD,
                rfl, extS, Heap.Extends.refl _, hBSEmpty, .nil, hBS0.mono extS, hDL0,
                hsh0.mono_opt extS, EvalFnN.intro hprepVC evBodyOrig⟩
            · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
        cases bd? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSl⟩ :=
            KernelPrimSpec.evalExprN_call2_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
          obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hOrig', rfl, extOpt, extOrig,
            hBSSl, hDLSl, hBSRes, hDLRes, hsh', calOrig⟩ :=
            hSliceCall hRelN hBS hDL hsh calSl
          have hinst : instanceName [] (vCodecQual d "read_bytes_slice") (some []) = vCodecQual d "read_bytes_slice" := by
            simp [instanceName, Instance.symbol]
          have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .named d.enumName [], .named d.enumName []]) =
              .tuple [.pf, .enum d.enumName, .enum d.enumName] := by
            simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
          refine ⟨.tuple [.field okF, vSlD, vResD], hOrig',
            EvalFnN.intro (hPrepOrig _ rfl)
              (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                (by rw [hinst]; exact calOrig)),
            extOpt, extOrig,
            .tuple (.cons (.field okF) <| .cons (.byteList hBSSl hDLSl) <| .cons (.byteList hBSRes hDLRes) .nil),
            ?_, hsh'⟩
          rw [hResEq, hTup]
          exact .tuple (.cons (valHasAbsTy2_field_ab okF) <| .cons (.byteList hBSSl) <| .cons (.byteList hBSRes) .nil)
        | some bd =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨⟨rfl, rfl⟩, hSafeBd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          obtain ⟨hneBd, hNoColBd, hQBdNeD, hQBdNeBS⟩ := safeStageBEnumName_parts_ab hSafeBd
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == bd.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == bd.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tSl, _ | ⟨tR, _ | _⟩⟩⟩
              all_goals simp [hcf] at hEdMatch
              obtain ⟨⟨hOkRep, rfl⟩, rfl⟩ := hEdMatch.2
              have hnoOk : match bd.okKind with | .field => True | .boolEnum be => hasDoubleColon be.enumName.toList = false := by
                cases hk : bd.okKind with
                | field => trivial
                | boolEnum be =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqOk := qualifyExprF_stageBWrapBool (F := F) bd.okKind (vE "_c_ok") hnoOk
              rw [qualifyExprF_vE_ab] at hqOk
              have hqBd := qualifyName_eq_qualified_of_noColon_ab hNoColBd
              have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
                  (callE "IxCodec::read_bytes_slice" [vE nNm, vE sNm]) <|
                  letE "_c_ok_b" (stageBWrapBoolE bd.okKind (vE "_c_ok")) <|
                  letE "_c_sl_w" (vE "_c_sl") <|
                  letE "_c_rest_w" (vE "_c_rest") <|
                  .construct bd.enumName (some []) bd.mkCtor [vE "_c_ok_b", vE "_c_sl_w", vE "_c_rest_w"]) =
                  (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
                    (.call "IxCodec::read_bytes_slice" (some []) [.var nNm, .var sNm]) <|
                  .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
                  .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
                  .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
                  .construct (qualified bd.enumName) (some []) bd.mkCtor
                    [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
                  qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
                  Aiur.Generic.Pattern.map, List.map, hqC, hqBd, hqOk]
              rw [hqBody] at evRunBody
              obtain ⟨vSl, h1, bindsSl, evSl, hmSl, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSl⟩ :=
                KernelPrimSpec.evalExprN_call2_inv evSl
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
              obtain ⟨okF, sSlS, vSlD, sResS, vResD, bsSl, bsRes, hOrig', rfl, extOpt, extOrig,
                hBSSl, hDLSl, hBSRes, hDLRes, hsh', calOrig⟩ :=
                hSliceCall hRelN hBS hDL hsh calSl
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmSl; subst hmSl
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
              obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
                evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
                  (closed := closed)
                  (locOrig := [("_c_ok", .field okF), ("_c_sl", vSlD), ("_c_rest", vResD),
                               (nNm, aOrigN), (sNm, aOrigS)])
                  (okF := okF) hOkRep (by simp) (by simp) evOkB
              obtain ⟨vSlW, _, evSlW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evSlW
              obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
              obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
              rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
              have hEnAnyBd : lpOrig.program.enums.any (·.name == bd.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "read_bytes_slice") (some []) = vCodecQual d "read_bytes_slice" := by
                simp [instanceName, Instance.symbol]
              have hmSlOrig : wOrig.matchPattern [] hOrig' (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
                  (.tuple [.field okF, vSlD, vResD]) =
                  .ok (some [("_c_ok", .field okF), ("_c_sl", vSlD), ("_c_rest", vResD)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨.construct (qualified bd.enumName) bd.mkCtor [vOkB, vSlD, vResD], hOrig',
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                    (by rw [hinst]; exact calOrig)) hmSlOrig
                    (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                      (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                        (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                          (evalExprN_construct_mk_ab
                            (.cons (.var (by simp)) <| .cons (.var (by simp)) <|
                             .cons (.var (by simp)) .nil)))))),
                extOpt, extOrig,
                .construct hQBdNeD hQBdNeBS
                  (.cons hRelOkB <| .cons (.byteList hBSSl hDLSl) <| .cons (.byteList hBSRes hDLRes) .nil),
                ?_, hsh'⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnyBd]
              exact .enum hneBd hFindEd hFindC (by
                simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
                exact .cons hTyOkB <| .cons (.byteList hBSSl) <| .cons (.byteList hBSRes) .nil)
      | skipBytesN sd? =>
        rcases hFP : f.params with _ | ⟨⟨nNm, nT⟩, _ | ⟨⟨sNm, sT⟩, _ | _⟩⟩ <;> simp [hFP] at hSigMatch
        rw [hFP] at hOrigPs hTyArgs; simp only [List.map_cons, List.map_nil] at hOrigPs hTyArgs
        subst hOrigPs
        have hNeNS : nNm ≠ sNm := by simp only [List.nodup_cons, List.mem_singleton] at hNodupPs; exact hNodupPs.1
        have hLenOpt : argsOpt.length = 2 := hTyArgs.length_eq.symm
        have hLenOrig : argsOrig.length = 2 := hRelArgs.length_eq.symm.trans hLenOpt
        rcases argsOpt with _ | ⟨aOptN, _ | ⟨aOptS, _ | _⟩⟩ <;> try (simp at hLenOpt; done)
        rcases argsOrig with _ | ⟨aOrigN, _ | ⟨aOrigS, _ | _⟩⟩ <;> try (simp at hLenOrig; done)
        cases hTyArgs with | cons hTyN hTy1 =>
        cases hTy1 with | cons hTyS hTyNil =>
        cases hTyNil
        cases hRelArgs with | cons hRelN hRel1 =>
        cases hRel1 with | cons hRelS hRelNil =>
        cases hRelNil
        have hqC : qualifyName "IxCodec::skip_bytes_n" = "IxCodec::skip_bytes_n" := by decide
        -- Helper: forward lockstep for `IxCodec::skip_bytes_n` on ANY `vNOpt`/`vNOrig` related by `StreamValRel`
        have hSkipCall : ∀ {dSub : Nat} {vNOpt vNOrig sPtr vD rS : SourceValue F}
            {bs : List UInt8} {hS hS' hD : Heap F},
            StreamValRel d hS hD vNOpt vNOrig →
            ByteStreamRel hS bs sPtr →
            DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs vD →
            EvalFnN wOpt dSub "IxCodec::skip_bytes_n" [vNOpt, sPtr] hS rS hS' →
            hS' = hS ∧ ∃ okF sResS vResD bsRes,
              rS = .tuple [.field okF, sResS] ∧
              ByteStreamRel hS bsRes sResS ∧
              DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bsRes vResD ∧
              EvalFnN wOrig dSub (vCodecQual d "skip_bytes_n") [vNOrig, vD] hD
                (.tuple [.field okF, vResD]) hD := by
          intro dSub vNOpt vNOrig sPtr vD rS bs hS hS' hD hRN hBS0 hDL0 evS0
          cases hVN : vNOpt with
          | field x =>
            rw [hVN] at hRN evS0
            have hOrigEq := streamValRel_field_inv_ab hRN rfl; subst hOrigEq
            obtain ⟨rfl, rD, hrD, calOrig⟩ :=
              vCodec_skip_bytes_n_fwd fc hNeCtor (hCodecW rfl) hVCOrig dSub hBS0 hDL0 evS0
            obtain ⟨_, okF, bsRes, sResS, hBSRes, rfl⟩ := skip_bytes_n_shape_ab (hCodecW rfl) dSub hBS0 evS0
            cases hrD with
            | stream hBS' _ => cases hBS'
            | tuple hfl =>
            rcases hfl with _ | ⟨r0, _ | ⟨r1, hnil⟩⟩; cases hnil
            rw [r0.field_inv_fwd] at calOrig
            exact ⟨rfl, okF, sResS, _, bsRes, rfl, hBSRes, r1.stream_inv_fwd fc hBSRes, calOrig⟩
          | ptr _ _ | tuple _ | construct _ _ _ =>
            have hNotFieldOpt : ∀ c : F, vNOpt ≠ .field c := by rw [hVN]; intro c h; cases h
            have hNotFieldOrig : ∀ c : F, vNOrig ≠ .field c := by
              intro c heq; subst heq; rw [hVN] at hRN; cases hRN with | byteList _ hdl => cases hdl
            have hfnS : WorldHasFn wOpt "IxCodec::skip_bytes_n" ["n", "s"]
                (elabNatExpr (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) :=
              (hCodecW rfl).hasFn _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
            have hplainS : isPlainExpr (elabNatExpr (F := F)
                (CodecPrimSpec.codecSkipBytesNBody (fun nm => "IxCodec::" ++ nm) .field)) = true := by
              rw [elabNatExpr, isPlainExpr_map]; rfl
            obtain ⟨_, bodyS⟩ := Backward.evalFnN_plain_inv hfnS hplainS evS0
            simp only [CodecPrimSpec.codecSkipBytesNBody, matchE, vE, litE, subE, callE, elabNatExpr,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at bodyS
            obtain ⟨vn, _, _, _, evN, hselS, evArmS⟩ := KernelPrimSpec.evalExprN_match_inv bodyS
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
            have hSkipLit : ∀ {v : SourceValue F} {c : F} {eA : Aiur.Generic.Expr F} {rest}
                {w : World F} {h : Heap F},
                (∀ k : F, v ≠ .field k) →
                SourceSemantics.selectArm w [] h v ((.literal c, eA) :: rest) =
                SourceSemantics.selectArm w [] h v rest := by
              intro v c eA rest w h hnf
              have hm : w.matchPattern [] h (.literal c) v = .ok none := by
                cases hv : v with
                | field k => exact False.elim (hnf k hv)
                | ptr _ _ | tuple _ | construct _ _ _ =>
                  simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
              simp [SourceSemantics.selectArm, hm, bind, Except.bind]
            rw [hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
                hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt,
                hSkipLit hNotFieldOpt, hSkipLit hNotFieldOpt] at hselS
            rcases Blake3Spec.selectArm_cons_inv hselS with ⟨hmW, rfl⟩ | ⟨_, hnil⟩
            · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
                Except.ok.injEq, Option.some.injEq] at hmW; subst hmW
              rw [List.nil_append] at evArmS
              have hPopFail : ∀ (bVars : List String) (loc : Environment F Nat)
                  {bs1 : List UInt8} {s1 : SourceValue F} (curVar : String),
                  bVars ≠ [] →
                  loc.find? (·.1 == "s") = some ("s", sPtr) →
                  loc.find? (·.1 == "n") = some ("n", vNOpt) →
                  loc.find? (·.1 == curVar) = some (curVar, s1) →
                  ByteStreamRel hS bs1 s1 →
                  ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") →
                  ("n" ∉ bVars ∧ "n" ≠ "r8" ∧ ∀ b ∈ bVars.dropLast, "n" ≠ b ++ "_r") →
                  ("r8" ∉ bVars ∧ ∀ b ∈ bVars.dropLast, "r8" ≠ b ++ "_r") →
                  EvalExprN wOpt dSub [] loc
                    (elabNatExpr (CodecPrimSpec.popBytesE .field
                      (.tuple [litE 0, vE "s"]) bVars (vE curVar) "r8"
                      (.letValue (.tuple [.bind "ok", .bind "rest"])
                        (callE ("IxCodec::" ++ "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"])
                        (matchE (vE "ok") [(.literal 1, .tuple [litE 1, vE "rest"]),
                                           (.wildcard, .tuple [litE 0, vE "s"])]))))
                    hS rS hS' →
                  bs1.length < bVars.length ∧ hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
                intro bVars
                induction bVars with
                | nil => intro _ _ _ _ hne; exact False.elim (hne rfl)
                | cons b rest ihP =>
                  intro loc bs1 s1 curVar _ hSl hNl hCur hBS1 hSF hNF hRF evP
                  have hFailStep : ∀ (evF : EvalExprN wOpt dSub [] loc
                      (elabNatExpr (.tuple [litE 0, vE "s"])) hS rS hS'),
                      hS' = hS ∧ rS = .tuple [.field 0, sPtr] := by
                    intro evF
                    simp only [litE, vE, elabNatExpr, Aiur.Generic.Expr.map, List.map] at evF
                    cases evF with
                    | tuple ha =>
                      rcases ha with _ | ⟨e0, _ | ⟨eS, hnil⟩⟩; cases hnil
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hSl eS
                      exact ⟨rfl, by simp⟩
                  cases rest with
                  | nil =>
                    simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                      Aiur.Generic.Expr.map, List.map] at evP
                    obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
                    cases evL with
                    | load evC hget =>
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                      cases hBS1 with
                      | nil hgetN =>
                        simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                          subst hmN; rw [List.nil_append] at evArmP
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                      | cons hgetC _ htl =>
                        simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                        · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                            subst hmC
                            have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                            simp only [callE, subE, Aiur.Generic.Expr.map,
                              Aiur.Generic.Pattern.map, List.map] at evArmP
                            obtain ⟨_, _, _, evRec, _, _⟩ := evalExprN_let_inv_ab evArmP
                            obtain ⟨_, _, _, _, _, _, eSub, _, _⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
                            obtain ⟨_, _, _, eN', e8', hopSub⟩ := Backward.evalExprN_binary_inv eSub
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN), hNl]; rfl) eN'
                            simp only [litE, Aiur.Generic.Expr.map] at e8'
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
                            cases hVN; simp [evalBinOp] at hopSub
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
                  | cons b2 rest2 =>
                    simp only [CodecPrimSpec.popBytesE, CodecPrimSpec.popOneE, matchE, vE, elabNatExpr,
                      Aiur.Generic.Expr.map, List.map] at evP
                    obtain ⟨_, _, _, _, evL, hselP, evArmP⟩ := KernelPrimSpec.evalExprN_match_inv evP
                    cases evL with
                    | load evC hget =>
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hCur evC
                      cases hBS1 with
                      | nil hgetN =>
                        simp [loadValue, hgetN, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, rfl⟩ | ⟨hnoN, _⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmN
                          subst hmN; rw [List.nil_append] at evArmP
                          exact ⟨by simp, hFailStep (by simpa [elabNatExpr, litE, vE, Aiur.Generic.Expr.map, List.map] using evArmP)⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoN
                      | cons hgetC _ htl =>
                        simp [loadValue, hgetC, bind, Except.bind, pure, Except.pure] at hget; subst hget
                        rcases Blake3Spec.selectArm_cons_inv hselP with ⟨hmN, _⟩ | ⟨_, hselC⟩
                        · simp [CodecPrimSpec.listNilP, Aiur.Generic.Pattern.map, World.matchPattern,
                            matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                            Blake3Spec.byteStreamEnum, pure, Except.pure] at hmN
                        · rcases Blake3Spec.selectArm_cons_inv hselC with ⟨hmC, rfl⟩ | ⟨hnoC, _⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hmC
                            subst hmC
                            have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                            have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2 b (by simp [List.dropLast])
                            have hneBN : "n" ≠ b := fun h => hNF.1 (h ▸ List.mem_cons_self)
                            have hneBRN : "n" ≠ b ++ "_r" := hNF.2.2 b (by simp [List.dropLast])
                            have hneBB : b ≠ b ++ "_r" := by
                              intro h; have := congrArg String.length h; simp at this
                            obtain ⟨hltTl, hres⟩ := ihP _ (b ++ "_r") (by simp)
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBS),
                                        beq_eq_false_iff_ne.mpr (Ne.symm hneBRS), hSl])
                              (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hneBN),
                                        beq_eq_false_iff_ne.mpr (Ne.symm hneBRN), hNl])
                              (by simp [beq_eq_false_iff_ne.mpr hneBB])
                              htl
                              ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                                fun y hy => hSF.2.2 y (by simp [List.dropLast, hy])⟩
                              ⟨fun h => hNF.1 (List.mem_cons_of_mem _ h), hNF.2.1,
                                fun y hy => hNF.2.2 y (by simp [List.dropLast, hy])⟩
                              ⟨fun h => hRF.1 (List.mem_cons_of_mem _ h),
                                fun y hy => hRF.2 y (by simp [List.dropLast, hy])⟩
                              evArmP
                            exact ⟨by simp only [List.length_cons] at hltTl ⊢; omega, hres⟩
                          · simp [CodecPrimSpec.listConsP, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, constructorName, Generic.Ty.toCore, Instance.symbol,
                              Blake3Spec.byteStreamEnum, matchListWith, bind, Except.bind, pure, Except.pure] at hnoC
              obtain ⟨hlt8, rfl, rfl⟩ :=
                hPopFail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] [("n", vNOpt), ("s", sPtr)] "s"
                  (by simp) (by simp) (by simp) (by simp) hBS0 (by decide) (by decide) (by decide) evArmS
              have hBuildPopShort : ∀ (bVars : List String) (loc : Environment F Nat)
                  {bs1 : List UInt8} {v1 : SourceValue F} (curVar : String)
                  (failD contD : Aiur.Generic.Expr F),
                  bs1.length < bVars.length →
                  loc.find? (·.1 == "s") = some ("s", vD) →
                  loc.find? (·.1 == curVar) = some (curVar, v1) →
                  DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hD bs1 v1 →
                  ("s" ∉ bVars ∧ "s" ≠ "r8" ∧ (∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r") ∧ ∀ b ∈ bVars, b ≠ "_v_p") →
                  (∀ l1, l1.find? (·.1 == "s") = some ("s", vD) →
                    EvalExprN wOrig dSub [] l1 failD hD (.tuple [.field 0, vD]) hD) →
                  EvalExprN wOrig dSub [] loc (popDBytesF d failD bVars (.var curVar) "r8" contD) hD
                    (.tuple [.field 0, vD]) hD := by
                intro bVars
                induction bVars with
                | nil => intro _ _ _ _ _ _ hlt; simp at hlt
                | cons b rest ihD =>
                  intro loc bs1 v1 curVar failD contD hlt hSl hCur hDL1 hSF hFailD
                  have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
                    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
                  cases rest with
                  | nil =>
                    cases hDL1 with
                    | nil =>
                      simp only [popDBytesF, popDOneF]
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.nilCtor [])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind "r8") (.load (.var "_v_p")) contD) ] = .ok (some ([], failD)) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
                    | cons _ _ => simp at hlt
                  | cons b2 rest2 =>
                    cases hDL1 with
                    | nil =>
                      simp only [popDBytesF, popDOneF]
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.nilCtor [])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                          .ok (some ([], failD)) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      exact .matchValue (.var hCur) hsel (by simpa using hFailD loc hSl)
                    | @cons hd tl addr tailV hget htl =>
                      simp only [popDBytesF, popDOneF]
                      have hneBS : "s" ≠ b := fun h => hSF.1 (h ▸ List.mem_cons_self)
                      have hneBRS : "s" ≠ b ++ "_r" := hSF.2.2.1 b (by simp [List.dropLast])
                      have htyTail : tailV.type = .enum (qualified d.enumName) := by
                        cases htl <;> simp
                      have hsel : SourceSemantics.selectArm wOrig [] hD
                          (.construct (qualified d.enumName) d.consCtor [.field (hd.toNat : F), .ptr (.enum (qualified d.enumName)) addr])
                          [ (.construct (.named (qualified d.enumName) []) d.nilCtor [], failD)
                          , (.construct (.named (qualified d.enumName) []) d.consCtor [.bind b, .bind "_v_p"],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD)) ] =
                          .ok (some ([(b, .field (hd.toNat : F)), ("_v_p", .ptr (.enum (qualified d.enumName)) addr)],
                             .letValue (.bind (b ++ "_r")) (.load (.var "_v_p"))
                               (popDBytesF d failD (b2 :: rest2) (.var (b ++ "_r")) "r8" contD))) := by
                        simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, hctor,
                          matchListWith, bind, Except.bind, pure, Except.pure]
                      have hneBVp : b ≠ "_v_p" := hSF.2.2.2 b List.mem_cons_self
                      refine .matchValue (.var hCur) hsel
                        (evalExprN_let_bind_mk_ab
                          (.load (.var (by simp [hneBVp]; rfl))
                            (by simp [loadValue, hget, htyTail, bind, Except.bind, pure, Except.pure]; rfl)) ?_)
                      exact ihD _ (b ++ "_r") failD contD (by simp only [List.length_cons] at hlt ⊢; omega)
                        (by simp [Ne.symm hneBRS, Ne.symm hneBS, hSl])
                        (by simp) htl
                        ⟨fun h => hSF.1 (List.mem_cons_of_mem _ h), hSF.2.1,
                          fun y hy => hSF.2.2.1 y (by simp [List.dropLast, hy]),
                          fun y hy => hSF.2.2.2 y (List.mem_cons_of_mem _ hy)⟩ hFailD
              have hprepVC : wOrig.prepare (vCodecQual d "skip_bytes_n") [vNOrig, vD] =
                  .ok ([], [("n", vNOrig), ("s", vD)], vCodecSkipBytesNBodyF d) :=
                hVCOrig.prep (vCodecQual d "skip_bytes_n", ["n", "s"], vCodecSkipBytesNBodyF d)
                  (by simp [vCodecFns]) [vNOrig, vD] rfl
              have hnoLit : ∀ (c : F), wOrig.matchPattern [] hD (.literal c) vNOrig = .ok none := by
                intro c; cases hv : vNOrig with
                | field k => exact False.elim (hNotFieldOrig k hv)
                | ptr _ _ | tuple _ | construct _ _ _ =>
                  simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure]
              have hSkipOrig : ∀ {c : F} {eA : Aiur.Generic.Expr F} {rest},
                  SourceSemantics.selectArm wOrig [] hD vNOrig ((.literal c, eA) :: rest) =
                  SourceSemantics.selectArm wOrig [] hD vNOrig rest := by
                intro c eA rest
                simp [SourceSemantics.selectArm, hnoLit c, bind, Except.bind]
              have evBodyOrig : EvalExprN wOrig dSub [] [("n", vNOrig), ("s", vD)]
                  (vCodecSkipBytesNBodyF d) hD (.tuple [.field 0, vD]) hD := by
                unfold vCodecSkipBytesNBodyF
                refine .matchValue (.var (by simp; rfl)) (bindings := []) (by
                  rw [hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig, hSkipOrig]
                  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]; rfl) ?_
                rw [List.nil_append]
                exact hBuildPopShort ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]
                  [("n", vNOrig), ("s", vD)] "s" _ _ (by simpa using hlt8) (by simp) (by simp) hDL0
                  (by decide) (fun l1 hSl1 => .tuple (.cons .literal (.cons (.var hSl1) .nil)))
              exact ⟨rfl, 0, sPtr, vD, bs, rfl, hBS0, hDL0, EvalFnN.intro hprepVC evBodyOrig⟩
            · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)
        cases sd? with
        | none =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨rfl, rfl⟩, hResEq⟩ := hSigMatch
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqC] at evRunBody
          obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
            KernelPrimSpec.evalExprN_call2_inv evRunBody
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
          obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
          obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
            hSkipCall hRelN hBS hDL calSk
          have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
            simp [instanceName, Instance.symbol]
          have hTup : absTyOfLower lpOrig.program.enums (.tuple [.field, .named d.enumName []]) =
              .tuple [.pf, .enum d.enumName] := by
            simp [absTyOfLower, absTyOfLowerList, hEnAnyD]
          refine ⟨.tuple [.field okF, vResD], hOrig,
            EvalFnN.intro (hPrepOrig _ rfl)
              (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                (by rw [hinst]; exact calOrig)),
            Heap.Extends.refl _, Heap.Extends.refl _,
            .tuple (.cons (.field okF) <| .cons (.byteList hBSRes hDLRes) .nil),
            ?_, hsh⟩
          rw [hResEq, hTup]
          exact .tuple (.cons (valHasAbsTy2_field_ab okF) <| .cons (.byteList hBSRes) .nil)
        | some sd =>
          simp only [Option.some.injEq] at hExp; subst hExp
          simp only [Bool.and_eq_true, beq_iff_eq] at hSigMatch
          obtain ⟨⟨⟨⟨rfl, rfl⟩, hSafeSd⟩, hResEq⟩, hEdMatch⟩ := hSigMatch
          obtain ⟨hneSd, hNoColSd, hQSdNeD, hQSdNeBS⟩ := safeStageBEnumName_parts_ab hSafeSd
          rw [absTyOfLower_named_of_any_ab hEnAnyD] at hTyS
          obtain ⟨bs, hBS, hDL⟩ := streamValRel_byteList_inv_ab hRelS hTyS
          cases hFindEd : lpOrig.program.enums.find? (·.name == sd.enumName) with
          | none => rw [hFindEd] at hEdMatch; cases hEdMatch
          | some ed =>
            rw [hFindEd] at hEdMatch; simp only [Bool.and_eq_true] at hEdMatch
            cases hFindC : ed.constructors.find? (·.name == sd.mkCtor) with
            | none => rw [hFindC] at hEdMatch; cases hEdMatch.2
            | some c =>
              rw [hFindC] at hEdMatch
              rcases hcf : c.fields with _ | ⟨tOk, _ | ⟨tR, _ | _⟩⟩
              all_goals simp [hcf] at hEdMatch
              obtain ⟨hOkRep, rfl⟩ := hEdMatch.2
              have hnoOk : match sd.okKind with | .field => True | .boolEnum be => hasDoubleColon be.enumName.toList = false := by
                cases hk : sd.okKind with
                | field => trivial
                | boolEnum be =>
                  rw [hk] at hOkRep; unfold checkStageBBoolRep at hOkRep; simp only [Bool.and_eq_true] at hOkRep
                  exact (safeStageBEnumName_parts_ab hOkRep.1.1).2.1
              have hqOk := qualifyExprF_stageBWrapBool (F := F) sd.okKind (vE "_c_ok") hnoOk
              rw [qualifyExprF_vE_ab] at hqOk
              have hqSd := qualifyName_eq_qualified_of_noColon_ab hNoColSd
              have hqBody : qualifyExprF F (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
                  (callE "IxCodec::skip_bytes_n" [vE nNm, vE sNm]) <|
                  letE "_c_ok_b" (stageBWrapBoolE sd.okKind (vE "_c_ok")) <|
                  letE "_c_rest_w" (vE "_c_rest") <|
                  .construct sd.enumName (some []) sd.mkCtor [vE "_c_ok_b", vE "_c_rest_w"]) =
                  (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
                    (.call "IxCodec::skip_bytes_n" (some []) [.var nNm, .var sNm]) <|
                  .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
                  .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
                  .construct (qualified sd.enumName) (some []) sd.mkCtor
                    [.var "_c_ok_b", .var "_c_rest_w"]) := by
                simp only [qualifyExprF_letValue_ab, qualifyExprF_letE_ab, qualifyExprF_callE_ab,
                  qualifyExprF_construct_ab, qualifyExprF_vE_ab, qualifyPatF, qualifyPat,
                  Aiur.Generic.Pattern.map, List.map, hqC, hqSd, hqOk]
              rw [hqBody] at evRunBody
              obtain ⟨vSk, h1, bindsSk, evSk, hmSk, evCont⟩ := evalExprN_let_inv_ab evRunBody
              obtain ⟨dSub, vN', vS', _, _, hltD, evN, evS, calSk⟩ :=
                KernelPrimSpec.evalExprN_call2_inv evSk
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
              obtain ⟨rfl, okF, sResS, vResD, bsRes, rfl, hBSRes, hDLRes, calOrig⟩ :=
                hSkipCall hRelN hBS hDL calSk
              simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind,
                pure, Except.pure] at hmSk; subst hmSk
              simp only [List.cons_append, List.nil_append] at evCont
              obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
              obtain ⟨rfl, evOkBOrig, hRelOkB, hTyOkB⟩ :=
                evalExprN_stageBWrapBool_fwd (wOrig := wOrig) (enums := lpOrig.program.enums)
                  (closed := closed)
                  (locOrig := [("_c_ok", .field okF), ("_c_rest", vResD), (nNm, aOrigN), (sNm, aOrigS)])
                  (okF := okF) hOkRep (by simp) (by simp) evOkB
              obtain ⟨vRW, _, evRW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
              obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC2
              rcases haOut with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩; cases hnil
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
              obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
              have hEnAnySd : lpOrig.program.enums.any (·.name == sd.enumName) = true :=
                List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hFindEd, by simpa using List.find?_some hFindEd⟩
              have hinst : instanceName [] (vCodecQual d "skip_bytes_n") (some []) = vCodecQual d "skip_bytes_n" := by
                simp [instanceName, Instance.symbol]
              have hmSkOrig : wOrig.matchPattern [] hOrig (.tuple [.bind "_c_ok", .bind "_c_rest"])
                  (.tuple [.field okF, vResD]) =
                  .ok (some [("_c_ok", .field okF), ("_c_rest", vResD)]) := by
                simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]
              refine ⟨.construct (qualified sd.enumName) sd.mkCtor [vOkB, vResD], hOrig,
                EvalFnN.intro (hPrepOrig _ rfl)
                  (.letValue (.call hltD (.cons (.var (by simp; rfl)) (.cons (.var (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl)) .nil))
                    (by rw [hinst]; exact calOrig)) hmSkOrig
                    (evalExprN_let_bind_mk_ab (by simpa using evOkBOrig)
                      (evalExprN_let_bind_mk_ab (.var (by simp; rfl))
                        (evalExprN_construct_mk_ab
                          (.cons (.var (by simp)) <| .cons (.var (by simp)) .nil))))),
                Heap.Extends.refl _, Heap.Extends.refl _,
                .construct hQSdNeD hQSdNeBS (.cons hRelOkB <| .cons (.byteList hBSRes hDLRes) .nil),
                ?_, hsh⟩
              rw [hResEq, absTyOfLower_named_of_any_ab hEnAnySd]
              exact .enum hneSd hFindEd hFindC (by
                simp only [hcf, absTyOfLowerList, absTyOfLower_named_of_any_ab hEnAnyD]
                exact .cons hTyOkB <| .cons (.byteList hBSRes) .nil)

/-! #### Main Stage A × Stage B `StreamWorldBridgeN` Constructor -/

omit [Field F] [DecidableEq F] in
private theorem isProgQName_false_of_not_isProgQualified_ab {nm : String}
    (h : !isProgQualified nm = true) : InlineFuseProof.isProgQName nm = false := by
  cases hq : InlineFuseProof.isProgQName nm with
  | false => rfl
  | true =>
    have hEq : isProgQualified nm = true := by
      unfold isProgQualified
      unfold InlineFuseProof.isProgQName at hq
      simpa [moduleName, String.toList_append] using hq
    rw [hEq] at h; cases h

omit [Field F] [DecidableEq F] in
private theorem qualifyName_ne_of_safe_ab {d : DataByteListDesc} {nm : String}
    (hneD : nm ≠ d.enumName) (hneQ : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  unfold qualifyName
  split
  · refine ⟨hneQ, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp only [Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol] at h1
    have hmem : '$' ∈ nm.toList := by
      cases hnm : nm.toList with
      | nil => simp [hnm] at h1
      | cons c cs =>
        simp [hnm] at h1
        exact h1 ▸ List.mem_cons_self
    have hdol : nm.toList.contains '$' = true := List.contains_iff_mem.mpr hmem
    rw [hNoDol] at hdol; cases hdol
  · refine ⟨qualified_ne_of_ne_ab hneD, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
      String.toList_append, String.toList_ofList] at h1

/-- **Main Stage A × Stage B `StreamWorldBridgeN` Constructor
(`streamWorldBridgeN_of_virtualOrigWorldAB`):**
constructs `StreamWorldBridgeN lpOrig.program d closed boundNames extSet wOpt wOrigAB` directly
from `checkStreamElimStageABBridge = true`, `checkLibNoProgCallsExcept`, `IxVMIOWorld wOpt`,
`Blake3LibraryWorld s.world`, and the rewritten unbound-function inclusion `hRunSubStream`
(handling all 9 Stage B stream-typed bindings + `f13` + all 21 `D`-free `kp`/`bp` bindings with
exact `dOrig = dOpt` and `+0` ROM slack!). -/
theorem streamWorldBridgeN_of_virtualOrigWorldAB (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? stageBSpecs = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hixOpt : IxVMIOWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world)
    (hRunSubStream : ∀ f ∈ lpOrig.program.functions, f.name ∉ boundNames →
      rewriteByteListFn d f ∈ fnsRun) :
    StreamWorldBridgeN lpOrig.program d closed boundNames extSet
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hElig, hClosed⟩, hNdOrig⟩, hNdRun⟩, hNdSB⟩, hOrigNames⟩, _hRunNoVC⟩,
    hHintsB⟩, hExtSafeB⟩, hCertChk⟩, hSubClosed⟩, hNonSpec⟩, hF13Chk⟩, hSBChk⟩,
    hU8Map⟩, hSkipU8⟩, hBytesWChk⟩, hCodecWChk⟩, hSkipSBChk⟩ := hStageAB
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  have hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  have hF13Parts : ∀ spec, f13Spec? = some spec →
      checkF13StageA lpOrig fnsRun d closed boundNames cert spec = true ∧
      (vCodecLocalNames d).contains spec.fnName = false := by
    intro spec hsp; rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF13Chk; exact hF13Chk
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames := by
    intro spec hsp
    have h1 := (hF13Parts spec hsp).1
    unfold checkF13StageA at h1; simp only [Bool.and_eq_true] at h1
    exact List.contains_iff_mem.mp h1.1.1.1.1.1.1.1
  have hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundNames := by
    intro sp hsp
    have h := List.all_eq_true.mp hSBChk sp hsp
    unfold checkStageBSpec at h; simp only [Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1.1.1.1.1
  have hAgree : WorldRelAgreeOn wOpt wOrig (subworldPred subNames) :=
    worldRelAgreeOn_wOpt_virtualOrigWorldAB hlib hSubClosed
  have hHasRun := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hNdRun
  have hNeCtor : d.nilCtor ≠ d.consCtor := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne] at hE
    exact hE.1.1.1.1.1.1.1.1.2
  have hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true, beq_iff_eq] at hE
    have hDesc := hE.1.1.1.1.1.1.1.1.1.1
    unfold findDataByteListDesc at hDesc; dsimp only at hDesc
    cases hEn : lpOrig.program.enums.find? (·.name == d.enumName) with
    | none => rw [hEn] at hDesc; simp at hDesc
    | some ed =>
      exact List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hEn, by simpa using List.find?_some hEn⟩
  have hU8Orig : U8FromFieldSpec wOrig :=
    u8FromFieldSpec_virtualOrigWorldAB hSkipU8 hU8Map hlib hSubClosed hb3S
  have hVCOrig : VCodecWorld wOrig d :=
    vCodecWorld_virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
      (fun spec hsp => (hF13Parts spec hsp).2)
  have hTypedOrig : wOrig.typed = s.world.typed := by
    exact ((sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)).typed_eq
  refine
    { elig := hElig
      enumClosed := hClosed
      hintsFieldOnly := fun f hf hUnb => by
        have h := List.all_eq_true.mp hHintsB f hf
        rcases (Bool.or_eq_true _ _).mp h with hc | hh
        · exact False.elim (hUnb (List.contains_iff_mem.mp hc))
        · exact hh
      ixvm := hixOpt
      progOpt := fun f hf hUnb => by
        have hMem := hRunSubStream f hf hUnb
        have hwf : WorldHasFn wOpt (qualified (rewriteByteListFn d f).name)
            ((rewriteByteListFn d f).params.map Prod.fst)
            (qualifyExprF F (rewriteByteListFn d f).body) := hHasRun (rewriteByteListFn d f) hMem
        have hNmEq : (rewriteByteListFn d f).name = f.name := rfl
        have hPsEq : (rewriteByteListFn d f).params.map Prod.fst = f.params.map Prod.fst := by
          simp [rewriteByteListFn]
        simpa only [hNmEq, hPsEq] using hwf
      progOrig := fun f hf hUnb _ _ _ argsOrig hRelArgs hTyArgs => by
        have hlen : argsOrig.length = f.params.length := by
          have h1 := hRelArgs.length_eq
          have h2 := hTyArgs.length_eq
          have h3 : (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)).length = f.params.length := by
            let rec aux : ∀ xs : List Lower.Ty, (absTyOfLowerList lpOrig.program.enums xs).length = xs.length
              | [] => rfl
              | _ :: rest => congrArg Nat.succ (aux rest)
            rw [aux, List.length_map]
          omega
        exact virtualOrigWorldAB_prepare_unbound wOpt lpOrig d boundNames f13Spec? stageBSpecs
          hNdOrig hNoTS hNoVC hF13InBound hSBInBound hf hUnb hlen
      bound_call := ?_
      hint_typed := ?_
      ext_call := ?_ }
  · intro f hf hBound d' argsOpt argsOrig hOpt hOpt' hOrig rOpt hRelArgs hTyArgs hsh evOpt
    by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ f.name = spec.fnName
    · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
      have hF13 := (hF13Parts spec hsp).1
      unfold checkF13StageA at hF13
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hF13
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hneTS⟩, hOutNeD⟩, hNoColOut⟩, hOutNoDol⟩, hPackSafe⟩, hOrigMatch⟩, hRunMatch⟩ := hF13
      have hFindOrig : lpOrig.program.functions.find? (·.name == spec.fnName) = some f := by
        rw [← hfnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hf
      rw [hFindOrig] at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hOrigMatch
      obtain ⟨hParamsEq, hResNoD⟩ := hOrigMatch
      cases hFindRun : fnsRun.find? (·.name == spec.fnName) with
      | none => rw [hFindRun] at hRunMatch; cases hRunMatch
      | some fRun =>
        rw [hFindRun] at hRunMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
        obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
        have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
        have hRunNm : fRun.name = spec.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
        have hwfOpt : WorldHasFn wOpt (qualified spec.fnName) [spec.argNm]
            (.letValue (.bind "_b3_ws")
              (.call "Blake3::pack_digest" (some [])
                [.call "Blake3::hash" (some []) [.var spec.argNm]])
              (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))) := by
          have hwf0 := hHasRun fRun hRunMem
          rw [hRunNm, hRunPs, hRunBody] at hwf0
          have hBodyQ : qualifyExprF F (letE "_b3_ws"
                (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
                (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) =
              .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var spec.argNm]])
                (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) := by
            have hq1 : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := by decide
            have hq2 : qualifyName "Blake3::hash" = "Blake3::hash" := by decide
            simp [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Pattern.map,
              Aiur.Generic.Expr.map, hq1, hq2]
          dsimp only [wOpt]
          rw [InlineFuseDriverBridge.unfusedWorldExcept]
          simpa only [hBodyQ] using hwf0
        rw [hParamsEq] at hTyArgs
        simp only [List.map_cons, List.map_nil, absTyOfLowerList,
          absTyOfLower_named_of_any_ab hEnAnyD] at hTyArgs
        cases hTyArgs with | cons hTy0 hTyRest =>
        cases hTyRest
        cases hRelArgs with | cons hRel0 hRelRest =>
        cases hRelRest
        rw [hfnEq] at evOpt ⊢
        have hQNeOut : qualified spec.dOut.enumName ≠ qualified d.enumName ∧
            qualified spec.dOut.enumName ≠ Blake3Spec.byteStreamEnum := by
          have hneQ : spec.dOut.enumName ≠ qualified d.enumName := by
            intro h; have hcol := congrArg (fun s => hasDoubleColon s.toList) h
            have hQCol : hasDoubleColon (qualified d.enumName).toList = true := by
              simp [qualified, moduleName, String.toList_append, hasDoubleColon]
            rw [hNoColOut, hQCol] at hcol; cases hcol
          have h := qualifyName_ne_of_safe_ab hOutNeD hneQ hOutNoDol
          simpa [qualifyName_eq_qualified_of_noColon_ab hNoColOut] using h
        have hPackNoD : ∀ dP v h r h',
            EvalFnN wOpt dP "Blake3::pack_digest" [v] h r h' → ValNoStreamOrD d h' r := by
          intro dP v h r h' evP
          have hRet := evalFnN_ret_shape_unfusedWorldExcept (skip := skip) hCertChk dP evP
          unfold retCertUncondSafe at hPackSafe
          cases hlu : cert.lookup "Blake3::pack_digest" with
          | none => rw [hlu] at hPackSafe; cases hPackSafe
          | some rs =>
            rw [hlu] at hPackSafe
            cases rs with
            | none | cond => cases hPackSafe
            | uncond sh => exact (hRet.1 sh (Or.inl hlu)).toNoStreamOrD hPackSafe
            | both sh => exact (hRet.1 sh (Or.inr hlu)).toNoStreamOrD hPackSafe
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hRelR, hTyR, hsh', evOrig⟩ :=
          bound_call_blake3_hash_words hNeCtor hNoColOut hQNeOut.1 hQNeOut.2 hResNoD hwfOpt
            (fun v => by
              rw [hsp]
              exact virtualOrigWorldAB_prepare_f13 wOpt lpOrig d boundNames spec stageBSpecs hneTS v)
            (fun v => virtualOrigWorldAB_prepare_toStream64 wOpt lpOrig d boundNames f13Spec? stageBSpecs v)
            (blake3LibraryWorld_unfusedWorldExcept hlib hb3S)
            hU8Orig hAgree (Or.inl (by decide)) (Or.inl (by decide)) hPackNoD hRel0 hTy0 hsh evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hRelR, hTyR, hsh'⟩
    · by_cases hIsSB : ∃ sp ∈ stageBSpecs, f.name = sp.fnName
      · obtain ⟨sp, hspMem, hfnEq⟩ := hIsSB
        have hSpChk := List.all_eq_true.mp hSBChk sp hspMem
        have hSpParts := hSpChk
        unfold checkStageBSpec at hSpParts
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSpParts
        obtain ⟨⟨⟨⟨⟨_, hneTS⟩, hNoVCSp⟩, hneF13⟩, _⟩, _⟩ := hSpParts
        have hneF13' : ∀ f13, f13Spec? = some f13 → sp.fnName ≠ f13.fnName := by
          intro f13 hf13; rw [hf13] at hneF13; exact bne_iff_ne.mp hneF13
        have hSkipSB : checkSkipNoStageBLib skip = true := by
          cases hEmp : stageBSpecs.isEmpty with
          | true =>
            have : stageBSpecs = [] := List.isEmpty_iff.mp hEmp
            subst this; cases hspMem
          | false => rw [hEmp] at hSkipSBChk; simpa using hSkipSBChk
        have hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsBytesPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hBytesWChk; simp only [↓reduceIte] at hBytesWChk
          exact bytesPrimContracts_unfusedWorldExcept hlib
            (BytesPrimSpec.BytesPrimContracts.ofCheck fc hBytesWChk)
        have hCodecChk : sp.kind.needsCodecPrim = true → CodecPrimSpec.checkCodecPrimWorld s = true := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsCodecPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hCodecWChk; simpa using hCodecWChk
        exact bound_call_stageB_spec fc hNdOrig hNeCtor hEnAnyD hTypedOrig hHasRun
          (fun args hlen => virtualOrigWorldAB_prepare_stageB wOpt lpOrig d boundNames f13Spec?
            stageBSpecs hNdSB hspMem hneTS hNoVCSp hneF13' hlen)
          hU8Orig hVCOrig hBytesC
          (fun hN => codecPrimWorld_unfusedWorldExcept hlib (CodecPrimSpec.codecPrimWorld_of_check (hCodecChk hN)))
          (fun hN => codecPrimContracts_unfusedWorldExcept fc hlib (hCodecChk hN))
          (fun hN => codecHelperHeapFree_wOpt_wOrigAB hSkipSB (hCodecChk hN))
          hSpChk hf hfnEq hRelArgs hTyArgs hsh evOpt
      · have hCond := List.all_eq_true.mp hNonSpec f hf
        have hBCont : boundNames.contains f.name = true := List.contains_iff_mem.mpr hBound
        have hNotSB : stageBSpecs.any (·.fnName == f.name) = false := by
          cases ha : stageBSpecs.any (·.fnName == f.name) with
          | false => rfl
          | true =>
            obtain ⟨sp, hsp, heq⟩ := List.any_eq_true.mp ha
            exact False.elim (hIsSB ⟨sp, hsp, (beq_iff_eq.mp heq).symm⟩)
        have hCondParts :
            absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) = true ∧
            absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) = true ∧
            subNames.contains (qualified f.name) = true ∧
            retCertGuaranteesNoD cert (qualified f.name) = true := by
          cases hsp : f13Spec? with
          | none =>
            rw [hsp] at hCond
            simp only [hBCont, hNotSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
          | some spec =>
            rw [hsp] at hCond
            have hne : f.name ≠ spec.fnName := fun heq => hIsF13 ⟨spec, hsp, heq⟩
            simp only [hBCont, beq_eq_false_iff_ne.mpr hne, hNotSB, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        obtain ⟨hParamsNoD, hResNoD, hSubF, hCertF⟩ := hCondParts
        have hArgsNoD : ∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a := by
          have aux : ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
              absTyNoDClosedList d closed ts = true →
              List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) ts vs →
              ∀ v ∈ vs, ValNoStreamOrD d hOpt v := by
            intro ts vs hts hfl
            induction hfl with
            | nil => intro _ hm; cases hm
            | cons hd _ ih =>
              simp only [absTyNoDClosedList, Bool.and_eq_true] at hts
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hd.valNoStreamOrD_of_absTyNoD hClosed hts.1
              · exact ih hts.2 v hv'
          exact aux hParamsNoD hTyArgs
        have hHVRArgs : List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig := by
          clear evOpt hTyArgs
          induction hRelArgs with
          | nil => exact .nil
          | cons hd _ ih =>
            exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hArgsNoD _ List.mem_cons_self))
              (ih fun a ha => hArgsNoD a (List.mem_cons_of_mem _ ha))
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
          evalFnN_rel_shadow hAgree d' (Or.inr hSubF) hHVRArgs hsh evOpt
        have hResNoDVal : ValNoStreamOrD d hOpt' rOpt :=
          evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hArgsNoD hCertF evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig,
          HeapValRel.toStreamValRel_of_noStreamOrD hvrR hResNoDVal,
          .noD hResNoD hResNoDVal, hsh'⟩
  · intro t c _ hfo hty
    refine ⟨hty, ?_, ?_⟩
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact .noD (absTyNoDClosed_of_coreTyFieldOnly hfo)
        (ValNoStreamOrD.of_constantSafe (constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)))
  · intro d' fnName argsOpt argsOrig hOpt hOpt' hOrig rOpt _ _ hNotProg hNmExt hNoDArgs hHVRArgs hsh evOpt
    have hnp : InlineFuseProof.isProgQName fnName = false :=
      isProgQName_false_of_not_isProgQualified_ab hNotProg
    obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
      evalFnN_rel_shadow hAgree d' (Or.inl hnp) hHVRArgs hsh evOpt
    have hCertExt : retCertGuaranteesNoD cert fnName = true :=
      List.all_eq_true.mp hExtSafeB fnName hNmExt
    have hNoDRes : ValNoStreamOrD d hOpt' rOpt :=
      evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hNoDArgs hCertExt evOpt
    exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hNoDRes, hvrR, hsh'⟩

end StageBForwardBridge

/-! ## Section 5: Zero-Adapter Backward `BigBoundSoundRelativeBelow` for All 9 Stage B Ops on `virtualOrigWorldAB` -/

section StageBBackwardBound

open IxCC.AiurBackend.TypedRep (dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep DigestWordsLayout)
open Aiur.Library

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 5.1 Shared Backward Helpers (`stageBUnpackDigestF`, `stageBTagContF`, `stageBWrapWords8F`, `virtualOrigWorldAB` World Bundle) -/

/-- Exact depth-preserving `EvalExprN` inversion of `stageBUnpackDigestF` on a `TVR`-related
`DigestWordsInLayout` argument (both boxed and unboxed). -/
private theorem evalExprN_stageBUnpackDigest_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {dIn idx b d' : Nat} {cIn : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    {dw : BytesPrimLink.DigestWordsDesc} {dNm : String}
    {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    {locD : Environment F Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hlook : locD.find? (·.1 == dNm) = some (dNm, wIn))
    (htvr : TVR P cert (scanFeatures P) hD (.data dIn) fv wIn)
    (ev : EvalExprN wD d' [] locD (stageBUnpackDigestF dw "d" (.var dNm) k) hD r hD') :
    ∃ (c' : CtorInfo) (ns : List Nat),
      c'.key = cIn.key ∧ ns.length = 8 ∧
      (∀ x ∈ ns, x < min b natLimit) ∧
      fv = firDigestWordsNat c' ns ∧
      let bNames := (List.range 8).map fun i => s!"_bp_d_{i}"
      EvalExprN wD d' []
        (bNames.zip (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ locD)
        (k (.array (bNames.map .var))) hD r hD' := by
  unfold stageBUnpackDigestF at ev
  obtain ⟨vScr, h1, binds, armBody, evScr, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  have hNode : h1 = hD ∧ TVRDataNode P cert (scanFeatures P) hD dIn fv vScr := by
    cases hptr : dataIsPtr P cert (scanFeatures P) dIn with
    | false =>
      rw [hboxIn, hptr] at evScr
      simp only [Bool.false_eq_true, ↓reduceIte] at evScr
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlook evScr
      exact ⟨rfl, TVR_data_noPtr_inv hptr htvr⟩
    | true =>
      rw [hboxIn, hptr] at evScr
      simp only [↓reduceIte] at evScr
      cases evScr with
      | load evP hget =>
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlook evP
        obtain ⟨addr, node, rfl, hheap, hnd⟩ := TVR_data_ptr_inv hptr htvr
        have hty : node.type = .enum (dataQName dIn) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hnd
          simp
        simp [loadValue, hheap, hty, bind, Except.bind, pure, Except.pure] at hget
        subst hget
        exact ⟨rfl, hnd⟩
  obtain ⟨rfl, hnd⟩ := hNode
  obtain ⟨c', idx', ns, hk', hlen8, hlt, rfl, rfl⟩ := TVR_digestWords_node_inv hlay hnd
  rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hnil⟩
  · have hctor : constructorName [] (.named (qualified dw.enumName) []) = dataQName dIn := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol, hqIn]
    simp only [World.matchPattern, matchPatternWith, hctor] at hm
    split at hm
    · simp [pure, Except.pure] at hm
    · have hB8 : ((List.range 8).map fun i => s!"_bp_{"d"}_{i}") =
          ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
      have hB8' : ((List.range 8).map fun i => s!"_bp_d_{i}") =
          ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
      rw [hB8] at hm evArm
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen8; done)
      simp only [List.map] at hm
      simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      subst hm
      refine ⟨c', [n0, n1, n2, n3, n4, n5, n6, n7], hk', rfl, hlt, rfl, ?_⟩
      rw [hB8']; simpa using evArm
  · exact False.elim (Blake3Spec.selectArm_nil_inv hnil)

/-- Canonical `Fir.Val` for a `ParseTagNLayout` result built directly on an arbitrary untouched
`vRest : IxCC.Fir.Val` (zero `StreamOutBridge` traversal). -/
def stageBTagFirVal {P : Program} {cert : ShapeCert}
    {dOut idx bNum : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {hasFlag splitTagToU32 : Bool} {rOk rRest : TypedRep.Rep}
    (L : ParseTagNLayout P cert dOut cOut idx entry hasFlag splitTagToU32 rOk bNum rRest)
    (ok : Bool) (flag v : Nat) (vRest : IxCC.Fir.Val) : IxCC.Fir.Val :=
  let (lo, hi) := if ok then tagLimbs splitTagToU32 v else (0, 0)
  if hasFlag then
    .ctor cOut [L.okL.firBool ok, .lit (.nat (if ok then flag else 0)),
      .lit (.nat lo), .lit (.nat hi), vRest]
  else
    .ctor cOut [L.okL.firBool ok, .lit (.nat lo), .lit (.nat hi), vRest]

/-- Exact backward `TVR` inversion of `stageBTagContF` (all combinations of `hasFlag`,
`fromFlagVar`, and `splitTagToU32 = true/false`, zero traversal of untouched `vRest`). -/
private theorem evalExprN_stageBTagCont_bwd_tvr (fc : FieldCompatible F)
    {P : Program} {cert : ShapeCert} {wD wOpt : World F}
    {dOut idx bNum dByte d' : Nat} {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    {rOk : TypedRep.Rep} {td : StageBTagDesc} {fromFlagVar : Bool}
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hHFBwd : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    {locD : Environment F Nat} {ok : Bool} {flag v : Nat} {vRest : Val} {wRest r : SourceValue F}
    {hD hD' : Heap F}
    (hFlLt : ok = true → flag < U32.base)
    (hVLt : ok = true → v < CodecPrimSpec.u64Limit)
    (hFlagZero : fromFlagVar = false → ok = true → flag = 0)
    (hFlagImp : fromFlagVar = true → td.hasFlag = true ∧
      locD.find? (·.1 == "_c_flag") = some ("_c_flag", .field (if ok then (flag : F) else 0)))
    (hLkOk : locD.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)))
    (hLkLo : locD.find? (·.1 == "_c_lo") =
      some ("_c_lo", .field (if ok then ((CodecPrimSpec.split56 v).1 : F) else 0)))
    (hLkHi : locD.find? (·.1 == "_c_hi") =
      some ("_c_hi", .field (if ok then ((CodecPrimSpec.split56 v).2 : F) else 0)))
    (hLkRest : locD.find? (·.1 == "_c_rest") = some ("_c_rest", wRest))
    (hRestTVR : TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest)
    (ev : EvalExprN wD d' [] locD (stageBTagContF td fromFlagVar) hD r hD') :
    hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dOut) (stageBTagFirVal L ok flag v vRest) r := by
  have mkOutStep : ∀ {loVar hiVar : String} {lD : Environment F Nat} {loN hiN : Nat},
      loVar ≠ "_c_ok_b" → loVar ≠ "_c_rest_w" → loVar ≠ "_c_fl0" →
      hiVar ≠ "_c_ok_b" → hiVar ≠ "_c_rest_w" → hiVar ≠ "_c_fl0" →
      loN = (if ok then tagLimbs td.splitTagToU32 v else (0, 0)).1 →
      hiN = (if ok then tagLimbs td.splitTagToU32 v else (0, 0)).2 →
      loN < min bNum natLimit →
      hiN < min bNum natLimit →
      lD.find? (·.1 == "_c_ok") = some ("_c_ok", .field (if ok then (1 : F) else 0)) →
      lD.find? (·.1 == "_c_rest") = some ("_c_rest", wRest) →
      lD.find? (·.1 == loVar) = some (loVar, .field (loN : F)) →
      lD.find? (·.1 == hiVar) = some (hiVar, .field (hiN : F)) →
      (fromFlagVar = true → td.hasFlag = true ∧
        lD.find? (·.1 == "_c_flag") = some ("_c_flag", .field (if ok then (flag : F) else 0))) →
      EvalExprN wD d' [] lD
        (.letValue (.bind "_c_ok_b") (stageBWrapBoolF td.okKind (.var "_c_ok")) <|
         .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
         if fromFlagVar then
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_flag", .var loVar, .var hiVar, .var "_c_rest_w"]
         else if td.hasFlag then
           .letValue (.bind "_c_fl0") (.literal 0) <|
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var "_c_fl0", .var loVar, .var hiVar, .var "_c_rest_w"]
         else
           .construct (qualified td.enumName) (some []) td.mkCtor
             [.var "_c_ok_b", .var loVar, .var hiVar, .var "_c_rest_w"]) hD r hD' →
      hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dOut) (stageBTagFirVal L ok flag v vRest) r := by
    intro loVar hiVar lD loN hiN hlo1 hlo2 hlo3 hhi1 hhi2 hhi3 hLoEq hHiEq hLoLt hHiLt
      hOkL hReL hLoL hHiL hFlL evM
    obtain ⟨vOkB, h1, evOkB, evM1⟩ := Backward.evalExprN_let_bind_inv evM
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, hOk1, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hOkL evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vReW, h2, evReW, evM2⟩ := Backward.evalExprN_let_bind_inv evM1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hReL]; rfl) evReW
    have hLo2 : (("_c_rest_w", wRest) :: ("_c_ok_b", vOkB) :: lD).find? (·.1 == loVar) =
        some (loVar, .field (loN : F)) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo2), beq_eq_false_iff_ne.mpr (Ne.symm hlo1), hLoL]
    have hHi2 : (("_c_rest_w", wRest) :: ("_c_ok_b", vOkB) :: lD).find? (·.1 == hiVar) =
        some (hiVar, .field (hiN : F)) := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi2), beq_eq_false_iff_ne.mpr (Ne.symm hhi1), hHiL]
    have hFlSmall : (if ok then flag else 0) < min bNum natLimit := by
      have h32 : U32.base < natLimit := by decide
      have hb32 : U32.base ≤ bNum := by
        have hb := L.hbNum
        cases hsp : td.splitTagToU32 <;> simp only [hsp, ↓reduceIte, Bool.false_eq_true] at hb <;> omega
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true => have := hFlLt hok; simp only [↓reduceIte]; omega
    cases fromFlagVar with
    | true =>
      obtain ⟨hHasFl, hFlLk⟩ := hFlL rfl
      simp only [↓reduceIte] at evM2
      obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
      rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩; cases hnil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [hFlLk]; rfl) e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2 e2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2 e3
      obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
      have hFR := L.hFieldReps
      simp only [hHasFl, ↓reduceIte] at hFR
      obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, hrOk, hrFl, hrLo, hrHi, hrRest⟩ := hFR
      refine ⟨rfl, ?_⟩
      simp only [stageBTagFirVal, hHasFl, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq]
      have hflCast : (if ok then (flag : F) else 0) = (((if ok then flag else 0 : Nat) : F)) := by
        cases ok <;> simp
      rw [hflCast]
      exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
        (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
        .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
        .consInline (by rw [hrFl]; rfl) (by rw [hrFl]; exact .nat hFlSmall) <|
        .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
        .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
        .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at evM2
      have hFlEq0 : (if ok then flag else 0) = 0 := by
        cases hok : ok with | false => rfl | true => simp [hFlagZero rfl hok]
      rcases Bool.eq_false_or_eq_true td.hasFlag with hHasFl | hHasFl
      · rw [hHasFl] at evM2; simp only [↓reduceIte] at evM2
        obtain ⟨vFl0, _, eFl0, evM3⟩ := Backward.evalExprN_let_bind_inv evM2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eFl0
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM3
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, hnil⟩⟩⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hlo3), hLo2]; rfl) e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab
          (by simp [beq_eq_false_iff_ne.mpr (Ne.symm hhi3), hHi2]; rfl) e3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
        have hFR := L.hFieldReps
        simp only [hHasFl, ↓reduceIte] at hFR
        obtain ⟨sOk, sFl, sLo, sHi, sRest, hflEq, hrOk, hrFl, hrLo, hrHi, hrRest⟩ := hFR
        refine ⟨rfl, ?_⟩
        simp only [stageBTagFirVal, hHasFl, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq, hFlEq0]
        exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
          (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
          .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
          .consInline (by rw [hrFl]; rfl) (by
            rw [hrFl]
            rw [← Nat.cast_zero (R := F)]
            exact .nat (hFlEq0 ▸ hFlSmall)) <|
          .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
          .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
          .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
      · rw [hHasFl] at evM2; simp only [Bool.false_eq_true, ↓reduceIte] at evM2
        obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evM2
        rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, hnil⟩⟩⟩⟩; cases hnil
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLo2 e1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hHi2 e2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
        have hFR := L.hFieldReps
        simp only [hHasFl, Bool.false_eq_true, ↓reduceIte] at hFR
        obtain ⟨sOk, sLo, sHi, sRest, hflEq, hrOk, hrLo, hrHi, hrRest⟩ := hFR
        refine ⟨rfl, ?_⟩
        simp only [stageBTagFirVal, hHasFl, Bool.false_eq_true, ↓reduceIte, hqOut, hctOut, ← hLoEq, ← hHiEq]
        exact .dataVal L.hnoPtr L.hdata (hflEq ▸ L.hctor) L.atIdx L.keyEq
          (by simp [L.arityEq, hHasFl]) (by simp [L.arityEq, hHasFl]) <|
          .consInline (by rw [hrOk]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [hrOk]; exact htvrOk) <|
          .consInline (by rw [hrLo]; rfl) (by rw [hrLo]; exact .nat hLoLt) <|
          .consInline (by rw [hrHi]; rfl) (by rw [hrHi]; exact .nat hHiLt) <|
          .consInline (by rw [hrRest]; exact L.hRestNoPtr) (by rw [hrRest]; exact hRestTVR) .nil
  unfold stageBTagContF at ev
  rcases Bool.eq_false_or_eq_true td.splitTagToU32 with hSplit | hSplit
  · rw [hSplit] at ev; simp only [↓reduceIte] at ev
    have hb32 : U32.base ≤ bNum := by have hb := L.hbNum; simp [hSplit] at hb; exact hb
    have h32Lt : U32.base < natLimit := by decide
    obtain ⟨vSp, _, bindsSp, evSp, hmSp, evRest⟩ := evalExprN_let_inv_ab ev
    obtain ⟨_, vLo', vHi', _, _, _, eLo, eHi, calSp⟩ := KernelPrimSpec.evalExprN_call2_inv evSp
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkLo eLo
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkHi eHi
    obtain ⟨rfl, calSpOpt⟩ := hHFBwd.split56 (h2 := []) calSp
    obtain ⟨_, lo56, hi8, hlo56Lt, hhi8Lt, hEqLo, hEqHi, rfl⟩ :=
      hCodecOpt.split_56_8_to_32_32 _ _ _ _ _ calSpOpt.toEvalFn
    have hNL : natLimit = 2 ^ 56 := rfl
    have hU64 : CodecPrimSpec.u64Limit = 2 ^ 64 := rfl
    have hSumEq : lo56 + natLimit * hi8 = if ok then v else 0 := by
      cases hok : ok with
      | false =>
        rw [hok] at hEqLo hEqHi
        simp only [Bool.false_eq_true, ↓reduceIte] at hEqLo hEqHi ⊢
        have h1 : lo56 = 0 := fc.natCast_inj56 hlo56Lt (by omega)
          (by simpa [Nat.cast_zero] using (Value.field.inj hEqLo).symm)
        have h2 : hi8 = 0 := fc.natCast_inj56 (by omega) (by omega)
          (by simpa [Nat.cast_zero] using (Value.field.inj hEqHi).symm)
        rw [h1, h2]; simp
      | true =>
        rw [hok] at hEqLo hEqHi
        simp only [↓reduceIte] at hEqLo hEqHi ⊢
        have hv := hVLt hok
        have h1 : lo56 = (CodecPrimSpec.split56 v).1 :=
          fc.natCast_inj56 hlo56Lt (Nat.mod_lt _ (by omega)) (Value.field.inj hEqLo).symm
        have h2 : hi8 = (CodecPrimSpec.split56 v).2 :=
          fc.natCast_inj56 (by omega)
            (by unfold CodecPrimSpec.split56; dsimp only; rw [hNL] at *; omega)
            (Value.field.inj hEqHi).symm
        rw [h1, h2]; unfold CodecPrimSpec.split56; dsimp only; rw [hNL] at *; omega
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSp
    subst hmSp
    simp only [List.cons_append, List.nil_append, hSumEq] at evRest
    have hLoLt : (if ok then v else 0) % 4294967296 < min bNum natLimit := by
      have := Nat.mod_lt (if ok then v else 0) (by omega : 0 < 4294967296)
      have : U32.base = 4294967296 := rfl
      omega
    have hHiLt : (if ok then v else 0) / 4294967296 < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; have : U32.base = 4294967296 := rfl; omega
      | true =>
        have hv := hVLt hok
        simp only [↓reduceIte]; have : U32.base = 4294967296 := rfl; omega
    exact mkOutStep (loN := (if ok then v else 0) % 4294967296)
      (hiN := (if ok then v else 0) / 4294967296)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases ok <;> simp [tagLimbs, hSplit]) (by cases ok <;> simp [tagLimbs, hSplit])
      hLoLt hHiLt (by simp [hLkOk]) (by simp [hLkRest]) (by simp) (by simp)
      (fun hfr => let ⟨h1, h2⟩ := hFlagImp hfr; ⟨h1, by simp [h2]⟩) evRest
  · rw [hSplit] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
    have hbN : natLimit ≤ bNum := by have hb := L.hbNum; simp [hSplit] at hb; exact hb
    have hNL : natLimit = 2 ^ 56 := rfl
    have hU64 : CodecPrimSpec.u64Limit = 2 ^ 64 := rfl
    have hLoLt : (if ok then (CodecPrimSpec.split56 v).1 else 0) < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        simp only [↓reduceIte, CodecPrimSpec.split56]
        have := Nat.mod_lt v (by omega : 0 < natLimit)
        omega
    have hHiLt : (if ok then (CodecPrimSpec.split56 v).2 else 0) < min bNum natLimit := by
      cases hok : ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true =>
        have hv := hVLt hok
        simp only [↓reduceIte, CodecPrimSpec.split56]
        rw [hNL] at hbN ⊢; rw [hU64] at hv; omega
    exact mkOutStep (loN := if ok then (CodecPrimSpec.split56 v).1 else 0)
      (hiN := if ok then (CodecPrimSpec.split56 v).2 else 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by cases ok <;> simp [tagLimbs, hSplit]) (by cases ok <;> simp [tagLimbs, hSplit])
      hLoLt hHiLt hLkOk hLkRest
      (by cases ok <;> simpa using hLkLo) (by cases ok <;> simpa using hLkHi) hFlagImp ev

private theorem evalExprN_index_var_eq_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {vs : List (SourceValue F)} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    (hlk : loc.find? (·.1 == nm) = some (nm, .tuple vs))
    (hget : vs[i]? = some v)
    (ev : EvalExprN w d [] loc (.index (.var nm) i) h r h') :
    h' = h ∧ r = v := by
  cases ev with
  | index evArr hproj =>
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hlk evArr
    simp [projectValue, hget, pure, Except.pure] at hproj
    exact ⟨rfl, hproj.symm⟩

/-- Exact backward `TVR` inversion of `stageBWrapWords8F (.digestStruct dd) "_c_ws"` on
`DigestWordsLayout`. -/
private theorem evalExprN_stageBWrapWords8_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {dWords idxW bW d' : Nat} {cWords : CtorInfo} {eW : IxCC.Lam.CtorInfo}
    (hlay : DigestWordsLayout P cert dWords cWords idxW eW bW)
    (hnoPtr : dataIsPtr P cert (scanFeatures P) dWords = false)
    {dd : CodecPrimLink.DigestWordsDesc}
    (hqW : qualified dd.enumName = dataQName dWords)
    (hctW : dd.mkCtor = ctorNameOf idxW cWords.key)
    {locD : Environment F Nat} {ns : List Nat} {r : SourceValue F} {hD hD' : Heap F}
    (hlen : ns.length = 8) (hlt : ∀ x ∈ ns, x < U32.base)
    (hLk : locD.find? (·.1 == "_c_ws") =
      some ("_c_ws", .tuple (ns.map fun n => (Value.field (n : F) : SourceValue F))))
    (ev : EvalExprN wD d' [] locD (stageBWrapWords8F (.digestStruct dd) "_c_ws") hD r hD') :
    hD' = hD ∧ TVR P cert (scanFeatures P) hD (.data dWords) (firDigestWordsNat cWords ns) r := by
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  unfold stageBWrapWords8F at ev
  obtain ⟨v0, _, ei0, ev1⟩ := Backward.evalExprN_let_bind_inv ev
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab hLk (by simp; rfl) ei0
  obtain ⟨v1, _, ei1, ev2⟩ := Backward.evalExprN_let_bind_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei1
  obtain ⟨v2, _, ei2, ev3⟩ := Backward.evalExprN_let_bind_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei2
  obtain ⟨v3, _, ei3, ev4⟩ := Backward.evalExprN_let_bind_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei3
  obtain ⟨v4, _, ei4, ev5⟩ := Backward.evalExprN_let_bind_inv ev4
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei4
  obtain ⟨v5, _, ei5, ev6⟩ := Backward.evalExprN_let_bind_inv ev5
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei5
  obtain ⟨v6, _, ei6, ev7⟩ := Backward.evalExprN_let_bind_inv ev6
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei6
  obtain ⟨v7, _, ei7, evC⟩ := Backward.evalExprN_let_bind_inv ev7
  obtain ⟨rfl, rfl⟩ := evalExprN_index_var_eq_ab (by simp [hLk]; rfl) (by simp; rfl) ei7
  obtain ⟨vs, ha, rfl⟩ := evalExprN_construct_inv_ab evC
  rcases ha with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
  cases hnil
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e6
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e7
  refine ⟨rfl, ?_⟩
  rw [hqW, hctW]
  simpa using TVR_firDigestWordsNat_unboxed hlay hnoPtr _ (ns := [n0, n1, n2, n3, n4, n5, n6, n7]) rfl hlt

/-- **World-Facts Bundle for `virtualOrigWorldAB`:** unpacks `checkStreamElimStageABBridge = true`
ONCE into every world hypothesis needed by all 9 Stage B `BigBoundSoundRelativeBelow` theorems. -/
structure StageABVirtualWorldFacts (s : Generic.Source F) (skip : List String)
    (lpOrig : LoweredProgram) (fnsRun : List Fn) (d : DataByteListDesc)
    (boundNames : List String) (f13Spec? : Option F13StageASpec)
    (stageBSpecs : List StageBSpec) : Prop where
  u8Orig : U8FromFieldSpec (virtualOrigWorldAB
    (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
    lpOrig d boundNames f13Spec? stageBSpecs)
  vcOrig : VCodecWorld (virtualOrigWorldAB
    (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
    lpOrig d boundNames f13Spec? stageBSpecs) d
  hasStageB : ∀ sp ∈ stageBSpecs,
    WorldHasFn (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs)
      (qualified sp.fnName) sp.params (sp.virtualOrigBodyF d)
  codecBaseOrig : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimBaseContracts (virtualOrigWorldAB
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      lpOrig d boundNames f13Spec? stageBSpecs)
  codecContractsOpt : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimContracts (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
  hfBwdOpt : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecHelperHeapFree
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
  codecWorldAdd : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecPrimSpec.CodecPrimWorld
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
  hfBwdAdd : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
    CodecHelperHeapFree
      (virtualOrigWorldAB (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs)
      (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
  prepAdd : PrepReadTagU64Add
    (withReadTagU64Add (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))

theorem stageABVirtualWorldFacts_of_check (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? stageBSpecs = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world) :
    StageABVirtualWorldFacts s skip lpOrig fnsRun d boundNames f13Spec? stageBSpecs := by
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hNdSB⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hSubClosed⟩, _⟩,
    hF13Chk⟩, hSBChk⟩, hU8Map⟩, hSkipU8⟩, _⟩, hCodecWChk⟩, hSkipSBChk⟩ := hStageAB
  have hF13NoVC : ∀ spec, f13Spec? = some spec → (vCodecLocalNames d).contains spec.fnName = false := by
    intro spec hsp; rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF13Chk; exact hF13Chk.2
  have hSkipOfAny : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
      checkSkipNoStageBLib skip = true := by
    intro hAny
    obtain ⟨sp, hsp, _⟩ := List.any_eq_true.mp hAny
    cases hEmp : stageBSpecs.isEmpty with
    | true => have := List.isEmpty_iff.mp hEmp; subst this; cases hsp
    | false => rw [hEmp] at hSkipSBChk; simpa using hSkipSBChk
  have hCodecOfAny : stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) = true →
      CodecPrimSpec.checkCodecPrimWorld s = true := by
    intro hAny; rw [hAny] at hCodecWChk; simpa using hCodecWChk
  refine
    { u8Orig := u8FromFieldSpec_virtualOrigWorldAB hSkipU8 hU8Map hlib hSubClosed hb3S
      vcOrig := vCodecWorld_virtualOrigWorldAB _ _ _ _ _ _ hF13NoVC
      hasStageB := fun sp hsp => by
        have hSp := List.all_eq_true.mp hSBChk sp hsp
        unfold checkStageBSpec at hSp
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSp
        obtain ⟨⟨⟨⟨⟨_, hneTS⟩, hNoVCSp⟩, hneF13⟩, _⟩, _⟩ := hSp
        exact virtualOrigWorldAB_hasFn_stageB _ _ _ _ _ _ hNdSB hsp hneTS hNoVCSp
          (fun f13 hf13 => by rw [hf13] at hneF13; exact bne_iff_ne.mp hneF13)
      codecBaseOrig := fun hAny =>
        codecPrimBaseContracts_virtualOrigWorldAB hlib hSubClosed (hCodecOfAny hAny)
      codecContractsOpt := fun hAny =>
        codecPrimContracts_unfusedWorldExcept fc hlib (hCodecOfAny hAny)
      hfBwdOpt := fun hAny =>
        codecHelperHeapFree_wOrigAB_wOpt (hSkipOfAny hAny) (hCodecOfAny hAny)
      codecWorldAdd := fun hAny =>
        codecPrimWorld_withReadTagU64Add_unfusedWorldExcept hlib (hSkipOfAny hAny) (hCodecOfAny hAny)
      hfBwdAdd := fun hAny =>
        codecHelperHeapFree_wOrigAB_withReadTagU64Add (hSkipOfAny hAny) (hCodecOfAny hAny)
      prepAdd := prepReadTagU64Add_withReadTagU64Add _ }

/-! ### 5.2 Zero-Adapter `BigBoundSoundRelativeBelow` Theorems for All 9 Stage B Ops -/

private theorem evalFnN_worldHasFn_noControl_inv_ab {wD : World F} {d' : Nat} {nm : String}
    {ps : List String} {body : Aiur.Generic.Expr F} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn wD nm ps body) (hnc : Blake3Spec.hasNoControl body = true)
    (evN : EvalFnN wD d' nm ws h r h') :
    EvalExprN wD d' [] (ps.zip ws) body h r h' := by
  cases evN with
  | intro hprep evBody =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hwf _ _ _ _ hprep
    exact evBody
  | returned hprep exBody =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hwf _ _ _ _ hprep
    exact False.elim (Blake3Spec.no_evalExit_of_noControl hnc exBody.toEvalExit)

omit [DecidableEq F] in
private theorem hasNoControl_vPrependWord4F (d : DataByteListDesc) (pfx : String)
    {wE tE : Aiur.Generic.Expr F}
    (hw : Blake3Spec.hasNoControl wE = true) (ht : Blake3Spec.hasNoControl tE = true) :
    Blake3Spec.hasNoControl (vPrependWord4F d pfx wE tE) = true := by
  simp [vPrependWord4F, consDVarsF, pack4FF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hw, ht]

omit [DecidableEq F] in
private theorem hasNoControl_vPrependDigest8F (d : DataByteListDesc)
    {aE tE : Aiur.Generic.Expr F}
    (ha : Blake3Spec.hasNoControl aE = true) (ht : Blake3Spec.hasNoControl tE = true) :
    Blake3Spec.hasNoControl (vPrependDigest8F d aE tE) = true := by
  simp only [vPrependDigest8F, Blake3Spec.hasNoControl, Bool.and_eq_true]
  exact ⟨ha, hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl <|
    hasNoControl_vPrependWord4F _ _ rfl ht⟩

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_stageBUnpackDigestF (dw : BytesPrimLink.DigestWordsDesc) (pfx : String)
    {scrE : Aiur.Generic.Expr F} {k : Aiur.Generic.Expr F → Aiur.Generic.Expr F}
    (hs : Blake3Spec.hasNoControl scrE = true)
    (hk : Blake3Spec.hasNoControl (k (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map .var))) = true) :
    Blake3Spec.hasNoControl (stageBUnpackDigestF dw pfx scrE k) = true := by
  unfold stageBUnpackDigestF
  dsimp only
  cases hbox : dw.boxed <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlArms,
      hs, hk, Bool.and_self]

omit [DecidableEq F] in
private theorem hasNoControl_stageBWrapBoolF (bk : CodecPrimLink.BoolRepKind) {e : Aiur.Generic.Expr F}
    (he : Blake3Spec.hasNoControl e = true) :
    Blake3Spec.hasNoControl (stageBWrapBoolF bk e) = true := by
  cases bk <;> simp [stageBWrapBoolF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
    Blake3Spec.hasNoControlArms, he]

omit [DecidableEq F] in
private theorem hasNoControl_stageBTagContF (td : StageBTagDesc) (fromFlagVar : Bool) :
    Blake3Spec.hasNoControl (stageBTagContF (F := F) td fromFlagVar) = true := by
  unfold stageBTagContF
  have hbo := hasNoControl_stageBWrapBoolF (F := F) td.okKind (e := .var "_c_ok") rfl
  cases td.splitTagToU32 <;> cases fromFlagVar <;> cases td.hasFlag <;>
    simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hbo]

omit [Field F] [DecidableEq F] in
private theorem hasNoControl_stageBWrapWords8F (wk : CodecPrimLink.Words8RepKind) (varNm : String) :
    Blake3Spec.hasNoControl (stageBWrapWords8F (F := F) wk varNm) = true := by
  cases wk <;> simp [stageBWrapWords8F, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList]

/-- **1/9. `ixvm.bytes.digest_to_stream` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero adapters). -/
theorem stageB_digest_to_stream_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {dw : BytesPrimLink.DigestWordsDesc} {g : FunId} {dNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hwf : WorldHasFn wD (qualified (funName g)) [dNm]
      (stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (dataNilF d)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8),
      c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil []))) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (c' : CtorInfo) (ws : Vector UInt32 8),
        c'.key = cIn.key ∧ vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        v = firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList (.ctor cNil []))
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨c', ws, hk, hvs, hv⟩ => by
      rw [hvs, hv]; obtain ⟨k, hkl, hrun⟩ := hBody c' ws hk
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t1 =>
  cases t1
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_stageBUnpackDigestF dw "d" rfl (hasNoControl_vPrependDigest8F d
      (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, List.range_succ, List.range_zero])
      (by simp [dataNilF, Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList]))) evN
  obtain ⟨c', ns, hk', hlen8, hlt, rfl, evPre⟩ :=
    evalExprN_stageBUnpackDigest_bwd_tvr hIn hqIn hboxIn (by simp) htvr0 evBody
  have hArrLen : ∀ v h1, EvalExprN wD d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip
        (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ [(dNm, w0)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)) h v h1 →
      ∃ xs, v = .tuple xs ∧ xs.length = 8 := by
    intro v h1 evA
    cases evA with
    | array ha =>
      rcases ha with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩⟩⟩⟩
      cases hnil
      exact ⟨_, rfl, rfl⟩
  obtain ⟨wVec, hArr, hTail, vTailD, locTail, evArr, _, evNil, _, _, hTVRPre⟩ :=
    evalExprN_vPrependDigest8F_bwd hu8 hArrLen evPre
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen8; done)
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
  obtain ⟨rfl, hArrEq⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  have hNsEq : [n0, n1, n2, n3, n4, n5, n6, n7] = wVec.toList.map UInt32.toNat :=
    natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _))
      (by simpa using hArrEq.symm)
  obtain ⟨vsN, haN, rfl⟩ := evalExprN_construct_inv_ab evNil
  cases haN
  have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  have hNilTVR : TVR P cert (scanFeatures P) hArr (.data dByte) (.ctor cNil [])
      (.construct (instanceName [] (qualified d.enumName) (some [])) d.nilCtor []) := by
    rw [hinstD, hqD, hnilD]; exact TVR_dataByteList_nil hByte hArr
  rw [hRet]
  exact ⟨_, ⟨c', wVec, hk', by rw [hNsEq], rfl⟩, hTVRPre hByte hqD hconsD hNilTVR⟩

/-- **2/9. `ixvm.bytes.prepend_digest` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_prepend_digest_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {dw : BytesPrimLink.DigestWordsDesc} {g : FunId} {dNm tNm : String}
    {slope slack maxDepth : Nat}
    {dIn idxIn bIn dByte idxNil idxCons : Nat}
    {cIn cNil cCons : CtorInfo} {eIn eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqIn : qualified dw.enumName = dataQName dIn)
    (hboxIn : dw.boxed = dataIsPtr P cert (scanFeatures P) dIn)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeDT : dNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hNotBpT : strHasPrefix "_bp_" tNm = false)
    (hwf : WorldHasFn wD (qualified (funName g)) [dNm, tNm]
      (stageBUnpackDigestF dw "d" (.var dNm) fun ed => vPrependDigest8F d ed (.var tNm)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : Val) (nsTail : List Nat),
      c'.key = cIn.key → FirNatListVal cNil.key cCons.key nsTail vTail →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] =
          .ok (firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList vTail)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (c' : CtorInfo) (ws : Vector UInt32 8) (vTail : Val) (nsTail : List Nat),
        c'.key = cIn.key ∧ FirNatListVal cNil.key cCons.key nsTail vTail ∧
        vs = [firDigestWordsNat c' (ws.toList.map UInt32.toNat), vTail] ∧
        v = firPrependBytes cCons (Blake3.Pure.cvBytes ws).toList vTail)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨c', ws, vT, nsT, hk, hNL, hvs, hv⟩ => by
      rw [hvs, hv]; obtain ⟨k, hkl, hrun⟩ := hBody c' ws vT nsT hk hNL
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ v0 _ w0 _ htvr0 t1 =>
  cases t1 with | @cons _ _ vTail _ wT _ htvrT t2 =>
  cases t2
  obtain ⟨nsTail, hTailNL⟩ := TVR_dataByteList_exists_natList hByte htvrT
  have hNeBp : ∀ sfx : String, tNm ≠ "_bp_d_" ++ sfx := fun sfx heq => by
    subst heq
    have : strHasPrefix "_bp_" ("_bp_d_" ++ sfx) = true := by
      unfold strHasPrefix; simp [String.toList_append]
    rw [this] at hNotBpT; cases hNotBpT
  have hBp0 : "_bp_d_0" ≠ tNm := Ne.symm (hNeBp "0")
  have hBp1 : "_bp_d_1" ≠ tNm := Ne.symm (hNeBp "1")
  have hBp2 : "_bp_d_2" ≠ tNm := Ne.symm (hNeBp "2")
  have hBp3 : "_bp_d_3" ≠ tNm := Ne.symm (hNeBp "3")
  have hBp4 : "_bp_d_4" ≠ tNm := Ne.symm (hNeBp "4")
  have hBp5 : "_bp_d_5" ≠ tNm := Ne.symm (hNeBp "5")
  have hBp6 : "_bp_d_6" ≠ tNm := Ne.symm (hNeBp "6")
  have hBp7 : "_bp_d_7" ≠ tNm := Ne.symm (hNeBp "7")
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_stageBUnpackDigestF dw "d" rfl (hasNoControl_vPrependDigest8F d
      (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, List.range_succ, List.range_zero])
      rfl)) evN
  obtain ⟨c', ns, hk', hlen8, hlt, rfl, evPre⟩ :=
    evalExprN_stageBUnpackDigest_bwd_tvr hIn hqIn hboxIn (by simp) htvr0 evBody
  have hArrLen : ∀ v h1, EvalExprN wD d' []
      (((List.range 8).map fun i => s!"_bp_d_{i}").zip
        (ns.map fun n => (Value.field (n : F) : SourceValue F)) ++ [(dNm, w0), (tNm, wT)])
      (.array (((List.range 8).map fun i => s!"_bp_d_{i}").map .var)) h v h1 →
      ∃ xs, v = .tuple xs ∧ xs.length = 8 := by
    intro v h1 evA
    cases evA with
    | array ha =>
      rcases ha with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩⟩⟩⟩
      cases hnil
      exact ⟨_, rfl, rfl⟩
  obtain ⟨wVec, hArr, hTail, vTailD, locTail, evArr, hPres, evTl, _, _, hTVRPre⟩ :=
    evalExprN_vPrependDigest8F_bwd hu8 hArrLen evPre
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen8; done)
  simp only [List.range_succ, List.range_zero, List.map, List.zip, List.cons_append, List.nil_append] at evArr
  obtain ⟨rfl, hArrEq⟩ := evalExprN_array8_vars_inv_ab
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl) evArr
  have hNsEq : [n0, n1, n2, n3, n4, n5, n6, n7] = wVec.toList.map UInt32.toNat :=
    natList_eq_u32Vec_of_digestWordsVal fc rfl (fun x hx => lt_of_lt_of_le (hlt x hx) (Nat.min_le_right _ _))
      (by simpa using hArrEq.symm)
  have hLkT : locTail.find? (·.1 == tNm) = some (tNm, wT) := by
    rw [hPres tNm (by simp [hNotSbT])]
    have hB8 : ((List.range 8).map fun i => s!"_bp_d_{i}") =
        ["_bp_d_0", "_bp_d_1", "_bp_d_2", "_bp_d_3", "_bp_d_4", "_bp_d_5", "_bp_d_6", "_bp_d_7"] := by decide
    rw [hB8]
    simp [hBp0, hBp1, hBp2, hBp3, hBp4, hBp5, hBp6, hBp7, hNeDT]
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab hLkT evTl
  rw [hRet]
  exact ⟨_, ⟨c', wVec, vTail, nsTail, hk', hTailNL, by rw [hNsEq], rfl⟩, hTVRPre hByte hqD hconsD htvrT⟩

/-- **3/9. `ixvm.codec.write_u32_le` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_write_u32_le_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {g : FunId} {wNm tNm : String}
    {slope slack maxDepth bW dByte idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hNeWT : wNm ≠ tNm)
    (hNotSbT : strHasPrefix "_sb_" tNm = false)
    (hwf : WorldHasFn wD (qualified (funName g)) [wNm, tNm]
      (vPrependWord4F d "_sb_u32" (.var wNm) (.var tNm)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bW, .data dByte])
    (hRet : funRetRep P cert g = .data dByte)
    (hBody : ∀ (n : Nat) (vTail : Val) (nsTail : List Nat),
      n < 4294967296 → FirNatListVal cNil.key cCons.key nsTail vTail →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n), vTail] =
          .ok (firPrependBytes cCons (CodecPrimSpec.encodeU32LE n) vTail)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (n : Nat) (vTail : Val) (nsTail : List Nat),
        n < 4294967296 ∧ FirNatListVal cNil.key cCons.key nsTail vTail ∧
        vs = [.lit (.nat n), vTail] ∧
        v = firPrependBytes cCons (CodecPrimSpec.encodeU32LE n) vTail)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨n, vT, nsT, hn, hNL, hvs, hv⟩ => by
      subst hvs; subst hv; obtain ⟨k, hkl, hrun⟩ := hBody n vT nsT hn hNL
      exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vW _ _ _ htvrW t1 =>
  cases t1 with | @cons _ _ vTail _ _ _ htvrT t2 =>
  cases t2
  obtain ⟨nW, _, hnWLt, rfl, rfl⟩ := TVR_nat_inv htvrW
  obtain ⟨nsTail, hTailNL⟩ := TVR_dataByteList_exists_natList hByte htvrT
  have hTNeSb : ∀ sfx : String, tNm ≠ "_sb_u32" ++ sfx := by
    intro sfx heq; subst heq
    have : strHasPrefix "_sb_" ("_sb_u32" ++ sfx) = true := by unfold strHasPrefix; simp [String.toList_append]
    rw [this] at hNotSbT; cases hNotSbT
  have h0 : "_sb_u32_0" ≠ tNm := Ne.symm (hTNeSb "_0")
  have h1 : "_sb_u32_1" ≠ tNm := Ne.symm (hTNeSb "_1")
  have h2 : "_sb_u32_2" ≠ tNm := Ne.symm (hTNeSb "_2")
  have h3 : "_sb_u32_3" ≠ tNm := Ne.symm (hTNeSb "_3")
  have hw : "_sb_u32_w" ≠ tNm := Ne.symm (hTNeSb "_w")
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (hasNoControl_vPrependWord4F d "_sb_u32" rfl rfl) evN
  obtain ⟨n, hW, hTail, vTailD, hnLt, evW, evTl, _, _, hTVRPre⟩ :=
    evalExprN_vPrependWord4F_bwd hu8 evBody
  obtain ⟨rfl, hWEq⟩ := evalExprN_var_eq_ab (by simp; rfl) evW
  have hnEq : n = nW :=
    fc.natCast_inj56 (by unfold natLimit; omega) hnWLt (Value.field.inj hWEq).symm
  subst hnEq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [h0, h1, h2, h3, hw, hNeWT]; rfl) evTl
  rw [hRet]
  exact ⟨_, ⟨n, vTail, nsTail, hnLt, hTailNL, rfl, rfl⟩, hTVRPre hByte hqD hconsD htvrT⟩

/-- **4/9. `ixvm.codec.read_tag0` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag0_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag0") (some []) [.var sNm]) (stageBTagContF td false)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      match decodeTagN0Nat ns with
      | some (v, restNs) =>
        ∀ vRest, FirNatListVal cNil.key cCons.key restNs vRest →
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true 0 v vRest)
      | none =>
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 vIn)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (vIn : Val) (ns : List Nat),
        vs = [vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        match decodeTagN0Nat ns with
        | some (val, restNs) =>
          ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧ v = stageBTagFirVal L true 0 val vRest
        | none => v = stageBTagFirVal L false 0 0 vIn)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨vIn, ns, hvs, hNL, hM⟩ => by
      subst hvs; have hB := hBody vIn ns hNL
      cases hdec : decodeTagN0Nat ns with
      | none =>
        rw [hdec] at hB hM; subst hM; obtain ⟨k, hkl, hrun⟩ := hB
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩
      | some p =>
        rcases p with ⟨val, restNs⟩; rw [hdec] at hB hM
        obtain ⟨vRest, hRNL, rfl⟩ := hM; obtain ⟨k, hkl, hrun⟩ := hB vRest hRNL
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨rfl, hDec⟩ := vCodec_read_tag0_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  cases hD : decodeTagN0Nat ns with
  | none =>
    rw [hD] at hDec; subst hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun _ _ => rfl)
      (fun h => by cases h) (by simp) (by simp) (by simp) (by simp) htvrIn evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp [hD]⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨val, restNs⟩; rw [hD] at hDec
    obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := 0) (v := val) (fun _ => by decide) (fun _ => hvLt) (fun _ _ => rfl)
      (fun h => by cases h) (by simp) (by simp) (by simp) (by simp) hRTVR evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp only [hD]; exact ⟨vRest, hRNL, rfl⟩⟩, htvrOut⟩

/-- **5/9. `ixvm.codec.read_tag2` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag2_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag2") (some []) [.var sNm]) (stageBTagContF td true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      match decodeTagN2Nat ns with
      | some (flag, v, restNs) =>
        ∀ vRest, FirNatListVal cNil.key cCons.key restNs vRest →
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true flag v vRest)
      | none =>
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 vIn)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (vIn : Val) (ns : List Nat),
        vs = [vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        match decodeTagN2Nat ns with
        | some (flag, val, restNs) =>
          ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧ v = stageBTagFirVal L true flag val vRest
        | none => v = stageBTagFirVal L false 0 0 vIn)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨vIn, ns, hvs, hNL, hM⟩ => by
      subst hvs; have hB := hBody vIn ns hNL
      cases hdec : decodeTagN2Nat ns with
      | none =>
        rw [hdec] at hB hM; subst hM; obtain ⟨k, hkl, hrun⟩ := hB
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩
      | some p =>
        rcases p with ⟨fl, val, restNs⟩; rw [hdec] at hB hM
        obtain ⟨vRest, hRNL, rfl⟩ := hM; obtain ⟨k, hkl, hrun⟩ := hB vRest hRNL
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨rfl, hDec⟩ := vCodec_read_tag2_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  cases hD : decodeTagN2Nat ns with
  | none =>
    rw [hD] at hDec; subst hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) htvrIn evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp [hD]⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨fl, val, restNs⟩; rw [hD] at hDec
    obtain ⟨hflLt, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := fl) (v := val)
      (fun _ => by have : U32.base = 4294967296 := rfl; omega) (fun _ => hvLt) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) hRTVR evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp only [hD]; exact ⟨vRest, hRNL, rfl⟩⟩, htvrOut⟩

/-- **6/9. `ixvm.codec.read_tag4` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_tag4_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD wOpt wS : World F}
    {d : DataByteListDesc} {td : StageBTagDesc} {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx bNum : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwdS : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hHFBwdOpt : CodecHelperHeapFree wD wOpt)
    (hCodecOpt : CodecPrimSpec.CodecPrimContracts wOpt)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseTagNLayout P cert dOut cOut idx entry td.hasFlag td.splitTagToU32 rOk bNum (.data dByte))
    (hHasFl : td.hasFlag = true)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified td.enumName = dataQName dOut)
    (hctOut : td.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) td.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (.call (vCodecQual d "read_tag4") (some []) [.var sNm]) (stageBTagContF td true)))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      match decodeTagN4Nat ns with
      | some (flag, v, restNs) =>
        ∀ vRest, FirNatListVal cNil.key cCons.key restNs vRest →
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L true flag v vRest)
      | none =>
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] = .ok (stageBTagFirVal L false 0 0 vIn)) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (vIn : Val) (ns : List Nat),
        vs = [vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        match decodeTagN4Nat ns with
        | some (flag, val, restNs) =>
          ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧ v = stageBTagFirVal L true flag val vRest
        | none => v = stageBTagFirVal L false 0 0 vIn)
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨vIn, ns, hvs, hNL, hM⟩ => by
      subst hvs; have hB := hBody vIn ns hNL
      cases hdec : decodeTagN4Nat ns with
      | none =>
        rw [hdec] at hB hM; subst hM; obtain ⟨k, hkl, hrun⟩ := hB
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩
      | some p =>
        rcases p with ⟨fl, val, restNs⟩; rw [hdec] at hB hM
        obtain ⟨vRest, hRNL, rfl⟩ := hM; obtain ⟨k, hkl, hrun⟩ := hB vRest hRNL
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList, hasNoControl_stageBTagContF]) evN
  obtain ⟨vT, h1, bindsT, evCall, hmT, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calT⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨rfl, hDec⟩ := vCodec_read_tag4_bwd_tvr fc hByte hqD hnilD hconsD hCodecS hBaseD
    hHFBwdS hPrepAddS hu8 hVC hNL htvrIn calT
  rw [hRet]
  cases hD : decodeTagN4Nat ns with
  | none =>
    rw [hD] at hDec; subst hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := false) (flag := 0) (v := 0) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) htvrIn evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp [hD]⟩, htvrOut⟩
  | some p =>
    rcases p with ⟨fl, val, restNs⟩; rw [hD] at hDec
    obtain ⟨hflLt, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hDec
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmT
    subst hmT; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨rfl, htvrOut⟩ := evalExprN_stageBTagCont_bwd_tvr fc L hqOut hctOut hOkWrap hHFBwdOpt hCodecOpt
      (ok := true) (flag := fl) (v := val)
      (fun _ => by have : U32.base = 4294967296 := rfl; omega) (fun _ => hvLt) (fun h => by cases h)
      (fun _ => ⟨hHasFl, by simp⟩) (by simp) (by simp) (by simp) (by simp) hRTVR evCont
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp only [hD]; exact ⟨vRest, hRNL, rfl⟩⟩, htvrOut⟩

/-- **7/9. `ixvm.codec.read_addr32` on `virtualOrigWorldAB`** (O(1) `k ≤ slack`, zero untouched-tail traversal!). -/
theorem stageB_read_addr32_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {ad : StageBAddrDesc} {dd : CodecPrimLink.DigestWordsDesc}
    {g : FunId} {sNm : String}
    {slope slack maxDepth dByte idxNil idxCons dOut idx dWords idxW bW : Nat}
    {cNil cCons cOut cWords : CtorInfo} {eNil eCons entry eW : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseAddrWordsLayout P cert dOut cOut idx entry rOk dWords cWords idxW eW bW (.data dByte))
    (hWordsK : ad.wordsKind = .digestStruct dd)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified ad.enumName = dataQName dOut)
    (hctOut : ad.mkCtor = ctorNameOf idx cOut.key)
    (hqW : qualified dd.enumName = dataQName dWords)
    (hctW : dd.mkCtor = ctorNameOf idxW cWords.key)
    (hOkWrap : stageBWrapBoolF (F := F) ad.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (.call (vCodecQual d "read_addr32") (some []) [.var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF ad.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_ws_w") (stageBWrapWords8F ad.wordsKind "_c_ws") <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified ad.enumName) (some []) ad.mkCtor
         [.var "_c_ok_b", .var "_c_ws_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (vIn : Val) (ns : List Nat),
      FirNatListVal cNil.key cCons.key ns vIn →
      match decodeAddr32Nat ns with
      | some (aws, restNs) =>
        ∀ vRest, FirNatListVal cNil.key cCons.key restNs vRest →
          ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
            .ok (.ctor cOut [L.okL.firBool true, firDigestWordsNat cWords aws, vRest])
      | none =>
        ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vIn] =
          .ok (.ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun _ vs v =>
      ∃ (vIn : Val) (ns : List Nat),
        vs = [vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        match decodeAddr32Nat ns with
        | some (aws, restNs) =>
          ∃ vRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
            v = .ctor cOut [L.okL.firBool true, firDigestWordsNat cWords aws, vRest]
        | none =>
          v = .ctor cOut [L.okL.firBool false, firDigestWordsNat cWords (List.replicate 8 0), vIn])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun _ _ _ ⟨vIn, ns, hvs, hNL, hM⟩ => by
      subst hvs; have hB := hBody vIn ns hNL
      cases hdec : decodeAddr32Nat ns with
      | none =>
        rw [hdec] at hB hM; subst hM; obtain ⟨k, hkl, hrun⟩ := hB
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩
      | some p =>
        rcases p with ⟨aws, restNs⟩; rw [hdec] at hB hM
        obtain ⟨vRest, hRNL, rfl⟩ := hM; obtain ⟨k, hkl, hrun⟩ := hB vRest hRNL
        exact ⟨k, Nat.le_trans hkl (Nat.le_add_left _ _), hrun⟩)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ vIn _ _ _ htvrIn t1 =>
  cases t1
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) ad.okKind (e := .var "_c_ok") rfl,
      hasNoControl_stageBWrapWords8F]) evN
  obtain ⟨vA, h1, bindsA, evCall, hmA, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vS', _, _, evS, calA⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evS
  obtain ⟨rfl, hDec⟩ := vCodec_read_addr32_bwd_tvr fc hByte hqD hnilD hconsD hu8 hVC hNL htvrIn calA
  have hBuild : ∀ (ok : Bool) (aws : List Nat) (vRest : Val) (wRest : SourceValue F),
      aws.length = 8 → (∀ x ∈ aws, x < U32.base) →
      vA = .tuple [.field (if ok then (1 : F) else 0), .tuple (aws.map fun x => .field (x : F)), wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRest wRest →
      TVR P cert (scanFeatures P) h' (.data dOut)
        (.ctor cOut [L.okL.firBool ok, firDigestWordsNat cWords aws, vRest]) r := by
    intro ok aws vRest wRest hlen hlt hvA hRTVR
    subst hvA
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmA
    subst hmA; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vWsW, _, evWsW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    rw [hWordsK] at evWsW
    obtain ⟨rfl, htvrWs⟩ := evalExprN_stageBWrapWords8_bwd_tvr L.wordsL L.hWordsNoPtr hqW hctW
      hlen hlt (by simp) evWsW
    obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
    rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hWordsRep]; exact L.hWordsFieldNoPtr) (by rw [L.hWordsRep]; exact htvrWs) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  cases hD : decodeAddr32Nat ns with
  | none =>
    rw [hD] at hDec
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp [hD]⟩,
      hBuild false (List.replicate 8 0) vIn _ rfl (fun x hx => by simp at hx; subst hx; decide)
        (by simpa [List.replicate] using hDec) htvrIn⟩
  | some p =>
    rcases p with ⟨aws, restNs⟩; rw [hD] at hDec
    obtain ⟨hlen, hlt, vRest, wRest, hRNL, hRTVR, hvA⟩ := hDec
    exact ⟨_, ⟨vIn, ns, rfl, hNL, by simp only [hD]; exact ⟨vRest, hRNL, rfl⟩⟩,
      hBuild true aws vRest wRest hlen hlt hvA hRTVR⟩

/-- **8/9. `ixvm.codec.skip_bytes_n` on `virtualOrigWorldAB`** (depth-indexed, exposing
`Nat.min n ns.length ≤ 8 * (d' + 1)` directly inside `hBody`, zero untouched-tail traversal!). -/
theorem stageB_skip_bytes_n_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {sd : StageBSkipDesc} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : SkipResLayout P cert dOut cOut idx entry rOk (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified sd.enumName = dataQName dOut)
    (hctOut : sd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) sd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (.call (vCodecQual d "skip_bytes_n") (some []) [.var nNm, .var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF sd.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified sd.enumName) (some []) sd.mkCtor [.var "_c_ok_b", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∀ vRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest →
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vIn : Val) (ns : List Nat),
        n < natLimit ∧ vs = [.lit (.nat n), vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        Nat.min n ns.length ≤ 8 * (d' + 1) ∧
        if n ≤ ns.length then
          ∃ vRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
            v = .ctor cOut [L.okL.firBool true, vRest]
        else v = .ctor cOut [L.okL.firBool false, vIn])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vIn, ns, hnLt, hvs, hNL, hMin, hM⟩ => by
      subst hvs; have hB := hBody d' n vIn ns hnLt hNL hMin
      by_cases hle : n ≤ ns.length
      · simp only [hle, ↓reduceIte] at hB hM
        obtain ⟨vRest, hRNL, rfl⟩ := hM; exact hB vRest hRNL
      · simp only [hle, ↓reduceIte] at hB hM; subst hM; exact hB)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vIn _ _ _ htvrIn t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) sd.okKind (e := .var "_c_ok") rfl]) evN
  obtain ⟨vSk, h1, bindsSk, evCall, hmSk, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vN', vS', _, _, hltSub, evN', evS, calSk⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
  obtain ⟨rfl, hMinSub, hDec⟩ := vCodec_skip_bytes_n_bwd_tvr fc hByte hqD hnilD hconsD hVC dSub hnLt hNL htvrIn calSk
  have hMinBound : Nat.min n ns.length ≤ 8 * (d' + 1) := Nat.le_trans hMinSub (by omega)
  have hBuild : ∀ (ok : Bool) (vRest : Val) (wRest : SourceValue F),
      vSk = .tuple [.field (if ok then (1 : F) else 0), wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRest wRest →
      TVR P cert (scanFeatures P) h' (.data dOut) (.ctor cOut [L.okL.firBool ok, vRest]) r := by
    intro ok vRest wRest hvSk hRTVR
    subst hvSk
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSk
    subst hmSk; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vRW, _, evRW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC2
    rcases haOut with _ | ⟨e0, _ | ⟨e1, hnil⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  by_cases hle : n ≤ ns.length
  · simp only [hle, ↓reduceIte] at hDec
    obtain ⟨vRest, wRest, hRNL, hRTVR, hvSk⟩ := hDec
    exact ⟨_, ⟨n, vIn, ns, hnLt, rfl, hNL, hMinBound, by simp only [hle, ↓reduceIte]; exact ⟨vRest, hRNL, rfl⟩⟩,
      hBuild true vRest wRest hvSk hRTVR⟩
  · simp only [hle, ↓reduceIte] at hDec
    exact ⟨_, ⟨n, vIn, ns, hnLt, rfl, hNL, hMinBound, by simp only [hle, ↓reduceIte]⟩,
      hBuild false vIn _ hDec htvrIn⟩

/-- **9/9. `ixvm.codec.read_bytes_slice` on `virtualOrigWorldAB`** (depth-indexed, exposing
`Nat.min n ns.length ≤ 8 * (d' + 1)` directly inside `hBody`, zero untouched-tail traversal!). -/
theorem stageB_read_bytes_slice_bigBoundSoundRelativeBelow
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {wD : World F}
    {d : DataByteListDesc} {bd : StageBBytesDesc} {g : FunId} {nNm sNm : String}
    {slope slack maxDepth bIn dByte idxNil idxCons dOut idx : Nat}
    {cNil cCons cOut : CtorInfo} {eNil eCons entry : IxCC.Lam.CtorInfo} {rOk : TypedRep.Rep}
    (fc : FieldCompatible F)
    (hVC : VCodecWorld wD d)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hByte : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk (.data dByte) (.data dByte))
    (hNeNS : nNm ≠ sNm)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = ctorNameOf idxCons cCons.key)
    (hqOut : qualified bd.enumName = dataQName dOut)
    (hctOut : bd.mkCtor = ctorNameOf idx cOut.key)
    (hOkWrap : stageBWrapBoolF (F := F) bd.okKind (.var "_c_ok") = L.okL.wrapExpr (.var "_c_ok"))
    (hwf : WorldHasFn wD (qualified (funName g)) [nNm, sNm]
      (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (.call (vCodecQual d "read_bytes_slice") (some []) [.var nNm, .var sNm]) <|
       .letValue (.bind "_c_ok_b") (stageBWrapBoolF bd.okKind (.var "_c_ok")) <|
       .letValue (.bind "_c_sl_w") (.var "_c_sl") <|
       .letValue (.bind "_c_rest_w") (.var "_c_rest") <|
       .construct (qualified bd.enumName) (some []) bd.mkCtor
         [.var "_c_ok_b", .var "_c_sl_w", .var "_c_rest_w"]))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.nat bIn, .data dByte])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∀ vSl vRest,
          FirNatListVal cNil.key cCons.key (ns.take n) vSl →
          FirNatListVal cNil.key cCons.key (ns.drop n) vRest →
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vSl, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, .ctor cNil [], vIn])) :
    BigBoundSoundRelativeBelow P cert plan wD g (qualified (funName g)) slope slack maxDepth := by
  refine BigBoundSoundRelative.toBelow maxDepth (BigBoundSoundRelative.ofChipSpecN
    (slope := slope) (slack := slack)
    (firSpec := fun d' vs v =>
      ∃ (n : Nat) (vIn : Val) (ns : List Nat),
        n < natLimit ∧ vs = [.lit (.nat n), vIn] ∧ FirNatListVal cNil.key cCons.key ns vIn ∧
        Nat.min n ns.length ≤ 8 * (d' + 1) ∧
        if n ≤ ns.length then
          ∃ vSl vRest,
            FirNatListVal cNil.key cCons.key (ns.take n) vSl ∧
            FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
            v = .ctor cOut [L.okL.firBool true, vSl, vRest]
        else v = .ctor cOut [L.okL.firBool false, .ctor cNil [], vIn])
    ⟨fun fd hfun d' vs ws h r h' htvrs _ evN => ?_⟩ hslots
    (fun d' _ _ ⟨n, vIn, ns, hnLt, hvs, hNL, hMin, hM⟩ => by
      subst hvs; have hB := hBody d' n vIn ns hnLt hNL hMin
      by_cases hle : n ≤ ns.length
      · simp only [hle, ↓reduceIte] at hB hM
        obtain ⟨vSl, vRest, hSlNL, hRNL, rfl⟩ := hM; exact hB vSl vRest hSlNL hRNL
      · simp only [hle, ↓reduceIte] at hB hM; subst hM; exact hB)
    (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))
  rw [hParam fd hfun] at htvrs
  cases htvrs with | @cons _ _ _ _ _ _ htvrN t1 =>
  cases t1 with | @cons _ _ vIn _ _ _ htvrIn t2 =>
  cases t2
  obtain ⟨n, _, hnLt, rfl, rfl⟩ := TVR_nat_inv htvrN
  obtain ⟨ns, hNL⟩ := TVR_dataByteList_exists_natList hByte htvrIn
  have evBody := evalFnN_worldHasFn_noControl_inv_ab hwf
    (by simp [Blake3Spec.hasNoControl, Blake3Spec.hasNoControlList,
      hasNoControl_stageBWrapBoolF (F := F) bd.okKind (e := .var "_c_ok") rfl]) evN
  obtain ⟨vSl, h1, bindsSl, evCall, hmSl, evCont⟩ := evalExprN_let_inv_ab evBody
  obtain ⟨dSub, vN', vS', _, _, hltSub, evN', evS, calSl⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evN'
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp [beq_eq_false_iff_ne.mpr hNeNS]; rfl) evS
  obtain ⟨ext1, hMinSub, hDec⟩ := vCodec_read_bytes_slice_bwd_tvr fc hByte hqD hnilD hconsD hVC dSub hnLt hNL htvrIn calSl
  have hMinBound : Nat.min n ns.length ≤ 8 * (d' + 1) := Nat.le_trans hMinSub (by omega)
  have hBuild : ∀ (ok : Bool) (vSlF vRestF : Val) (wSl wRest : SourceValue F),
      vSl = .tuple [.field (if ok then (1 : F) else 0), wSl, wRest] →
      TVR P cert (scanFeatures P) h1 (.data dByte) vSlF wSl →
      TVR P cert (scanFeatures P) h1 (.data dByte) vRestF wRest →
      TVR P cert (scanFeatures P) h' (.data dOut) (.ctor cOut [L.okL.firBool ok, vSlF, vRestF]) r := by
    intro ok vSlF vRestF wSl wRest hvSl hSlTVR hRTVR
    subst hvSl
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmSl
    subst hmSl; simp only [List.cons_append, List.nil_append] at evCont
    obtain ⟨vOkB, _, evOkB, evC1⟩ := Backward.evalExprN_let_bind_inv evCont
    rw [hOkWrap] at evOkB
    obtain ⟨vScr, _, evScr, hWrapOk⟩ := L.okL.eval_wrapExpr_inv evOkB.toEvalExpr
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq (by simp; rfl) evScr
    obtain ⟨rfl, htvrOk⟩ := hWrapOk ok rfl
    obtain ⟨vSlW, _, evSlW, evC2⟩ := Backward.evalExprN_let_bind_inv evC1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evSlW
    obtain ⟨vRW, _, evRW, evC3⟩ := Backward.evalExprN_let_bind_inv evC2
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) evRW
    obtain ⟨vsOut, haOut, rfl⟩ := evalExprN_construct_inv_ab evC3
    rcases haOut with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, hnil⟩⟩⟩; cases hnil
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq_ab (by simp; rfl) e2
    rw [hqOut, hctOut]
    exact .dataVal L.hnoPtr L.hdata L.hctor L.atIdx L.keyEq (by simp [L.arityEq]) (by simp [L.arityEq]) <|
      .consInline (by rw [L.hOkRep]; exact L.okL.dataFieldNeedsPtr_false dOut) (by rw [L.hOkRep]; exact htvrOk) <|
      .consInline (by rw [L.hSliceRep]; exact L.hSliceFieldNoPtr) (by rw [L.hSliceRep]; exact hSlTVR) <|
      .consInline (by rw [L.hRestRep]; exact L.hRestFieldNoPtr) (by rw [L.hRestRep]; exact hRTVR) .nil
  rw [hRet]
  by_cases hle : n ≤ ns.length
  · simp only [hle, ↓reduceIte] at hDec
    obtain ⟨vSlF, wSl, vRestF, wRest, hSlNL, hSlTVR, hRNL, hRTVR, hvSl⟩ := hDec
    exact ⟨_, ⟨n, vIn, ns, hnLt, rfl, hNL, hMinBound,
        by simp only [hle, ↓reduceIte]; exact ⟨vSlF, vRestF, hSlNL, hRNL, rfl⟩⟩,
      hBuild true vSlF vRestF wSl wRest hvSl hSlTVR hRTVR⟩
  · simp only [hle, ↓reduceIte] at hDec
    obtain ⟨wNil, hNilTVR, hvSl⟩ := hDec
    exact ⟨_, ⟨n, vIn, ns, hnLt, rfl, hNL, hMinBound, by simp only [hle, ↓reduceIte]⟩,
      hBuild false (.ctor cNil []) vIn wNil _ hvSl hNilTVR (htvrIn.extend ext1)⟩

/-! ### 5.3 Master 31-Binding Stage A × Stage B `BigBoundHookBelow` Assembly -/

/-- **Stage A × Stage B Master `BigBoundHookBelow` on `virtualOrigWorldAB`
(`bigBoundHookBelow_virtualOrigWorldAB`):**
strictly generalizes `StreamElimBridge.bigBoundHookBelow_virtualOrigWorld` to all **31**
certified bindings (`21 D-free kp/bp + 1 optional f13 + 9 Stage B stream-typed ops`):
- every non-special bound function transfers directly to `hBoundOpt` (on `wOpt`) via
  `evalFnN_virtualOrigWorldAB_to_wOpt` (ZERO new `hBody` proofs!),
- optional `f13` (`blake3.hash_words`) discharges via `hBoundF13`, and
- every `sp ∈ stageBSpecs` discharges via `hBoundStageB` (populated by the 9 zero-adapter
  theorems above!). -/
theorem bigBoundHookBelow_virtualOrigWorldAB {skip : List String} {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {boundFids : List FunId} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec} {subNames : List String} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hSubClosed : checkProgSubClosedAB lpOrig fnsRun d (boundFids.map funName) f13Spec? stageBSpecs subNames = true)
    (hBoundOpt : ∀ g ∈ boundFids,
      (∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName) →
      (∀ sp ∈ stageBSpecs, funName g ≠ sp.fnName) →
      subNames.contains (qualified (funName g)) = true ∧
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r)
    (hBoundF13 : ∀ spec, f13Spec? = some spec → ∀ g ∈ boundFids, funName g = spec.fnName →
      ∀ {fd : Fun}, P.fun? g = some fd → g < P.size →
        ∀ d' < maxDepth, ∀ vs ws h r h',
          BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
            (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
          IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g).params vs →
          EvalFnN (virtualOrigWorldAB
            (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
            lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
            d' (qualified (funName g)) ws h r h' →
          ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (d' + 1) k ∧
            IxCC.Fir.evalCall P k g vs = .ok v ∧
            BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
              (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r)
    (hBoundStageB : ∀ sp ∈ stageBSpecs, ∀ g ∈ boundFids, funName g = sp.fnName →
      BigBoundSoundRelativeBelow P cert plan
        (virtualOrigWorldAB
          (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
          lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
        g (qualified (funName g)) slope slack maxDepth) :
    CodecBytesBoundSound.BigBoundHookBelow P cert plan
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
      boundFids (some (slope, slack)) maxDepth := by
  intro g hg fd hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ funName g = spec.fnName
  · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
    exact hBoundF13 spec hsp g hg hfnEq hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOrig
  · by_cases hIsSB : ∃ sp ∈ stageBSpecs, funName g = sp.fnName
    · obtain ⟨sp, hsp, hfnEq⟩ := hIsSB
      obtain ⟨_, hchip, hbody, hred⟩ := hBoundStageB sp hsp g hg hfnEq
      obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk
        (hred d' hdLt ws h r h' evOrig)
      obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
      exact ⟨k, v, hk, hrun, hbtvr⟩
    · have hNotF13 : ∀ spec, f13Spec? = some spec → funName g ≠ spec.fnName :=
        fun spec hsp heq => hIsF13 ⟨spec, hsp, heq⟩
      have hNotSB : ∀ sp ∈ stageBSpecs, funName g ≠ sp.fnName :=
        fun sp hsp heq => hIsSB ⟨sp, hsp, heq⟩
      obtain ⟨hSubG, hOptG⟩ := hBoundOpt g hg hNotF13 hNotSB
      have evOpt := evalFnN_virtualOrigWorldAB_to_wOpt hlib hSubClosed (Or.inr hSubG) evOrig
      exact hOptG hfun hsz d' hdLt vs ws h r h' hbtvrs hvsOk evOpt

end StageBBackwardBound

/-! ## Section 6: Axiom Fences (Strictly `[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bigLoweredWorld_virtualOrigWorldAB_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_virtualOrigWorldAB_of_check

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bound_call_stageB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_call_stageB_spec

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.streamWorldBridgeN_of_virtualOrigWorldAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamWorldBridgeN_of_virtualOrigWorldAB

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageABVirtualWorldFacts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageABVirtualWorldFacts_of_check

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_digest_to_stream_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_digest_to_stream_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_prepend_digest_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_prepend_digest_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_write_u32_le_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_write_u32_le_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag0_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag0_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag2_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag2_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_tag4_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_tag4_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_addr32_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_addr32_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_skip_bytes_n_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_skip_bytes_n_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.stageB_read_bytes_slice_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageB_read_bytes_slice_bigBoundSoundRelativeBelow

/-- info: 'IxCC.AiurBackend.StreamElimStageBBridge.bigBoundHookBelow_virtualOrigWorldAB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigBoundHookBelow_virtualOrigWorldAB

end AxiomFences

end IxCC.AiurBackend.StreamElimStageBBridge
