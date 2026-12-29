import IxCCAiur.StreamElimStageB

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimStageBBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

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
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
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
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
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
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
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
      blake3_hash_proj := fun ev => hbp.blake3_hash_proj (htr (by decide) ev)
      b2m16_compress64 := fun ev => hbp.b2m16_compress64 (htr (by decide) ev)
      pack_16bytes_mod := fun ev => hbp.pack_16bytes_mod (htr (by decide) ev) }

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
  refine ⟨fun nm hu8 => fun ev => ?_, fun ev => ?_, hHF.typed_eq⟩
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


end IxCC.AiurBackend.StreamElimStageBBridge
