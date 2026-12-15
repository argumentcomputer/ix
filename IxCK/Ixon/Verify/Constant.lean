/-
Extracted from Ix/Compile/Verify/ConstantCodec.lean at Ix revision
b067697b9d97552c6f52b2f72c892f84e4c7170f, with the Ixon v3 changes to that
file at Ix revision b413cd93a43d75a37c358491ca65cd79f1a2a42c,
and the Ixon v4 (TagN) changes to that file at Ix revision
22afee6d9245bd5f974ad59019affed034d84615.
-/

import IxCK.Ixon.Verify.ExprSpine

/-!
# Proof-visible Ixon core constant codec

This slice composes the verified arbitrary-spine expression codec through
production definition and axiom payloads, their `ConstantInfo` tags, and a
top-level `Constant` whose sharing, reference, and universe side tables are
empty.  The byte model is explicit at every layer, so the final theorem
relates the actual `serConstant` and `deConstant` entry points without an
assumed serialization law.
-/

namespace Ixon.Verify.Codec.Constant

open Ix

/-- The assertion extension byte, present exactly when nonzero. -/
def defAssertsExtBytes (asserts : Ixon.DefAsserts) : ByteArray :=
  if asserts.extCode != 0 then [asserts.extCode].toByteArray else ByteArray.empty

def definitionBytes (definition : Ixon.Definition) : ByteArray :=
  [Ixon.packDefinitionFlags definition].toByteArray ++
    defAssertsExtBytes definition.asserts ++
    tag0Bytes definition.lvls ++
      Expr.spineWireEncode definition.typ ++ Expr.spineWireEncode definition.value

def axiomBytes (axiomInfo : Ixon.Axiom) : ByteArray :=
  [if axiomInfo.isUnsafe then 1 else 0].toByteArray ++
    tag0Bytes axiomInfo.lvls ++ Expr.spineWireEncode axiomInfo.typ

theorem unpackDefKindSafety_pack (kind : DefKind)
    (safety : DefinitionSafety) :
    Ixon.unpackDefKindSafety (Ixon.packDefKindSafety kind safety) =
      (kind, safety) := by
  cases kind <;> cases safety <;> decide

theorem packDefKindSafety_valid (kind : DefKind) (safety : DefinitionSafety) :
    ((Ixon.packDefKindSafety kind safety >>> 2 > 2) ||
      (Ixon.packDefKindSafety kind safety &&& 3 > 2)) = false := by
  cases kind <;> cases safety <;> decide
/-- A definition's first byte decodes back to its kind, safety and assertions:
the kind/safety check passes, the high nibble is its assertions' code, and the
low nibble unpacks to its kind and safety. -/
theorem definitionFlags_decode' (kind : DefKind) (safety : DefinitionSafety)
    (asserts : Ixon.DefAsserts) :
    ((((Ixon.packDefKindSafety kind safety ||| (asserts.toCode <<< 4)) >>> 2) &&& 3 > 2) ||
        ((Ixon.packDefKindSafety kind safety ||| (asserts.toCode <<< 4)) &&& 3 > 2)) = false ∧
      (Ixon.packDefKindSafety kind safety ||| (asserts.toCode <<< 4)) >>> 4 = asserts.toCode ∧
      Ixon.unpackDefKindSafety ((Ixon.packDefKindSafety kind safety ||| (asserts.toCode <<< 4)) &&& 15) =
        (kind, safety) := by
  rcases asserts with ⟨alloc, boundedStack, inPlace, unboxed⟩
  cases kind <;> cases safety <;> cases alloc <;> cases boundedStack <;> cases inPlace <;>
    cases unboxed <;> exact ⟨by decide, by decide, rfl⟩

theorem definitionFlags_decode (definition : Ixon.Definition) :
    (((Ixon.packDefinitionFlags definition >>> 2) &&& 3 > 2) ||
        (Ixon.packDefinitionFlags definition &&& 3 > 2)) = false ∧
      Ixon.packDefinitionFlags definition >>> 4 = definition.asserts.toCode ∧
      Ixon.unpackDefKindSafety (Ixon.packDefinitionFlags definition &&& 15) =
        (definition.kind, definition.safety) :=
  definitionFlags_decode' definition.kind definition.safety definition.asserts

theorem getBool_reads (value : Bool) :
    Reads (Ixon.Serialize.get (α := Bool))
      [if value then 1 else 0].toByteArray value := by
  cases value <;> intro before after <;>
    change (EStateM.bind Ixon.getU8 _) _ = _
  all_goals rw [EStateM.bind, getU8_reads _ before after]
  all_goals rfl

theorem putDefAssertsExt_writes (asserts : Ixon.DefAsserts) :
    Writes (Ixon.putDefAssertsExt asserts) (defAssertsExtBytes asserts) := by
  unfold Ixon.putDefAssertsExt defAssertsExtBytes
  split
  · exact putU8_writes _
  · exact Writes.pure

theorem getDefAssertsExt_reads (asserts : Ixon.DefAsserts) :
    Reads (Ixon.getDefAssertsExt asserts.toCode) (defAssertsExtBytes asserts)
      asserts.extCode := by
  have hext := asserts.toCode_ext
  unfold Ixon.getDefAssertsExt defAssertsExtBytes
  by_cases hz : asserts.extCode = 0
  · have hbit : (asserts.toCode &&& 8 == 8) = false := by rw [hext, hz]; rfl
    rw [hbit, hz]
    exact Reads.pure 0
  · have hbit : (asserts.toCode &&& 8 == 8) = true := by rw [hext]; simpa using hz
    have hne : (asserts.extCode != 0) = true := by simpa using hz
    rw [hbit, hne]
    exact getU8_reads _

theorem putDefinition_writes (definition : Ixon.Definition)
    (htyp : Ixon.Expr.wireWF definition.typ)
    (hvalue : Ixon.Expr.wireWF definition.value) :
    Writes (Ixon.putDefinition definition) (definitionBytes definition) := by
  have hwrite :=
    (putU8_writes (Ixon.packDefinitionFlags definition)).bind
      ((putDefAssertsExt_writes definition.asserts).bind
        ((putTag0_writes definition.lvls).bind
          ((Expr.putExpr_writes_spine definition.typ htyp).bind
            (Expr.putExpr_writes_spine definition.value hvalue))))
  simpa [Ixon.putDefinition, definitionBytes, ByteArray.append_assoc] using
    hwrite

theorem putAxiom_writes (axiomInfo : Ixon.Axiom)
    (htyp : Ixon.Expr.wireWF axiomInfo.typ) :
    Writes (Ixon.putAxiom axiomInfo) (axiomBytes axiomInfo) := by
  have hwrite :=
    (putU8_writes (if axiomInfo.isUnsafe then 1 else 0)).bind
      ((putTag0_writes axiomInfo.lvls).bind
        (Expr.putExpr_writes_spine axiomInfo.typ htyp))
  simpa [Ixon.putAxiom, axiomBytes, ByteArray.append_assoc] using hwrite

theorem getDefinition_reads (definition : Ixon.Definition)
    (htyp : Ixon.Expr.wireWF definition.typ)
    (hvalue : Ixon.Expr.wireWF definition.value) :
    Reads Ixon.getDefinition (definitionBytes definition) definition := by
  obtain ⟨hvalid, hcode, hunpack⟩ := definitionFlags_decode definition
  have hkind := getU8_reads (Ixon.packDefinitionFlags definition)
  have hextRead := getDefAssertsExt_reads definition.asserts
  have hlvls := getTag0_reads definition.lvls
  have htypRead := Expr.getExpr_reads_spine definition.typ htyp
  have hvalueRead := Expr.getExpr_reads_spine definition.value hvalue
  have hreturn := Reads.pure definition
  have hafterValue := Reads.bind
    (next := fun value : Ixon.Expr =>
      (pure ({ definition with value } : Ixon.Definition) :
        Ixon.GetM Ixon.Definition))
    hvalueRead hreturn
  have hafterTyp := Reads.bind
    (next := fun typ : Ixon.Expr => do
      let value ← Ixon.getExpr
      return ({ definition with typ, value } : Ixon.Definition))
    htypRead hafterValue
  have hafterLvls := Reads.bind
    (next := fun lvls : Ixon.TagN => do
      let typ ← Ixon.getExpr
      let value ← Ixon.getExpr
      return ({ definition with lvls := lvls.value, typ, value } :
        Ixon.Definition))
    hlvls hafterTyp
  have hafterLvls' : Reads
      (match Ixon.unpackDefKindSafety (Ixon.packDefinitionFlags definition &&& 15) with
        | (kind, safety) => do
          let lvls := (← Ixon.getTagN 0).value
          let typ ← Ixon.getExpr
          let value ← Ixon.getExpr
          return (⟨kind, safety, definition.asserts, lvls, typ, value⟩ : Ixon.Definition))
      (tag0Bytes definition.lvls ++ Expr.spineWireEncode definition.typ ++
        Expr.spineWireEncode definition.value)
      definition := by
    rw [hunpack]
    simpa [ByteArray.append_assoc] using hafterLvls
  have hdecoded : Reads
      (do
        let some asserts := Ixon.DefAsserts.ofCodes? (Ixon.packDefinitionFlags definition >>> 4)
            definition.asserts.extCode
          | throw s!"invalid definition assertions {Ixon.packDefinitionFlags definition >>> 4} {definition.asserts.extCode}"
        let (kind, safety) := Ixon.unpackDefKindSafety (Ixon.packDefinitionFlags definition &&& 15)
        let lvls := (← Ixon.getTagN 0).value
        let typ ← Ixon.getExpr
        let value ← Ixon.getExpr
        return (⟨kind, safety, asserts, lvls, typ, value⟩ : Ixon.Definition))
      (tag0Bytes definition.lvls ++ Expr.spineWireEncode definition.typ ++
        Expr.spineWireEncode definition.value) definition := by
    rw [hcode, Ixon.DefAsserts.ofCodes?_toCode]
    exact hafterLvls'
  have hafterExt := Reads.bind
    (next := fun ext : UInt8 => do
      let some asserts := Ixon.DefAsserts.ofCodes? (Ixon.packDefinitionFlags definition >>> 4) ext
        | throw s!"invalid definition assertions {Ixon.packDefinitionFlags definition >>> 4} {ext}"
      let (kind, safety) := Ixon.unpackDefKindSafety (Ixon.packDefinitionFlags definition &&& 15)
      let lvls := (← Ixon.getTagN 0).value
      let typ ← Ixon.getExpr
      let value ← Ixon.getExpr
      return (⟨kind, safety, asserts, lvls, typ, value⟩ : Ixon.Definition))
    (hcode ▸ hextRead) hdecoded
  have hchecked : Reads
      (do
        let packed := Ixon.packDefinitionFlags definition
        if (packed >>> 2) &&& 3 > 2 || (packed &&& 3) > 2 then
          throw "invalid definition kind/safety"
        let ext ← Ixon.getDefAssertsExt (packed >>> 4)
        let some asserts := Ixon.DefAsserts.ofCodes? (packed >>> 4) ext
          | throw s!"invalid definition assertions {packed >>> 4} {ext}"
        let (kind, safety) := Ixon.unpackDefKindSafety (packed &&& 15)
        let lvls := (← Ixon.getTagN 0).value
        let typ ← Ixon.getExpr
        let value ← Ixon.getExpr
        return (⟨kind, safety, asserts, lvls, typ, value⟩ : Ixon.Definition))
      (defAssertsExtBytes definition.asserts ++ (tag0Bytes definition.lvls ++
        Expr.spineWireEncode definition.typ ++ Expr.spineWireEncode definition.value))
      definition := by
    simpa only [hvalid, Bool.false_eq_true, ite_false] using hafterExt
  have hall := Reads.bind
    (next := fun packed : UInt8 => do
      if (packed >>> 2) &&& 3 > 2 || (packed &&& 3) > 2 then
        throw "invalid definition kind/safety"
      let ext ← Ixon.getDefAssertsExt (packed >>> 4)
      let some asserts := Ixon.DefAsserts.ofCodes? (packed >>> 4) ext
        | throw s!"invalid definition assertions {packed >>> 4} {ext}"
      let (kind, safety) := Ixon.unpackDefKindSafety (packed &&& 15)
      let lvls := (← Ixon.getTagN 0).value
      let typ ← Ixon.getExpr
      let value ← Ixon.getExpr
      return (⟨kind, safety, asserts, lvls, typ, value⟩ : Ixon.Definition))
    hkind hchecked
  have hbytes : definitionBytes definition =
      [Ixon.packDefinitionFlags definition].toByteArray ++
        (defAssertsExtBytes definition.asserts ++ (tag0Bytes definition.lvls ++
          Expr.spineWireEncode definition.typ ++ Expr.spineWireEncode definition.value)) := by
    simp only [definitionBytes, ByteArray.append_assoc]
  rw [hbytes]
  exact hall

theorem getAxiom_reads (axiomInfo : Ixon.Axiom)
    (htyp : Ixon.Expr.wireWF axiomInfo.typ) :
    Reads Ixon.getAxiom (axiomBytes axiomInfo) axiomInfo := by
  have hbool := getBool_reads axiomInfo.isUnsafe
  have hlvls := getTag0_reads axiomInfo.lvls
  have htypRead := Expr.getExpr_reads_spine axiomInfo.typ htyp
  have hreturn := Reads.pure axiomInfo
  have hafterTyp := Reads.bind
    (next := fun typ : Ixon.Expr =>
      (pure ({ axiomInfo with typ } : Ixon.Axiom) : Ixon.GetM Ixon.Axiom))
    htypRead hreturn
  have hafterLvls := Reads.bind
    (next := fun lvls : Ixon.TagN => do
      let typ ← Ixon.getExpr
      return ({ axiomInfo with lvls := lvls.value, typ } : Ixon.Axiom))
    hlvls hafterTyp
  have hall := Reads.bind
    (next := fun isUnsafe : Bool => do
      let lvls := (← Ixon.getTagN 0).value
      let typ ← Ixon.getExpr
      return (⟨isUnsafe, lvls, typ⟩ : Ixon.Axiom))
    hbool hafterLvls
  simpa [Ixon.getAxiom, axiomBytes, ByteArray.append_assoc] using hall

theorem runGet_runPut_definition (definition : Ixon.Definition)
    (htyp : Ixon.Expr.wireWF definition.typ)
    (hvalue : Ixon.Expr.wireWF definition.value) :
    Ixon.runGet Ixon.getDefinition (Ixon.runPut (Ixon.putDefinition definition)) =
      .ok definition := by
  rw [(putDefinition_writes definition htyp hvalue).runPut]
  unfold Ixon.runGet
  have hread := getDefinition_reads definition htyp hvalue
    ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hread
  change EStateM.run Ixon.getDefinition { bytes := definitionBytes definition } = _
    at hread
  rw [hread]

theorem runGet_runPut_axiom (axiomInfo : Ixon.Axiom)
    (htyp : Ixon.Expr.wireWF axiomInfo.typ) :
    Ixon.runGet Ixon.getAxiom (Ixon.runPut (Ixon.putAxiom axiomInfo)) =
      .ok axiomInfo := by
  rw [(putAxiom_writes axiomInfo htyp).runPut]
  unfold Ixon.runGet
  have hread := getAxiom_reads axiomInfo htyp
    ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hread
  change EStateM.run Ixon.getAxiom { bytes := axiomBytes axiomInfo } = _ at hread
  rw [hread]

inductive CoreInfoWireWF : Ixon.ConstantInfo → Prop where
  | defn {definition : Ixon.Definition} :
      Ixon.Expr.wireWF definition.typ →
      Ixon.Expr.wireWF definition.value →
      CoreInfoWireWF (.defn definition)
  | axio {axiomInfo : Ixon.Axiom} :
      Ixon.Expr.wireWF axiomInfo.typ →
      CoreInfoWireWF (.axio axiomInfo)

def infoBytes : Ixon.ConstantInfo → ByteArray
  | .defn definition =>
      tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_DEFN ++
        definitionBytes definition
  | .axio axiomInfo =>
      tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_AXIO ++
        axiomBytes axiomInfo
  | _ => ByteArray.empty

theorem reads_map {getm : Ixon.GetM α} {bytes : ByteArray} {value : α}
    (f : α → β) (h : Reads getm bytes value) :
    Reads (f <$> getm) bytes (f value) := by
  intro before after
  rw [map_eq_pure_bind]
  change (EStateM.bind getm (fun value => pure (f value))) _ = _
  rw [EStateM.bind, h]
  rfl

def getInfoFromTag (tag : Ixon.TagN) : Ixon.GetM Ixon.ConstantInfo := do
  if tag.flag == Ixon.Constant.FLAG_MUTS then
    let mut ms := #[]
    for _ in [0:tag.value.toNat] do
      ms := ms.push (← Ixon.getMutConst)
    return Ixon.ConstantInfo.muts ms
  else if tag.flag == Ixon.Constant.FLAG then
    match tag.value with
    | 0 => Ixon.ConstantInfo.defn <$> Ixon.getDefinition
    | 1 => Ixon.ConstantInfo.recr <$> Ixon.getRecursor
    | 2 => Ixon.ConstantInfo.axio <$> Ixon.getAxiom
    | 3 => Ixon.ConstantInfo.quot <$> Ixon.getQuotient
    | 4 => Ixon.ConstantInfo.cPrj <$> Ixon.getConstructorProj
    | 5 => Ixon.ConstantInfo.rPrj <$> Ixon.getRecursorProj
    | 6 => Ixon.ConstantInfo.iPrj <$> Ixon.getInductiveProj
    | 7 => Ixon.ConstantInfo.dPrj <$> Ixon.getDefinitionProj
    | v => throw s!"getConstantInfo: invalid variant {v}"
  else
    throw s!"getConstantInfo: invalid flag {tag.flag}"

theorem getConstantInfo_eq :
    Ixon.getConstantInfo = ((Ixon.getTagN 4) >>= getInfoFromTag) := by
  rfl

theorem putConstantInfo_writes_core (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Writes (Ixon.putConstantInfo info) (infoBytes info) := by
  cases h with
  | defn htyp hvalue =>
    have hwrite :=
      (putTag4_writes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_DEFN).bind
        (putDefinition_writes _ htyp hvalue)
    simpa [Ixon.putConstantInfo, infoBytes, seqRight_eq_bind] using hwrite
  | axio htyp =>
    have hwrite :=
      (putTag4_writes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_AXIO).bind
        (putAxiom_writes _ htyp)
    simpa [Ixon.putConstantInfo, infoBytes, seqRight_eq_bind] using hwrite

theorem getConstantInfo_reads_core (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Reads Ixon.getConstantInfo (infoBytes info) info := by
  cases h with
  | @defn definition htyp hvalue =>
    have htag := getTag4_reads Ixon.Constant.FLAG
      Ixon.ConstantInfo.CONST_DEFN (by decide)
    have hdefinition := getDefinition_reads definition htyp hvalue
    have htail : Reads
        (getInfoFromTag
          ⟨Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_DEFN⟩)
        (definitionBytes definition) (.defn definition) := by
      simpa [getInfoFromTag, Ixon.Constant.FLAG,
        Ixon.Constant.FLAG_MUTS, Ixon.ConstantInfo.CONST_DEFN] using
          reads_map Ixon.ConstantInfo.defn hdefinition
    have hall := Reads.bind (next := getInfoFromTag) htag htail
    rw [getConstantInfo_eq]
    simpa [infoBytes] using hall
  | @axio axiomInfo htyp =>
    have htag := getTag4_reads Ixon.Constant.FLAG
      Ixon.ConstantInfo.CONST_AXIO (by decide)
    have haxiom := getAxiom_reads axiomInfo htyp
    have htail : Reads
        (getInfoFromTag
          ⟨Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_AXIO⟩)
        (axiomBytes axiomInfo) (.axio axiomInfo) := by
      simpa [getInfoFromTag, Ixon.Constant.FLAG,
        Ixon.Constant.FLAG_MUTS, Ixon.ConstantInfo.CONST_AXIO] using
          reads_map Ixon.ConstantInfo.axio haxiom
    have hall := Reads.bind (next := getInfoFromTag) htag htail
    rw [getConstantInfo_eq]
    simpa [infoBytes] using hall

theorem runGet_runPut_constantInfo_core (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Ixon.runGet Ixon.getConstantInfo (Ixon.runPut (Ixon.putConstantInfo info)) =
      .ok info := by
  rw [(putConstantInfo_writes_core info h).runPut]
  unfold Ixon.runGet
  have hread := getConstantInfo_reads_core info h
    ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hread
  change EStateM.run Ixon.getConstantInfo { bytes := infoBytes info } = _ at hread
  rw [hread]

def emptyConstant (info : Ixon.ConstantInfo) : Ixon.Constant :=
  ⟨info, #[], #[], #[], #[]⟩

def emptyConstantBytes (info : Ixon.ConstantInfo) : ByteArray :=
  infoBytes info ++ tag0Bytes 0 ++ tag0Bytes 0 ++ tag0Bytes 0 ++ tag0Bytes 0

def getConstantUnivs (info : Ixon.ConstantInfo)
    (sharing : Array Ixon.Expr) (refs : Array Address) :
    Ixon.GetM Ixon.Constant := do
  let numUnivs := (← Ixon.getTagN 0).value.toNat
  let mut univs : Array Ixon.Univ := #[]
  for _ in [0:numUnivs] do
    univs := univs.push (← Ixon.getUniv)
  let binders ← Ixon.getBinders
  return ⟨info, sharing, refs, univs, binders⟩

def getConstantRefs (info : Ixon.ConstantInfo)
    (sharing : Array Ixon.Expr) : Ixon.GetM Ixon.Constant := do
  let numRefs := (← Ixon.getTagN 0).value.toNat
  let mut refs : Array Address := #[]
  for _ in [0:numRefs] do
    refs := refs.push (← Ixon.Serialize.get)
  getConstantUnivs info sharing refs

def getConstantAfterInfo (info : Ixon.ConstantInfo) :
    Ixon.GetM Ixon.Constant := do
  let numSharing := (← Ixon.getTagN 0).value.toNat
  let mut sharing : Array Ixon.Expr := #[]
  for _ in [0:numSharing] do
    sharing := sharing.push (← Ixon.getExpr)
  getConstantRefs info sharing

theorem getConstant_eq :
    Ixon.getConstant = (Ixon.getConstantInfo >>= getConstantAfterInfo) := by
  unfold Ixon.getConstant Ixon.getConstantWithUnivs Ixon.getArray
    getConstantAfterInfo getConstantRefs getConstantUnivs
  simp

/-- An empty binder-data section is its count, zero. -/
theorem putBinders_writes_empty :
    Writes (Ixon.putBinders #[]) (tag0Bytes 0) := by
  simpa [Ixon.putBinders] using putTag0_writes 0

theorem getBinders_reads_empty :
    Reads Ixon.getBinders (tag0Bytes 0) #[] := by
  have htail : Reads (Ixon.getArray Ixon.getBinderBlock 0) ByteArray.empty #[] := by
    simpa [Ixon.getArray] using Reads.pure (#[] : Array Ixon.BinderBlock)
  have hall := Reads.bind
    (next := fun count : Ixon.TagN => Ixon.getArray Ixon.getBinderBlock count.value.toNat)
    (getTag0_reads 0) htail
  simpa [Ixon.getBinders] using hall

theorem putConstant_writes_core_empty (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Writes (Ixon.putConstant (emptyConstant info))
      (emptyConstantBytes info) := by
  have hwrite := (putConstantInfo_writes_core info h).bind
    ((putTag0_writes 0).bind
      ((putTag0_writes 0).bind ((putTag0_writes 0).bind putBinders_writes_empty)))
  simpa [Ixon.putConstant, emptyConstant, emptyConstantBytes,
    ByteArray.append_assoc] using hwrite

theorem getConstant_reads_core_empty (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Reads Ixon.getConstant (emptyConstantBytes info) (emptyConstant info) := by
  have hinfo := getConstantInfo_reads_core info h
  have hzero := getTag0_reads 0
  have hreturn := Reads.bind
    (next := fun binders : Array Ixon.BinderBlock =>
      (pure (⟨info, #[], #[], #[], binders⟩ : Ixon.Constant) : Ixon.GetM Ixon.Constant))
    getBinders_reads_empty (Reads.pure (emptyConstant info))
  have hunivsTail : Reads
      (do
        let mut univs : Array Ixon.Univ := #[]
        for _ in [0:0] do
          univs := univs.push (← Ixon.getUniv)
        let binders ← Ixon.getBinders
        return (⟨info, #[], #[], univs, binders⟩ : Ixon.Constant))
      (tag0Bytes 0) (emptyConstant info) := by
    simpa [emptyConstant] using hreturn
  have hunivs := Reads.bind
    (next := fun count : Ixon.TagN => do
      let mut univs : Array Ixon.Univ := #[]
      for _ in [0:count.value.toNat] do
        univs := univs.push (← Ixon.getUniv)
      let binders ← Ixon.getBinders
      return (⟨info, #[], #[], univs, binders⟩ : Ixon.Constant))
    hzero hunivsTail
  have hunivs' : Reads (getConstantUnivs info #[] #[])
      (tag0Bytes 0 ++ tag0Bytes 0) (emptyConstant info) := by
    simpa [getConstantUnivs] using hunivs
  have hrefsTail : Reads
      (do
        let mut refs : Array Address := #[]
        for _ in [0:0] do
          refs := refs.push (← Ixon.Serialize.get)
        getConstantUnivs info #[] refs)
      (tag0Bytes 0 ++ tag0Bytes 0) (emptyConstant info) := by
    simpa using hunivs'
  have hrefs := Reads.bind
    (next := fun count : Ixon.TagN => do
      let mut refs : Array Address := #[]
      for _ in [0:count.value.toNat] do
        refs := refs.push (← Ixon.Serialize.get)
      getConstantUnivs info #[] refs)
    hzero hrefsTail
  have hrefs' : Reads (getConstantRefs info #[])
      (tag0Bytes 0 ++ (tag0Bytes 0 ++ tag0Bytes 0)) (emptyConstant info) := by
    simpa [getConstantRefs] using hrefs
  have hsharingTail : Reads
      (do
        let mut sharing : Array Ixon.Expr := #[]
        for _ in [0:0] do
          sharing := sharing.push (← Ixon.getExpr)
        getConstantRefs info sharing)
      (tag0Bytes 0 ++ (tag0Bytes 0 ++ tag0Bytes 0)) (emptyConstant info) := by
    simpa using hrefs'
  have hsharing := Reads.bind
    (next := fun count : Ixon.TagN => do
      let mut sharing : Array Ixon.Expr := #[]
      for _ in [0:count.value.toNat] do
        sharing := sharing.push (← Ixon.getExpr)
      getConstantRefs info sharing)
    hzero hsharingTail
  have htail : Reads (getConstantAfterInfo info)
      (tag0Bytes 0 ++ tag0Bytes 0 ++ tag0Bytes 0 ++ tag0Bytes 0)
      (emptyConstant info) := by
    simpa [getConstantAfterInfo, ByteArray.append_assoc] using hsharing
  have hall := Reads.bind (next := getConstantAfterInfo) hinfo htail
  rw [getConstant_eq]
  simpa [emptyConstantBytes, ByteArray.append_assoc] using hall

theorem deConstant_serConstant_core_empty (info : Ixon.ConstantInfo)
    (h : CoreInfoWireWF info) :
    Ixon.deConstant (Ixon.serConstant (emptyConstant info)) =
      .ok (emptyConstant info) := by
  unfold Ixon.serConstant
  rw [(putConstant_writes_core_empty info h).runPut]
  unfold Ixon.deConstant Ixon.runGet
  have hread := getConstant_reads_core_empty info h
    ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hread
  change EStateM.run Ixon.getConstant { bytes := emptyConstantBytes info } = _
    at hread
  rw [hread]

end Ixon.Verify.Codec.Constant

namespace Ixon.Verify

abbrev CoreConstantInfoWireWF : Ixon.ConstantInfo → Prop :=
  Codec.Constant.CoreInfoWireWF

abbrev emptyCoreConstant : Ixon.ConstantInfo → Ixon.Constant :=
  Codec.Constant.emptyConstant

theorem definitionCoreInfoWireWF (definition : Ixon.Definition)
    (htyp : ExprWireWF definition.typ)
    (hvalue : ExprWireWF definition.value) :
    CoreConstantInfoWireWF (.defn definition) :=
  .defn htyp hvalue

theorem axiomCoreInfoWireWF (axiomInfo : Ixon.Axiom)
    (htyp : ExprWireWF axiomInfo.typ) :
    CoreConstantInfoWireWF (.axio axiomInfo) :=
  .axio htyp

/-- Top-level constant codec round trip for definitions and axioms with
    empty sharing/reference/universe side tables. -/
theorem deConstant_serConstant_core_empty (info : Ixon.ConstantInfo)
    (h : CoreConstantInfoWireWF info) :
    Ixon.deConstant (Ixon.serConstant (emptyCoreConstant info)) =
      .ok (emptyCoreConstant info) :=
  Codec.Constant.deConstant_serConstant_core_empty info h

end Ixon.Verify
