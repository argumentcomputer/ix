import IxCK.Ixon.Codec
import IxCK.Ixon.Wire
import IxCK.Ixon.WireCheck
import IxCK.Ixon.Bounded.Constant
import IxCK.Ixon.Verify.MutualConstant
import IxCK.Ixon.Verify.Framing
import IxCK.Ixon.Verify.ConstantBounds
import IxCK.Ixon.Verify.BoundedConstant
import IxCK.Ixon.Verify.WireCheck

/-! # Legacy v0.5 32-byte Ixon constant decoder, wire invariant, and round-trip proofs

Exact legacy v0.5 (`IxVM_A`) Ixon constant wire format, identical to the current
`Ixon` codec except that `Address` fields (projection block addresses and the
constant's `refs` table) are 32 bytes instead of 64 bytes.

Reuses all width-agnostic `Ixon` types, encoders (`putConstant`, `serConstant`), and
sub-decoders (`getDefinition`, `getRecursor`, `getAxiom`, `getQuotient`, `getMutConst`,
`getExpr`, `getUniv`, `getBinders`) verbatim, along with their verified `Reads`/`Writes`
and `ReaderBound` theorems from `IxCK.Ixon.Verify.*`.
-/

namespace IxVM.V05.Ixon

open _root_.Ixon
open _root_.Ixon.Verify.Codec
open _root_.Ixon.Verify.Codec.Constant
open _root_.Ixon.Verify.Codec.ConstantTables
open _root_.Ixon.Verify.Codec.NonrecursiveConstant
open _root_.Ixon.Verify.Codec.RecursorConstant
open _root_.Ixon.Verify.Codec.MutualConstant
open _root_.Ixon.Verify.ReaderBounds

/-! ## 32-byte address reader and wire well-formedness -/

/-- Legacy v0.5 32-byte address wire well-formedness. -/
def AddressWireWF (address : Address) : Prop :=
  address.hash.size = 32

/-- Legacy v0.5 32-byte address decoder (`IxonDeserialize::get_address`). -/
def getAddress : GetM Address :=
  Address.mk <$> getBytes 32

theorem getAddress_reads (address : Address) (h : AddressWireWF address) :
    Reads getAddress address.hash address := by
  change Reads (Address.mk <$> getBytes 32) address.hash address
  rw [← h]
  simpa using reads_map Address.mk (getBytes_reads address.hash)

theorem putAddressArray_writes (values : Array Address) :
    Writes (do for value in values do Serialize.put value)
      (listBytes Address.hash values.toList) :=
  arrayPut_writes Serialize.put Address.hash (fun _ => True) values (fun _ _ => trivial)
    (fun value _ => putAddress_writes value)

theorem getAddressArray_reads (values : Array Address)
    (h : ∀ value, value ∈ values.toList → AddressWireWF value) :
    Reads (getMany getAddress values.size)
      (listBytes Address.hash values.toList) values := by
  simpa using getMany_reads getAddress Address.hash values.toList
    (fun value hmem => getAddress_reads value (h value hmem))

theorem address_bound : ReaderBound getAddress (fun _ => 64) :=
  (getBytes_bound 32).map Address.mk _ (fun _ => Nat.le_refl _)

/-! ## Legacy v0.5 projection and constant decoders -/

def getInductiveProj : GetM InductiveProj := do
  let idx := (← getTagN 0).value
  let block ← getAddress
  return ⟨idx, block⟩

def getConstructorProj : GetM ConstructorProj := do
  let idx := (← getTagN 0).value
  let cidx := (← getTagN 0).value
  let block ← getAddress
  return ⟨idx, cidx, block⟩

def getRecursorProj : GetM RecursorProj := do
  let idx := (← getTagN 0).value
  let block ← getAddress
  return ⟨idx, block⟩

def getDefinitionProj : GetM DefinitionProj := do
  let idx := (← getTagN 0).value
  let block ← getAddress
  return ⟨idx, block⟩

def getInfoFromTag (tag : TagN) : GetM ConstantInfo :=
  if tag.flag == Constant.FLAG_MUTS then do
    let mut ms := #[]
    for _ in [0:tag.value.toNat] do
      ms := ms.push (← getMutConst)
    return .muts ms
  else if tag.flag == Constant.FLAG then
    match tag.value with
    | 0 => .defn <$> getDefinition
    | 1 => .recr <$> getRecursor
    | 2 => .axio <$> getAxiom
    | 3 => .quot <$> getQuotient
    | 4 => .cPrj <$> getConstructorProj
    | 5 => .rPrj <$> getRecursorProj
    | 6 => .iPrj <$> getInductiveProj
    | 7 => .dPrj <$> getDefinitionProj
    | v => throw s!"getConstantInfo: invalid variant {v}"
  else
    throw s!"getConstantInfo: invalid flag {tag.flag}"

def getConstantInfo : GetM ConstantInfo := do
  let tag ← getTagN 4
  getInfoFromTag tag

theorem getConstantInfo_eq : getConstantInfo = (getTagN 4 >>= getInfoFromTag) := rfl

def getConstantWithUnivs (readUnivs : Nat → GetM (Array Univ)) : GetM Constant := do
  let info ← getConstantInfo
  let numSharing := (← getTagN 0).value.toNat
  let sharing ← getArray getExpr numSharing
  let numRefs := (← getTagN 0).value.toNat
  let refs ← getArray getAddress numRefs
  let numUnivs := (← getTagN 0).value.toNat
  let univs ← readUnivs numUnivs
  let binders ← getBinders
  return ⟨info, sharing, refs, univs, binders⟩

def getConstant : GetM Constant :=
  getConstantWithUnivs (getArray getUniv)

def deConstant (bytes : ByteArray) : Except String Constant :=
  runGet getConstant bytes

def deConstantExact (bytes : ByteArray) : Except String Constant :=
  runGetExact getConstant bytes

/-! ## Legacy v0.5 wire invariants and boolean checkers -/

def ConstantInfo.wireWF : ConstantInfo → Prop
  | .defn definition => definition.wireWF
  | .recr recursor => recursor.wireWF
  | .axio axiomInfo => axiomInfo.wireWF
  | .quot quotient => quotient.wireWF
  | .cPrj projection => projection.block.hash.size = 32
  | .rPrj projection => projection.block.hash.size = 32
  | .iPrj projection => projection.block.hash.size = 32
  | .dPrj projection => projection.block.hash.size = 32
  | .muts members =>
    members.size < UInt64.size ∧ ∀ member ∈ members, member.wireWF

def Constant.wireWF (constant : Constant) : Prop :=
  ConstantInfo.wireWF constant.info ∧
  constant.sharing.size < UInt64.size ∧
  (∀ expr ∈ constant.sharing, expr.wireWF) ∧
  constant.refs.size < UInt64.size ∧
  (∀ ref ∈ constant.refs, ref.hash.size = 32) ∧
  constant.univs.size < UInt64.size ∧
  (∀ univ ∈ constant.univs, Univ.wireWF univ) ∧
  bindersWireWF constant.binders

def validInfo : ConstantInfo → Bool
  | .defn d => WireCheck.validDefinition d
  | .recr r => WireCheck.validRecursor r
  | .axio a => WireCheck.validExpr a.typ
  | .quot q => WireCheck.validExpr q.typ
  | .cPrj p => p.block.hash.size == 32
  | .rPrj p => p.block.hash.size == 32
  | .iPrj p => p.block.hash.size == 32
  | .dPrj p => p.block.hash.size == 32
  | .muts members => WireCheck.validArray members WireCheck.validMutConst

def validConstant (constant : Constant) : Bool :=
  validInfo constant.info &&
    WireCheck.validArray constant.sharing WireCheck.validExpr &&
    WireCheck.validArray constant.refs (fun address => address.hash.size == 32) &&
    WireCheck.validArray constant.univs WireCheck.validUniv &&
    WireCheck.validArray constant.binders WireCheck.validBinderBlock

@[simp] theorem validInfo_iff (info : ConstantInfo) :
    validInfo info = true ↔ ConstantInfo.wireWF info := by
  cases info <;> simp [validInfo, ConstantInfo.wireWF, Axiom.wireWF, Quotient.wireWF,
    WireCheck.validArray, -Array.all_eq_true, Array.all_eq_true']

theorem validConstant_iff (constant : Constant) :
    validConstant constant = true ↔ Constant.wireWF constant := by
  simp [validConstant, Constant.wireWF, bindersWireWF, WireCheck.validArray,
    -Array.all_eq_true, Array.all_eq_true', and_assoc]

/-! ## Compositional `Reads` / `Writes` and full round-trip (`deConstantExact_serConstant`) -/

theorem getInductiveProj_reads (projection : InductiveProj)
    (hblock : AddressWireWF projection.block) :
    Reads getInductiveProj (inductiveProjBytes projection) projection := by
  have hidx := getTag0_reads projection.idx
  have hblockRead := getAddress_reads projection.block hblock
  have hreturn := Reads.pure projection
  have hafterBlock := Reads.bind
    (next := fun block : Address =>
      (pure ({ projection with block } : InductiveProj) : GetM InductiveProj))
    hblockRead hreturn
  have hall := Reads.bind
    (next := fun idx : TagN => do
      let block ← getAddress
      return (⟨idx.value, block⟩ : InductiveProj))
    hidx hafterBlock
  simpa [getInductiveProj, inductiveProjBytes] using hall

theorem getConstructorProj_reads (projection : ConstructorProj)
    (hblock : AddressWireWF projection.block) :
    Reads getConstructorProj (constructorProjBytes projection) projection := by
  have hidx := getTag0_reads projection.idx
  have hcidx := getTag0_reads projection.cidx
  have hblockRead := getAddress_reads projection.block hblock
  have hreturn := Reads.pure projection
  have hafterBlock := Reads.bind
    (next := fun block : Address =>
      (pure ({ projection with block } : ConstructorProj) : GetM ConstructorProj))
    hblockRead hreturn
  have hafterCidx := Reads.bind
    (next := fun cidx : TagN => do
      let block ← getAddress
      return ({ projection with cidx := cidx.value, block } : ConstructorProj))
    hcidx hafterBlock
  have hall := Reads.bind
    (next := fun idx : TagN => do
      let cidx := (← getTagN 0).value
      let block ← getAddress
      return (⟨idx.value, cidx, block⟩ : ConstructorProj))
    hidx hafterCidx
  simpa [getConstructorProj, constructorProjBytes, ByteArray.append_assoc] using hall

theorem getRecursorProj_reads (projection : RecursorProj)
    (hblock : AddressWireWF projection.block) :
    Reads getRecursorProj (recursorProjBytes projection) projection := by
  have hidx := getTag0_reads projection.idx
  have hblockRead := getAddress_reads projection.block hblock
  have hreturn := Reads.pure projection
  have hafterBlock := Reads.bind
    (next := fun block : Address =>
      (pure ({ projection with block } : RecursorProj) : GetM RecursorProj))
    hblockRead hreturn
  have hall := Reads.bind
    (next := fun idx : TagN => do
      let block ← getAddress
      return (⟨idx.value, block⟩ : RecursorProj))
    hidx hafterBlock
  simpa [getRecursorProj, recursorProjBytes] using hall

theorem getDefinitionProj_reads (projection : DefinitionProj)
    (hblock : AddressWireWF projection.block) :
    Reads getDefinitionProj (definitionProjBytes projection) projection := by
  have hidx := getTag0_reads projection.idx
  have hblockRead := getAddress_reads projection.block hblock
  have hreturn := Reads.pure projection
  have hafterBlock := Reads.bind
    (next := fun block : Address =>
      (pure ({ projection with block } : DefinitionProj) : GetM DefinitionProj))
    hblockRead hreturn
  have hall := Reads.bind
    (next := fun idx : TagN => do
      let block ← getAddress
      return (⟨idx.value, block⟩ : DefinitionProj))
    hidx hafterBlock
  simpa [getDefinitionProj, definitionProjBytes] using hall

inductive NonrecursiveInfoWireWF : ConstantInfo → Prop where
  | defn {definition : Definition} :
      Expr.wireWF definition.typ → Expr.wireWF definition.value →
      NonrecursiveInfoWireWF (.defn definition)
  | axio {axiomInfo : Axiom} :
      Expr.wireWF axiomInfo.typ → NonrecursiveInfoWireWF (.axio axiomInfo)
  | quot {quotient : Quotient} :
      Expr.wireWF quotient.typ → NonrecursiveInfoWireWF (.quot quotient)
  | cPrj {projection : ConstructorProj} :
      AddressWireWF projection.block → NonrecursiveInfoWireWF (.cPrj projection)
  | rPrj {projection : RecursorProj} :
      AddressWireWF projection.block → NonrecursiveInfoWireWF (.rPrj projection)
  | iPrj {projection : InductiveProj} :
      AddressWireWF projection.block → NonrecursiveInfoWireWF (.iPrj projection)
  | dPrj {projection : DefinitionProj} :
      AddressWireWF projection.block → NonrecursiveInfoWireWF (.dPrj projection)

structure NonrecursiveConstantWireWF (constant : Constant) : Prop where
  info : NonrecursiveInfoWireWF constant.info
  sharingCount : ArrayCountWF constant.sharing
  sharingEntries : ∀ value, value ∈ constant.sharing.toList → Expr.wireWF value
  refsCount : ArrayCountWF constant.refs
  refsEntries : ∀ value, value ∈ constant.refs.toList → AddressWireWF value
  univsCount : ArrayCountWF constant.univs
  univsEntries : ∀ value, value ∈ constant.univs.toList →
    _root_.Ixon.Verify.Codec.Univ.WireWF value
  binders : bindersWireWF constant.binders

theorem putConstantInfo_writes_nonrecursive (info : ConstantInfo)
    (h : NonrecursiveInfoWireWF info) :
    Writes (putConstantInfo info) (nonrecursiveInfoBytes info) := by
  cases h with
  | defn htyp hvalue =>
    simpa [nonrecursiveInfoBytes, infoBytes] using
      putConstantInfo_writes_core _ (.defn htyp hvalue)
  | axio htyp =>
    simpa [nonrecursiveInfoBytes, infoBytes] using
      putConstantInfo_writes_core _ (.axio htyp)
  | quot htyp =>
    simpa [putConstantInfo, nonrecursiveInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_QUOT).bind (putQuotient_writes _ htyp)
  | cPrj _ =>
    simpa [putConstantInfo, nonrecursiveInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_CPRJ).bind (putConstructorProj_writes _)
  | rPrj _ =>
    simpa [putConstantInfo, nonrecursiveInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_RPRJ).bind (putRecursorProj_writes _)
  | iPrj _ =>
    simpa [putConstantInfo, nonrecursiveInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_IPRJ).bind (putInductiveProj_writes _)
  | dPrj _ =>
    simpa [putConstantInfo, nonrecursiveInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_DPRJ).bind (putDefinitionProj_writes _)

theorem putConstant_writes_nonrecursive (constant : Constant)
    (h : NonrecursiveConstantWireWF constant) :
    Writes (putConstant constant) (nonrecursiveConstantBytes constant) := by
  have hwrite :=
    (putConstantInfo_writes_nonrecursive constant.info h.info).bind
      ((putTag0_writes constant.sharing.size.toUInt64).bind
        ((putExprArray_writes constant.sharing h.sharingEntries).bind
          ((putTag0_writes constant.refs.size.toUInt64).bind
            ((putAddressArray_writes constant.refs).bind
              ((putTag0_writes constant.univs.size.toUInt64).bind
                ((putUnivArray_writes constant.univs h.univsEntries).bind
                  (putBinders_writes constant.binders)))))))
  simpa [putConstant, nonrecursiveConstantBytes, ByteArray.append_assoc] using hwrite

private theorem getConstantInfo_reads_variant (variant : UInt64)
    (getm : GetM α) (bytes : ByteArray) (value : α) (wrap : α → ConstantInfo)
    (hdispatch : getInfoFromTag ⟨Constant.FLAG, variant⟩ = wrap <$> getm)
    (hread : Reads getm bytes value) :
    Reads getConstantInfo (tag4Bytes Constant.FLAG variant ++ bytes) (wrap value) := by
  have htag := getTag4_reads Constant.FLAG variant (by decide)
  have htail : Reads (getInfoFromTag ⟨Constant.FLAG, variant⟩) bytes (wrap value) := by
    rw [hdispatch]
    exact reads_map wrap hread
  rw [getConstantInfo_eq]
  exact Reads.bind (next := getInfoFromTag) htag htail

theorem putConstantInfo_writes (info : ConstantInfo) (h : ConstantInfo.wireWF info) :
    Writes (putConstantInfo info) (constantInfoBytes info) := by
  cases info with
  | defn d =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.defn d) (.defn h.1 h.2)
  | axio a =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.axio a) (.axio h)
  | quot q =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.quot q) (.quot h)
  | cPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.cPrj p) (.cPrj h)
  | rPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.rPrj p) (.rPrj h)
  | iPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.iPrj p) (.iPrj h)
  | dPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      putConstantInfo_writes_nonrecursive (.dPrj p) (.dPrj h)
  | recr r =>
    have hr := recursorWireWF_of_catalog r h
    simpa [putConstantInfo, constantInfoBytes, standaloneInfoBytes, seqRight_eq_bind] using
      (putTag4_writes Constant.FLAG ConstantInfo.CONST_RECR).bind (putRecursor_writes r hr)
  | muts ms =>
    have hms : ∀ m, m ∈ ms.toList → MutConstWireWF m := fun m hm =>
      mutConstWireWF_of_catalog m (h.2 m (Array.mem_toList_iff.mp hm))
    simpa [putConstantInfo, constantInfoBytes] using
      (putTag4_writes Constant.FLAG_MUTS ms.size.toUInt64).bind (putMutConstArray_writes ms hms)

theorem getConstantInfo_reads (info : ConstantInfo) (h : ConstantInfo.wireWF info) :
    Reads getConstantInfo (constantInfoBytes info) info := by
  cases info with
  | defn d =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_DEFN getDefinition (definitionBytes d) d
        ConstantInfo.defn
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_DEFN])
        (getDefinition_reads d h.1 h.2)
  | axio a =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_AXIO getAxiom (axiomBytes a) a
        ConstantInfo.axio
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_AXIO])
        (getAxiom_reads a h)
  | quot q =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_QUOT getQuotient (quotientBytes q) q
        ConstantInfo.quot
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_QUOT])
        (getQuotient_reads q h)
  | cPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_CPRJ getConstructorProj
        (constructorProjBytes p) p ConstantInfo.cPrj
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_CPRJ])
        (getConstructorProj_reads p h)
  | rPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_RPRJ getRecursorProj
        (recursorProjBytes p) p ConstantInfo.rPrj
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_RPRJ])
        (getRecursorProj_reads p h)
  | iPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_IPRJ getInductiveProj
        (inductiveProjBytes p) p ConstantInfo.iPrj
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_IPRJ])
        (getInductiveProj_reads p h)
  | dPrj p =>
    simpa [constantInfoBytes, standaloneInfoBytes, nonrecursiveInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_DPRJ getDefinitionProj
        (definitionProjBytes p) p ConstantInfo.dPrj
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_DPRJ])
        (getDefinitionProj_reads p h)
  | recr r =>
    have hr := recursorWireWF_of_catalog r h
    simpa [constantInfoBytes, standaloneInfoBytes] using
      getConstantInfo_reads_variant ConstantInfo.CONST_RECR getRecursor (recursorBytes r) r
        ConstantInfo.recr
        (by simp [getInfoFromTag, Constant.FLAG, Constant.FLAG_MUTS, ConstantInfo.CONST_RECR])
        (getRecursor_reads r hr)
  | muts ms =>
    have hms : ∀ m, m ∈ ms.toList → MutConstWireWF m := fun m hm =>
      mutConstWireWF_of_catalog m (h.2 m (Array.mem_toList_iff.mp hm))
    have htag := getTag4_reads Constant.FLAG_MUTS ms.size.toUInt64 (by decide)
    have hdecode := arrayCount_decode ms h.1
    have hmembers := getMutConstArray_reads ms hms
    have htail : Reads (getInfoFromTag ⟨Constant.FLAG_MUTS, ms.size.toUInt64⟩)
        (listBytes mutConstBytes ms.toList) (.muts ms) := by
      have hret := Reads.bind
        (next := fun xs : Array MutConst => (pure (ConstantInfo.muts xs) : GetM ConstantInfo))
        hmembers (Reads.pure (ConstantInfo.muts ms))
      simpa [getInfoFromTag, Constant.FLAG_MUTS, getMany, hdecode] using hret
    rw [getConstantInfo_eq]
    simpa [constantInfoBytes] using Reads.bind (next := getInfoFromTag) htag htail

private def getConstantAfterInfo (info : ConstantInfo) : GetM Constant := do
  let numSharing := (← getTagN 0).value.toNat
  let sharing ← getArray getExpr numSharing
  let numRefs := (← getTagN 0).value.toNat
  let refs ← getArray getAddress numRefs
  let numUnivs := (← getTagN 0).value.toNat
  let univs ← getArray getUniv numUnivs
  let binders ← getBinders
  return ⟨info, sharing, refs, univs, binders⟩

private theorem getConstant_eq_afterInfo :
    getConstant = (getConstantInfo >>= getConstantAfterInfo) := rfl

private theorem getConstantAfterInfo_reads (constant : Constant) (h : Constant.wireWF constant) :
    Reads (getConstantAfterInfo constant.info)
      (tag0Bytes constant.sharing.size.toUInt64 ++
        listBytes _root_.Ixon.Verify.Codec.Expr.spineWireEncode constant.sharing.toList ++
        tag0Bytes constant.refs.size.toUInt64 ++
        listBytes Address.hash constant.refs.toList ++
        tag0Bytes constant.univs.size.toUInt64 ++
        listBytes _root_.Ixon.Verify.Codec.Univ.wireEncode constant.univs.toList ++
        bindersBytes constant.binders)
      constant := by
  obtain ⟨_, hsc, hse, hrc, hre, huc, hue, hbind⟩ := h
  have hse' : ∀ v, v ∈ constant.sharing.toList → Expr.wireWF v :=
    fun v hv => hse v (Array.mem_toList_iff.mp hv)
  have hre' : ∀ v, v ∈ constant.refs.toList → AddressWireWF v :=
    fun v hv => hre v (Array.mem_toList_iff.mp hv)
  have hue' : ∀ v, v ∈ constant.univs.toList → _root_.Ixon.Verify.Codec.Univ.WireWF v :=
    fun v hv => hue v (Array.mem_toList_iff.mp hv)
  have hbindR := Reads.bind
    (next := fun binders : Array BinderBlock =>
      (pure ({ constant with binders } : Constant) : GetM Constant))
    (getBinders_reads constant.binders hbind) (Reads.pure constant)
  have hunivsR := Reads.bind
    (next := fun univs : Array Univ => do
      let binders ← getBinders
      return ({ constant with univs, binders } : Constant))
    (by simpa [getMany_eq_getArray] using getUnivArray_reads constant.univs hue') hbindR
  have hunivsCountR := Reads.bind
    (next := fun numUnivs : TagN => do
      let univs ← getArray getUniv numUnivs.value.toNat
      let binders ← getBinders
      return ({ constant with univs, binders } : Constant))
    (getTag0_reads constant.univs.size.toUInt64)
    (by simpa [arrayCount_decode constant.univs huc] using hunivsR)
  have hrefsR := Reads.bind
    (next := fun refs : Array Address => do
      let numUnivs := (← getTagN 0).value.toNat
      let univs ← getArray getUniv numUnivs
      let binders ← getBinders
      return ({ constant with refs, univs, binders } : Constant))
    (by simpa [getMany_eq_getArray] using getAddressArray_reads constant.refs hre') hunivsCountR
  have hrefsCountR := Reads.bind
    (next := fun numRefs : TagN => do
      let refs ← getArray getAddress numRefs.value.toNat
      let numUnivs := (← getTagN 0).value.toNat
      let univs ← getArray getUniv numUnivs
      let binders ← getBinders
      return ({ constant with refs, univs, binders } : Constant))
    (getTag0_reads constant.refs.size.toUInt64)
    (by simpa [arrayCount_decode constant.refs hrc] using hrefsR)
  have hsharingR := Reads.bind
    (next := fun sharing : Array Expr => do
      let numRefs := (← getTagN 0).value.toNat
      let refs ← getArray getAddress numRefs
      let numUnivs := (← getTagN 0).value.toNat
      let univs ← getArray getUniv numUnivs
      let binders ← getBinders
      return ({ constant with sharing, refs, univs, binders } : Constant))
    (by simpa [getMany_eq_getArray] using getExprArray_reads constant.sharing hse') hrefsCountR
  have hsharingCountR := Reads.bind
    (next := fun numSharing : TagN => do
      let sharing ← getArray getExpr numSharing.value.toNat
      let numRefs := (← getTagN 0).value.toNat
      let refs ← getArray getAddress numRefs
      let numUnivs := (← getTagN 0).value.toNat
      let univs ← getArray getUniv numUnivs
      let binders ← getBinders
      return ({ constant with sharing, refs, univs, binders } : Constant))
    (getTag0_reads constant.sharing.size.toUInt64)
    (by simpa [arrayCount_decode constant.sharing hsc] using hsharingR)
  simpa [getConstantAfterInfo, ByteArray.append_assoc] using hsharingCountR

theorem putConstant_writes (constant : Constant) (h : Constant.wireWF constant) :
    Writes (putConstant constant) (MutualConstant.constantBytes constant) := by
  obtain ⟨hinfo, _, hse, _, _, _, hue, _⟩ := h
  have hse' : ∀ v, v ∈ constant.sharing.toList → Expr.wireWF v :=
    fun v hv => hse v (Array.mem_toList_iff.mp hv)
  have hue' : ∀ v, v ∈ constant.univs.toList → _root_.Ixon.Verify.Codec.Univ.WireWF v :=
    fun v hv => hue v (Array.mem_toList_iff.mp hv)
  have hwrite := (putConstantInfo_writes constant.info hinfo).bind
    ((putTag0_writes constant.sharing.size.toUInt64).bind
      ((putExprArray_writes constant.sharing hse').bind
        ((putTag0_writes constant.refs.size.toUInt64).bind
          ((putAddressArray_writes constant.refs).bind
            ((putTag0_writes constant.univs.size.toUInt64).bind
              ((putUnivArray_writes constant.univs hue').bind
                (putBinders_writes constant.binders)))))))
  simpa [putConstant, MutualConstant.constantBytes, ByteArray.append_assoc] using hwrite

theorem getConstant_reads (constant : Constant) (h : Constant.wireWF constant) :
    Reads getConstant (MutualConstant.constantBytes constant) constant := by
  rw [getConstant_eq_afterInfo]
  have hall := Reads.bind (next := getConstantAfterInfo)
    (getConstantInfo_reads constant.info h.1) (getConstantAfterInfo_reads constant h)
  simpa [MutualConstant.constantBytes, ByteArray.append_assoc] using hall

/-- Legacy v0.5 exact serializer/decoder round-trip for every 32-byte `Constant.wireWF`. -/
theorem deConstantExact_serConstant (constant : Constant) (h : Constant.wireWF constant) :
    deConstantExact (serConstant constant) = .ok constant := by
  unfold deConstantExact serConstant
  rw [(IxVM.V05.Ixon.putConstant_writes constant h).runPut]
  exact (IxVM.V05.Ixon.getConstant_reads constant h).runGetExact

theorem deConstant_serConstant (constant : Constant) (h : Constant.wireWF constant) :
    deConstant (serConstant constant) = .ok constant := by
  unfold deConstant serConstant
  rw [(IxVM.V05.Ixon.putConstant_writes constant h).runPut]
  unfold runGet
  have hread := IxVM.V05.Ixon.getConstant_reads constant h ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty,
    ByteArray.size_empty, Nat.zero_add] at hread
  change EStateM.run getConstant { bytes := MutualConstant.constantBytes constant } = _ at hread
  rw [hread]

theorem deConstantExact_noTrailing (constant : Constant) (h : Constant.wireWF constant)
    (suffix : ByteArray) (nonempty : suffix.size ≠ 0) :
    (deConstantExact (serConstant constant ++ suffix)).isOk = false := by
  unfold deConstantExact serConstant
  rw [(IxVM.V05.Ixon.putConstant_writes constant h).runPut]
  exact (IxVM.V05.Ixon.getConstant_reads constant h).noTrailing suffix nonempty

/-! ## Legacy v0.5 structural resource bounds -/

open _root_.Ixon.Verify.ConstantBounds in
theorem getInductiveProj_bound : ReaderBound getInductiveProj (fun _ => 0) := by
  unfold getInductiveProj
  apply (getTagN_bound 0).skip
  intro _
  exact IxVM.V05.Ixon.address_bound.map _ _ (fun _ => Nat.zero_le _)

open _root_.Ixon.Verify.ConstantBounds in
theorem getRecursorProj_bound : ReaderBound getRecursorProj (fun _ => 0) := by
  unfold getRecursorProj
  apply (getTagN_bound 0).skip
  intro _
  exact IxVM.V05.Ixon.address_bound.map _ _ (fun _ => Nat.zero_le _)

open _root_.Ixon.Verify.ConstantBounds in
theorem getDefinitionProj_bound : ReaderBound getDefinitionProj (fun _ => 0) := by
  unfold getDefinitionProj
  apply (getTagN_bound 0).skip
  intro _
  exact IxVM.V05.Ixon.address_bound.map _ _ (fun _ => Nat.zero_le _)

open _root_.Ixon.Verify.ConstantBounds in
theorem getConstructorProj_bound : ReaderBound getConstructorProj (fun _ => 0) := by
  unfold getConstructorProj
  apply (getTagN_bound 0).skip
  intro _
  apply (getTagN_bound 0).skip
  intro _
  exact IxVM.V05.Ixon.address_bound.map _ _ (fun _ => Nat.zero_le _)

open _root_.Ixon.Verify.ConstantBounds in
theorem getConstantInfo_bound : ReaderBound getConstantInfo ConstantInfo.resourceSize := by
  rw [getConstantInfo_eq]
  apply (getTagN_bound 4).bind (rightUnits := fun _ value => value.resourceSize - 1)
    (fun tag => ?_) _ (fun _ value => by omega)
  unfold getInfoFromTag
  by_cases mutualTag : (tag.flag == Constant.FLAG_MUTS) = true
  · simp only [ite_eq_left mutualTag]
    simpa [getArray] using (getArray_bound _ _ getMutConst_bound tag.value.toNat).map
      ConstantInfo.muts (fun value => value.resourceSize - 1)
      (fun _ => by simp [ConstantInfo.resourceSize])
  · simp only [ite_eq_right mutualTag]
    by_cases singleTag : (tag.flag == Constant.FLAG) = true
    · simp only [ite_eq_left singleTag]
      split
      · exact getDefinition_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getRecursor_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getAxiom_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getQuotient_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getConstructorProj_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getRecursorProj_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getInductiveProj_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact getDefinitionProj_bound.map _ _ (fun _ => by simp [ConstantInfo.resourceSize])
      · exact throw_bound _ _
    · simp only [ite_eq_right singleTag]
      exact throw_bound _ _

open _root_.Ixon.Verify.ConstantBounds in
theorem getConstant_bound : ReaderBound getConstant Constant.resourceSize := by
  intro start finish value valid read
  unfold getConstant getConstantWithUnivs at read
  obtain ⟨info, infoState, infoRead, read⟩ := bind_ok.mp read
  have infoSpan := getConstantInfo_bound _ _ _ valid infoRead
  obtain ⟨sharingCount, sharingState, sharingCountRead, read⟩ := bind_ok.mp read
  have sharingCountSpan := (getTagN_bound 0) _ _ _ infoSpan.valid sharingCountRead
  obtain ⟨sharing, refsCountState, sharingRead, read⟩ := bind_ok.mp read
  have sharingBound := getExpr_bound.weaken Expr.resourceSize (fun _ => by omega)
  have sharingSpan := getArray_bound _ _ sharingBound _ _ _ _ sharingCountSpan.valid sharingRead
  obtain ⟨refsCount, refsState, refsCountRead, read⟩ := bind_ok.mp read
  have refsCountSpan := (getTagN_bound 0) _ _ _ sharingSpan.valid refsCountRead
  obtain ⟨refs, univsCountState, refsRead, read⟩ := bind_ok.mp read
  have refsBound := IxVM.V05.Ixon.address_bound.weaken (fun _ => 1) (fun _ => by decide)
  have refsSpan : Span refsState univsCountState refs.size := by
    simpa [sum_const] using getArray_bound _ _ refsBound _ _ _ _ refsCountSpan.valid refsRead
  obtain ⟨univsCount, univsState, univsCountRead, read⟩ := bind_ok.mp read
  have univsCountSpan := (getTagN_bound 0) _ _ _ refsSpan.valid univsCountRead
  obtain ⟨univs, bindersState, univsRead, read⟩ := bind_ok.mp read
  have univsBound := getUniv_progress.weaken (fun _ => 1) (fun _ => by decide)
  have univsSpan : Span univsState bindersState univs.size := by
    simpa [sum_const] using getArray_bound _ _ univsBound _ _ _ _ univsCountSpan.valid univsRead
  obtain ⟨binders, final, bindersRead, result⟩ := bind_ok.mp read
  have bindersSpan := getBinders_bound _ _ _ univsSpan.valid bindersRead
  change EStateM.Result.ok _ _ = .ok value finish at result
  cases result
  exact (((((((infoSpan.trans sharingCountSpan).trans sharingSpan).trans refsCountSpan).trans
    refsSpan).trans univsCountSpan).trans univsSpan).trans bindersSpan).weaken
      (by dsimp [Constant.resourceSize]; omega)

theorem deConstantExact_resource_bound (bytes : ByteArray) (value : Constant)
    (read : deConstantExact bytes = .ok value) : value.resourceSize ≤ 2 * bytes.size :=
  getConstant_bound.runGetExact bytes value read

/-! ## Legacy v0.5 bounded and canonical constant decoders -/

namespace Bounded

def getConstant (maxUnivNodes : Nat) : GetM Constant :=
  getConstantWithUnivs fun count => Prod.fst <$> _root_.Ixon.Bounded.getUnivArray count maxUnivNodes

def deConstant (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) : Except String Constant :=
  if bytes.size ≤ maxBytes then
    runGetExact (getConstant maxUnivNodes) bytes
  else
    .error "getConstantBounded: byte budget exhausted"

private def getPrefix : GetM (ConstantInfo × Array Expr × Array Address × Nat) := do
  let info ← getConstantInfo
  let sharingCount ← getTagN 0
  let sharing ← getArray getExpr sharingCount.value.toNat
  let refsCount ← getTagN 0
  let refs ← getArray getAddress refsCount.value.toNat
  let univsCount ← getTagN 0
  return (info, sharing, refs, univsCount.value.toNat)

private theorem getConstantWithUnivs_eq (readUnivs : Nat → GetM (Array Univ)) :
    getConstantWithUnivs readUnivs = do
      let (info, sharing, refs, count) ← getPrefix
      let univs ← readUnivs count
      let binders ← getBinders
      return ⟨info, sharing, refs, univs, binders⟩ := by
  unfold getConstantWithUnivs getPrefix
  simp

private theorem getConstantWithUnivs_ok_iff (readUnivs : Nat → GetM (Array Univ))
    (start finish : GetState) (constant : Constant) :
    getConstantWithUnivs readUnivs start = .ok constant finish ↔
      ∃ count middle after,
        getPrefix start = .ok (constant.info, constant.sharing, constant.refs, count) middle ∧
        readUnivs count middle = .ok constant.univs after ∧
        getBinders after = .ok constant.binders finish := by
  rw [getConstantWithUnivs_eq]
  constructor
  · intro h
    simp only [bind, EStateM.bind] at h
    cases prefixRead : getPrefix start with
    | error reason state => simp [prefixRead] at h
    | ok prefixValue middle =>
      obtain ⟨info, sharing, refs, count⟩ := prefixValue
      simp only [prefixRead] at h
      cases univsRead : readUnivs count middle with
      | error reason state => simp [univsRead] at h
      | ok univs after =>
        simp only [univsRead] at h
        cases bindersRead : getBinders after with
        | error reason state => simp [bindersRead] at h
        | ok binders state =>
          simp only [bindersRead, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨count, middle, after, rfl, univsRead, bindersRead⟩
  · rintro ⟨count, middle, after, prefixRead, univsRead, bindersRead⟩
    simp [bind, EStateM.bind, prefixRead, univsRead, bindersRead, pure, EStateM.pure]

theorem getConstant_spec (budget : Nat) (start finish : GetState) (constant : Constant)
    (h : getConstant budget start = .ok constant finish) :
    IxVM.V05.Ixon.getConstant start = .ok constant finish ∧
      _root_.Ixon.Bounded.univNodes constant.univs ≤ budget := by
  obtain ⟨count, middle, after, prefixRead, univsRead, bindersRead⟩ :=
    (getConstantWithUnivs_ok_iff _ start finish constant).mp h
  change (EStateM.map Prod.fst (_root_.Ixon.Bounded.getUnivArray count budget)) middle = _ at univsRead
  cases read : _root_.Ixon.Bounded.getUnivArray count budget middle with
  | error reason state => simp [EStateM.map, read] at univsRead
  | ok value state =>
    obtain ⟨univs, remaining⟩ := value
    simp only [EStateM.map, read, EStateM.Result.ok.injEq] at univsRead
    rcases univsRead with ⟨rfl, rfl⟩
    obtain ⟨same, spent⟩ :=
      _root_.Ixon.Verify.BoundedConstant.getUnivArray_spec count budget _ _ _ _ read
    refine ⟨?_, by omega⟩
    exact (getConstantWithUnivs_ok_iff _ start _ constant).mpr
      ⟨count, middle, _, prefixRead, same, bindersRead⟩

theorem getConstant_complete (budget : Nat) (start finish : GetState) (constant : Constant)
    (h : IxVM.V05.Ixon.getConstant start = .ok constant finish)
    (fits : _root_.Ixon.Bounded.univNodes constant.univs ≤ budget) :
    getConstant budget start = .ok constant finish := by
  obtain ⟨count, middle, after, prefixRead, univsRead, bindersRead⟩ :=
    (getConstantWithUnivs_ok_iff _ start finish constant).mp h
  have bounded :=
    _root_.Ixon.Verify.BoundedConstant.getUnivArray_complete count budget _ _ _ univsRead fits
  apply (getConstantWithUnivs_ok_iff _ start finish constant).mpr
  refine ⟨count, middle, after, prefixRead, ?_, bindersRead⟩
  change (EStateM.map Prod.fst (_root_.Ixon.Bounded.getUnivArray count budget)) middle = _
  simp [EStateM.map, bounded]

theorem deConstant_spec (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) (constant : Constant)
    (h : deConstant maxBytes maxUnivNodes bytes = .ok constant) :
    bytes.size ≤ maxBytes ∧ _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes ∧
      deConstantExact bytes = .ok constant := by
  unfold deConstant at h
  split at h
  next bytesFit =>
    obtain ⟨finish, read, consumed⟩ := _root_.Ixon.Verify.runGetExact_complete h
    obtain ⟨same, spent⟩ := getConstant_spec maxUnivNodes _ _ _ read
    refine ⟨bytesFit, spent, ?_⟩
    unfold deConstantExact runGetExact
    have hrun : IxVM.V05.Ixon.getConstant.run { bytes := bytes } = .ok constant finish := same
    rw [hrun]
    simp [consumed]
  next => cases h

theorem deConstant_complete (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) (constant : Constant)
    (h : deConstantExact bytes = .ok constant)
    (bytesFit : bytes.size ≤ maxBytes)
    (nodesFit : _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes) :
    deConstant maxBytes maxUnivNodes bytes = .ok constant := by
  obtain ⟨finish, read, consumed⟩ := _root_.Ixon.Verify.runGetExact_complete h
  have bounded := getConstant_complete maxUnivNodes _ _ _ read nodesFit
  unfold deConstant
  rw [ite_eq_left bytesFit]
  unfold runGetExact
  have hrun : (getConstant maxUnivNodes).run { bytes := bytes } = .ok constant finish := bounded
  rw [hrun]
  simp [consumed]

theorem deConstant_serConstant (constant : Constant) (wf : Constant.wireWF constant)
    (maxBytes maxUnivNodes : Nat)
    (bytesFit : (serConstant constant).size ≤ maxBytes)
    (nodesFit : _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes) :
    deConstant maxBytes maxUnivNodes (serConstant constant) = .ok constant :=
  deConstant_complete maxBytes maxUnivNodes (serConstant constant) constant
    (deConstantExact_serConstant constant wf) bytesFit nodesFit

end Bounded

namespace Canonical

def deConstant (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) : Except String Constant := do
  let constant ← Bounded.deConstant maxBytes maxUnivNodes bytes
  if validConstant constant then
    if serConstant constant = bytes then
      if constant.bindersCanonical then
        if constant.modesCanonical then
          return constant
        else
          throw "getConstantCanonical: a theorem with assertions"
      else
        throw "getConstantCanonical: level count or binder data not in canonical form"
    else
      throw "getConstantCanonical: noncanonical wire encoding"
  else
    throw "getConstantCanonical: value outside the wire domain"

theorem deConstant_spec (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) (constant : Constant)
    (h : deConstant maxBytes maxUnivNodes bytes = .ok constant) :
    Bounded.deConstant maxBytes maxUnivNodes bytes = .ok constant ∧
      Constant.wireWF constant ∧ serConstant constant = bytes := by
  unfold deConstant at h
  cases read : Bounded.deConstant maxBytes maxUnivNodes bytes with
  | error reason => simp [read, bind, Except.bind] at h
  | ok value =>
    simp only [read, bind, Except.bind] at h
    split at h
    next valid =>
      split at h
      next canonical =>
        split at h
        next =>
          split at h
          next =>
            cases h
            exact ⟨rfl, (validConstant_iff _).mp valid, canonical⟩
          next => cases h
        next => cases h
      next => cases h
    next => cases h

theorem deConstant_bindersCanonical (maxBytes maxUnivNodes : Nat) (bytes : ByteArray)
    (constant : Constant) (h : deConstant maxBytes maxUnivNodes bytes = .ok constant) :
    constant.bindersCanonical = true := by
  unfold deConstant at h
  cases read : Bounded.deConstant maxBytes maxUnivNodes bytes with
  | error reason => simp [read, bind, Except.bind] at h
  | ok value =>
    simp only [read, bind, Except.bind] at h
    split at h
    next =>
      split at h
      next =>
        split at h
        next binders =>
          split at h
          next => cases h; exact binders
          next => cases h
        next => cases h
      next => cases h
    next => cases h

theorem deConstant_modesCanonical (maxBytes maxUnivNodes : Nat) (bytes : ByteArray)
    (constant : Constant) (h : deConstant maxBytes maxUnivNodes bytes = .ok constant) :
    constant.modesCanonical = true := by
  unfold deConstant at h
  cases read : Bounded.deConstant maxBytes maxUnivNodes bytes with
  | error reason => simp [read, bind, Except.bind] at h
  | ok value =>
    simp only [read, bind, Except.bind] at h
    split at h
    next =>
      split at h
      next =>
        split at h
        next =>
          split at h
          next modes => cases h; exact modes
          next => cases h
        next => cases h
      next => cases h
    next => cases h

theorem deConstant_serConstant (constant : Constant) (wf : Constant.wireWF constant)
    (canonical : constant.bindersCanonical = true) (modes : constant.modesCanonical = true)
    (maxBytes maxUnivNodes : Nat) (bytesFit : (serConstant constant).size ≤ maxBytes)
    (nodesFit : _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes) :
    deConstant maxBytes maxUnivNodes (serConstant constant) = .ok constant := by
  have decoded := Bounded.deConstant_serConstant constant wf _ _ bytesFit nodesFit
  have valid := (validConstant_iff constant).mpr wf
  simp [deConstant, decoded, valid, canonical, modes, bind, Except.bind, pure, Except.pure]

theorem deConstant_ok_iff (maxBytes maxUnivNodes : Nat) (bytes : ByteArray) (constant : Constant) :
    deConstant maxBytes maxUnivNodes bytes = .ok constant ↔
      Constant.wireWF constant ∧ serConstant constant = bytes ∧ bytes.size ≤ maxBytes ∧
        _root_.Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes ∧
        constant.bindersCanonical = true ∧ constant.modesCanonical = true := by
  constructor
  · intro h
    obtain ⟨read, valid, canonical⟩ := deConstant_spec _ _ _ _ h
    obtain ⟨bytesFit, nodesFit, _⟩ := Bounded.deConstant_spec _ _ _ _ read
    exact ⟨valid, canonical, bytesFit, nodesFit, deConstant_bindersCanonical _ _ _ _ h,
      deConstant_modesCanonical _ _ _ _ h⟩
  · rintro ⟨valid, rfl, bytesFit, nodesFit, binders, modes⟩
    exact deConstant_serConstant constant valid binders modes _ _ bytesFit nodesFit

end Canonical

/-- Legacy v0.5 bounded slice decoder matching `Ixon.deConstantAt` for 32-byte addresses. -/
def deConstantAt (maxUnivNodes : Nat) (buf : ByteArray) (off len : Nat) : Except String Constant :=
  if off + len ≤ buf.size then
    let slice := if off == 0 && len == buf.size then buf else buf.extract off (off + len)
    match (Bounded.getConstant maxUnivNodes).run { bytes := slice, idx := 0 } with
    | .ok c s =>
      if s.idx == slice.size then .ok c else .error "deConstantAt: trailing bytes"
    | .error e _ => .error e
  else
    .error "deConstantAt: slice out of bounds"

end IxVM.V05.Ixon
