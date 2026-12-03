import IxCCAiur.IxVMCertChain
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxVM.ConsistencyCorollary

/-! # CD3 Translator Bridge to `IxVMCertChain.CD3RootAgreement`

Bridges the proof-producing translator (`IxCC/IxCCTranslate`) for `IxCCAiur.IxVM.verify`
directly into `IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement`:

1. **Canonical `IxCC.Src.Value` encoders (`PureVerifyCIds`, `encByteList`, `encDigestWords`,
   `encList`, `encProd`, `encVerifyParams`, `encVerifyArgs`)**:
   parameterized by the 7 constructor CIds of `IxCCAiur.IxVM.VerifyParams` (`ByteList.nil/cons`,
   `DigestWords.mk`, `List.nil/cons`, `Prod.mk`, `VerifyParams.mk`) from `IxccAll.cidTable`.
2. **Decidable front-half alignment checks (`ctorMatchesStructured`, `pureVerifyCtorsMatch`,
   `pureVerifyRootArityOk`, `pureVerifyFrontCtorsOk`, `pureVerifyFrontDescOk`,
   `pureVerifyFirToP4CtorsOk`):**
   computable checks verifying that every constructor keeps all fields, is never unboxed, and
   maps to the exact `Fir.CtorInfo` of `ParamsEntry.ctorInfoAt P4 idx`, and that root `idx` has
   declared arity `9`. Bridges the front-only check `pureVerifyFrontCtorsOk` (evaluated by
   `CheckAll.lean.in`) directly into `pureVerifyCtorsMatch` via `firChain_ctors_eq` (`C1-3` / `A1b-10`).
3. **Structured alignment & `CD3RootAgreement` theorems:**
   - `structuredVal_con_of_matches`: generic constructor alignment through `Lam.Erase`, `Anf`,
     and `Fir`;
   - `structuredArgs_encVerifyArgs`: aligns `encVerifyArgs cids (toPureVerifyParams p) d` with
     `ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d`;
   - `firChain_ctors_eq`, `pureVerifyCtorsMatch_of_frontCtorsOk`,
     `pureVerifyCtorsMatch_of_frontCtorsOk_firChain`: aligns `pureVerifyFrontCtorsOk` with
     `pureVerifyCtorsMatch` across `FirPassCompose.FirChain`;
   - `cd3RootAgreement_of_pureVerifyRun`, `cd3RootAgreement_of_frontCtorsOk`,
     `cd3RootAgreement_of_frontCtorsOk_firChain`: instantiates `IxVMCertChain.CD3RootAgreement`;
   - `verify_eq_one_of_pureVerifyRun`, `verify_eq_one_of_frontCtorsOk`,
     `verify_eq_one_of_frontCtorsOk_firChain`: end-to-end front-half soundness from CD3 translator
     totality + `Fir.run = .ok (.lit (.nat 1))` to `IxCCAiur.IxVM.verify = 1`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`.
Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Translate

/-! ## Section 1: Constructor CId Table & Canonical `IxCC.Src.Value` Encoders -/

/-- Source constructor CIds for the 7 data constructors forming `IxCCAiur.IxVM.VerifyParams`. -/
structure PureVerifyCIds where
  byteListNil  : IxCC.Src.CId
  byteListCons : IxCC.Src.CId
  digestMk     : IxCC.Src.CId
  listNil      : IxCC.Src.CId
  listCons     : IxCC.Src.CId
  prodMk       : IxCC.Src.CId
  paramsMk     : IxCC.Src.CId
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Look up the 7 `VerifyParams` constructor CIds in a translator `cidTable`. -/
def PureVerifyCIds.ofCidTable? (tbl : List (String × Nat)) : Option PureVerifyCIds := do
  let byteListNil  ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.ByteList.nil").map Prod.snd
  let byteListCons ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.ByteList.cons").map Prod.snd
  let digestMk     ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.Wire.DigestWords.mk").map Prod.snd
  let listNil      ← (tbl.find? fun p => p.1 == "List.nil").map Prod.snd
  let listCons     ← (tbl.find? fun p => p.1 == "List.cons").map Prod.snd
  let prodMk       ← (tbl.find? fun p => p.1 == "Prod.mk").map Prod.snd
  let paramsMk     ← (tbl.find? fun p => p.1 == "IxCCAiur.IxVM.VerifyParams.mk").map Prod.snd
  pure { byteListNil, byteListCons, digestMk, listNil, listCons, prodMk, paramsMk }

/-- Canonical erased slot for constructor type-parameter positions. -/
def encIrr : IxCC.Src.Slot := .val (.irr none [] [])

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.Wire.ByteList`. -/
def encByteList (cids : PureVerifyCIds) : IxCCAiur.IxVM.Wire.ByteList → IxCC.Src.Value
  | .nil => .con cids.byteListNil [] [] []
  | .cons b rest => .con cids.byteListCons [] [] [.lit b, encByteList cids rest]

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.Wire.DigestWords`. -/
def encDigestWords (cids : PureVerifyCIds) (d : IxCCAiur.IxVM.Wire.DigestWords) :
    IxCC.Src.Value :=
  .con cids.digestMk [] []
    [.lit d.w0, .lit d.w1, .lit d.w2, .lit d.w3, .lit d.w4, .lit d.w5, .lit d.w6, .lit d.w7]

/-- Canonical `IxCC.Src.Value` encoding of `List α`. -/
def encList (cids : PureVerifyCIds) {α : Type} (enc : α → IxCC.Src.Value) :
    List α → IxCC.Src.Value
  | [] => .con cids.listNil [] [encIrr] []
  | a :: l => .con cids.listCons [] [encIrr] [enc a, encList cids enc l]

/-- Canonical `IxCC.Src.Value` encoding of `α × β`. -/
def encProd (cids : PureVerifyCIds) {α β : Type}
    (ea : α → IxCC.Src.Value) (eb : β → IxCC.Src.Value) (p : α × β) : IxCC.Src.Value :=
  .con cids.prodMk [] [encIrr, encIrr] [ea p.1, eb p.2]

/-- Canonical `IxCC.Src.Value` encoding of `IxCCAiur.IxVM.VerifyParams`. -/
def encVerifyParams (cids : PureVerifyCIds) (p : IxCCAiur.IxVM.VerifyParams) : IxCC.Src.Value :=
  let encPairs := encList cids (encProd cids (encDigestWords cids) (encByteList cids))
  let encHints := encList cids (encProd cids (encDigestWords cids) IxCC.Src.Value.lit)
  .con cids.paramsMk [] []
    [encByteList cids p.claim,
     encPairs p.consts,
     encPairs p.blobs,
     encPairs p.roles,
     encPairs p.trees,
     encHints p.hints,
     encPairs p.advice]

/-- Canonical 9-argument `IxCC.Src.Value` list `(p, d0..d7)` for `IxCCAiur.IxVM.verify`. -/
def encVerifyArgs (cids : PureVerifyCIds) (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.DigestWords) : List IxCC.Src.Value :=
  [encVerifyParams cids p,
   .lit d.w0, .lit d.w1, .lit d.w2, .lit d.w3, .lit d.w4, .lit d.w5, .lit d.w6, .lit d.w7]

/-! ## Section 2: Decidable Front-Half & Layout Checks -/

/-- Check that fields `i, i + 1, ..., i + n - 1` of constructor `c` are all kept at profile `[]`. -/
def allKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => I.kept c [] i && allKeptFrom I c (i + 1) n

/-- Check that source constructor `c` has `nf` fields, is not unboxed at profile `[]`, keeps all
`nf` fields, and maps in `front.anf.ctors` to `ParamsEntry.ctorInfoAt P4 idx` of arity `nf`. -/
def ctorMatchesStructured (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx : Nat) (nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    allKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
    | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
    | none => false
  | _ => false

/-- Check all 10 `VerifyParams` constructor slots in `desc` against `(front, P4, cids)`. -/
def pureVerifyCtorsMatch (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 &&
  ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 &&
  ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 &&
  ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 &&
  ctorMatchesStructured front P4 cids.listNil desc.bytesList.idxNil 0 &&
  ctorMatchesStructured front P4 cids.listCons desc.bytesList.idxCons 2 &&
  ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 &&
  ctorMatchesStructured front P4 cids.listNil desc.tagsList.idxNil 0 &&
  ctorMatchesStructured front P4 cids.listCons desc.tagsList.idxCons 2 &&
  ctorMatchesStructured front P4 cids.paramsMk desc.params.idxMk 7

/-- Check that root `idx` in `src` is `srcRoot` and has declared parameter arity `9`. -/
def pureVerifyRootArityOk (src : IxCC.Src.Program) (idx : Nat) (srcRoot : IxCC.Src.CId) : Bool :=
  match src.roots[idx]? with
  | some (_, c) => decide (c = srcRoot ∧ IxCC.Recheck.declaredParams src srcRoot = some 9)
  | none => false

/-- Check a single constructor's front-half (`Src → Lam → Anf → Fir`) structured layout directly
on `front` without needing a lowered `ParamsDesc`. -/
def ctorFrontStructuredOk (front : IxCC.Recheck.FrontFir) (c : IxCC.Src.CId) (nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    allKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c),
          IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
    | some infoA, some infoF => decide (infoA = infoF ∧ infoA.arity = nf)
    | _, _ => false
  | _ => false

/-- Check all 7 `VerifyParams` source constructors directly on a `FrontFir` artifact. -/
def pureVerifyFrontCtorsOk (front : IxCC.Recheck.FrontFir) (cids : PureVerifyCIds) : Bool :=
  ctorFrontStructuredOk front cids.byteListNil 0 &&
  ctorFrontStructuredOk front cids.byteListCons 2 &&
  ctorFrontStructuredOk front cids.digestMk 8 &&
  ctorFrontStructuredOk front cids.listNil 0 &&
  ctorFrontStructuredOk front cids.listCons 2 &&
  ctorFrontStructuredOk front cids.prodMk 2 &&
  ctorFrontStructuredOk front cids.paramsMk 7

/-- Check that a single constructor's `front.fir.ctors` entry matches `ParamsEntry.ctorInfoAt P4 idx`. -/
def ctorFirToP4Ok (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
  | some infoF => decide (infoF = ParamsEntry.ctorInfoAt P4 idx)
  | none => false

/-- Check all 10 `ParamsDesc` constructor indices against `front.fir.ctors` and `P4`
(connecting `pureVerifyFrontCtorsOk` directly into `pureVerifyCtorsMatch`, `C1-3` / `A1b-10`). -/
def pureVerifyFirToP4CtorsOk (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  ctorFirToP4Ok front P4 cids.byteListNil desc.bytes.idxNil &&
  ctorFirToP4Ok front P4 cids.byteListCons desc.bytes.idxCons &&
  ctorFirToP4Ok front P4 cids.digestMk desc.digest.idxMk &&
  ctorFirToP4Ok front P4 cids.prodMk desc.bytesPair.idxMk &&
  ctorFirToP4Ok front P4 cids.listNil desc.bytesList.idxNil &&
  ctorFirToP4Ok front P4 cids.listCons desc.bytesList.idxCons &&
  ctorFirToP4Ok front P4 cids.prodMk desc.tagsPair.idxMk &&
  ctorFirToP4Ok front P4 cids.listNil desc.tagsList.idxNil &&
  ctorFirToP4Ok front P4 cids.listCons desc.tagsList.idxCons &&
  ctorFirToP4Ok front P4 cids.paramsMk desc.params.idxMk

/-- Check all 10 `ParamsDesc` constructor indices directly on `front.fir` (without requiring `P4`;
lifted to any `P4` produced by `FirPassCompose.FirChain` via `firChain_ctors_eq`, `C1-3` / `A1b-10`). -/
def pureVerifyFrontDescOk (front : IxCC.Recheck.FrontFir)
    (desc : ParamsEntry.ParamsDesc) (cids : PureVerifyCIds) : Bool :=
  pureVerifyFirToP4CtorsOk front front.fir desc cids

/-! ## Section 3: Structured Value Alignment & `CD3RootAgreement` Bridge -/

private theorem lamForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Lam.Erase.Proof.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem semForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Lift `Forall2 VR` into `KeptR` when `allKeptFrom` certifies every field is kept. -/
theorem keptR_of_allKeptFrom {I : IxCC.Lam.Erase.Input}
    {G : IxCC.Key.GKey → IxCC.Lam.GlobalId → Prop} {c : IxCC.Src.CId} :
    ∀ {i n : Nat} {svs : List IxCC.Src.Value} {lvs : List IxCC.Lam.Val},
      IxCC.Lam.Erase.Proof.Forall2 (IxCC.Lam.Erase.Proof.VR I G) svs lvs →
      allKeptFrom I c i n = true →
      svs.length = n →
      IxCC.Lam.Erase.Proof.KeptR I G c i svs lvs
  | _, _, _, _, .nil, _, _ => .nil
  | _, _ + 1, _, _, .cons hhd htl, h, hlen => by
    simp only [allKeptFrom, Bool.and_eq_true] at h
    exact .kept h.1 hhd (keptR_of_allKeptFrom htl h.2 (Nat.succ.inj hlen))
  | _, 0, _, _, .cons _ _, _, hlen => by cases hlen

/-- Generic constructor alignment through `Src → Lam → Anf → Fir` from `ctorMatchesStructured`. -/
theorem structuredVal_con_of_matches {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx nf : Nat}
    (hm : ctorMatchesStructured front P4 c idx nf = true)
    (ls : IxCC.Src.Levels) (ps : List IxCC.Src.Slot)
    {svs : List IxCC.Src.Value} {fvs : List IxCC.Fir.Val}
    (hargs : IxCC.Recheck.StructuredArgs front svs fvs)
    (hlen : svs.length = nf) :
    IxCC.Recheck.StructuredVal front (.con c ls ps svs)
      (.ctor (ParamsEntry.ctorInfoAt P4 idx) fvs) := by
  let I : IxCC.Lam.Erase.Input := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
      | none => false
    | _ => false) = true at hm
  cases hdecl : I.decl? c with
  | none => rw [hdecl] at hm; cases hm
  | some d =>
    rw [hdecl] at hm
    cases d with
    | ctor _ _ ind _ _ nf' _ =>
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨⟨hnf, hunbox⟩, hkept⟩, hofk⟩ := hm
      have hnfEq : nf' = nf := of_decide_eq_true hnf
      subst hnfEq
      have hunboxEq : I.unbox? ind [] = none := of_decide_eq_true hunbox
      cases hkey : IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | none => rw [hkey] at hofk; cases hofk
      | some info =>
        rw [hkey] at hofk
        obtain ⟨hInfoEq, hArity⟩ := of_decide_eq_true hofk
        subst hInfoEq
        obtain ⟨avs, hfoVs, hlamVs, hfirVs⟩ := hargs
        have hlen1 : svs.length = avs.length := by
          have hl := lamForall2_length (hlamVs (fun _ _ => False))
          rw [List.length_map] at hl
          exact hl
        have hlen2 : avs.length = fvs.length := semForall2_length hfirVs
        have hfvsLen : fvs.length = (ParamsEntry.ctorInfoAt P4 idx).arity :=
          hlen2.symm.trans (hlen1.symm.trans (hlen.trans hArity.symm))
        refine ⟨.con (I.ctorKey c) avs, ?_, ?_, ?_⟩
        · show IxCC.Anf.isFirstOrderVal (.con (.src (I.alias c)) avs) = true
          exact IxCC.Anf.isFirstOrderVal_con_src.2 hfoVs
        · intro G
          rw [IxCC.Anf.lamOfFO_con]
          exact IxCC.Lam.Erase.Proof.VR.con hdecl hlen hunboxEq
            (keptR_of_allKeptFrom (hlamVs G) hkept hlen)
        · exact IxCC.Fir.Proof.VR.con hkey hfirVs hfvsLen
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ => cases hm

/-- Soundness of `pureVerifyRootArityOk`: root `idx` has exact declared arity `9`. -/
theorem exactDeclaredFO_of_rootArityOk {src : IxCC.Src.Program} {idx : Nat}
    {srcRoot : IxCC.Src.CId} (h : pureVerifyRootArityOk src idx srcRoot = true) :
    IxCC.Recheck.ExactDeclaredFO src idx 9 := by
  unfold pureVerifyRootArityOk at h
  cases hr : src.roots[idx]? with
  | none => rw [hr] at h; cases h
  | some ac =>
    rw [hr] at h
    rcases ac with ⟨_, c0⟩
    obtain ⟨rfl, hdp⟩ := of_decide_eq_true h
    intro _ c' hr' n hdp'
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨_, rfl⟩ := hr'
    rw [hdp, Option.some.injEq] at hdp'
    exact hdp'

/-- Structured alignment for `ByteList` (`byteListOfUInt8List bs` ↔ `firEncBytes P4 desc bs`). -/
theorem structuredVal_byteList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true) :
    ∀ bs : List UInt8,
      IxCC.Recheck.StructuredVal front
        (encByteList cids (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs))
        (ParamsEntry.firEncBytes P4 desc bs)
  | [] =>
    structuredVal_con_of_matches hNil [] [] (.nil front) rfl
  | b :: bs =>
    structuredVal_con_of_matches hCons [] []
      (.cons_nat b.toNat (.cons (structuredVal_byteList hNil hCons bs) (.nil front))) rfl

/-- Structured alignment for `DigestWords` (`encDigestWords cids d` ↔ `firEncDigestVal`). -/
theorem structuredVal_digestWords {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hMk : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (d : IxCCAiur.IxVM.Wire.DigestWords) :
    IxCC.Recheck.StructuredVal front
      (encDigestWords cids d)
      (ParamsEntry.firEncDigestVal P4 desc d) :=
  structuredVal_con_of_matches hMk [] []
    (IxCC.Recheck.StructuredArgs.ofNats front (ParamsEntry.digestToNats d)) rfl

/-- Structured alignment for keyed byte-list pairs (`DigestWords × ByteList`). -/
theorem structuredVal_bytesPair {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hBNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hBCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true)
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 = true)
    (kb : IxCCAiur.IxVM.Wire.DigestWords × List UInt8) :
    IxCC.Recheck.StructuredVal front
      (encProd cids (encDigestWords cids) (encByteList cids)
        (kb.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kb.2))
      (ParamsEntry.firEncBytesPair P4 desc kb) :=
  structuredVal_con_of_matches hPair [] [encIrr, encIrr]
    (.cons (structuredVal_digestWords hDig kb.1)
      (.cons (structuredVal_byteList hBNil hBCons kb.2) (.nil front))) rfl

/-- Structured alignment for keyed byte-list association lists (`List (DigestWords × ByteList)`). -/
theorem structuredVal_bytesList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hBNil : ctorMatchesStructured front P4 cids.byteListNil desc.bytes.idxNil 0 = true)
    (hBCons : ctorMatchesStructured front P4 cids.byteListCons desc.bytes.idxCons 2 = true)
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.bytesPair.idxMk 2 = true)
    (hLNil : ctorMatchesStructured front P4 cids.listNil desc.bytesList.idxNil 0 = true)
    (hLCons : ctorMatchesStructured front P4 cids.listCons desc.bytesList.idxCons 2 = true) :
    ∀ l : List (IxCCAiur.IxVM.Wire.DigestWords × List UInt8),
      IxCC.Recheck.StructuredVal front
        (encList cids (encProd cids (encDigestWords cids) (encByteList cids))
          (l.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)))
        (ParamsEntry.firEncBytesList P4 desc l)
  | [] =>
    structuredVal_con_of_matches hLNil [] [encIrr] (.nil front) rfl
  | kb :: rest =>
    structuredVal_con_of_matches hLCons [] [encIrr]
      (.cons (structuredVal_bytesPair hBNil hBCons hDig hPair kb)
        (.cons (structuredVal_bytesList hBNil hBCons hDig hPair hLNil hLCons rest)
          (.nil front))) rfl

/-- Structured alignment for keyed hint-tag pairs (`DigestWords × Nat`). -/
theorem structuredVal_tagsPair {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 = true)
    (kt : IxCCAiur.IxVM.Wire.DigestWords × Nat) :
    IxCC.Recheck.StructuredVal front
      (encProd cids (encDigestWords cids) IxCC.Src.Value.lit kt)
      (ParamsEntry.firEncTagsPair P4 desc kt) :=
  structuredVal_con_of_matches hPair [] [encIrr, encIrr]
    (.cons (structuredVal_digestWords hDig kt.1)
      (.cons_nat kt.2 (.nil front))) rfl

/-- Structured alignment for keyed hint-tag association lists (`List (DigestWords × Nat)`). -/
theorem structuredVal_tagsList {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hDig : ctorMatchesStructured front P4 cids.digestMk desc.digest.idxMk 8 = true)
    (hPair : ctorMatchesStructured front P4 cids.prodMk desc.tagsPair.idxMk 2 = true)
    (hLNil : ctorMatchesStructured front P4 cids.listNil desc.tagsList.idxNil 0 = true)
    (hLCons : ctorMatchesStructured front P4 cids.listCons desc.tagsList.idxCons 2 = true) :
    ∀ l : List (IxCCAiur.IxVM.Wire.DigestWords × Nat),
      IxCC.Recheck.StructuredVal front
        (encList cids (encProd cids (encDigestWords cids) IxCC.Src.Value.lit) l)
        (ParamsEntry.firEncTagsList P4 desc l)
  | [] =>
    structuredVal_con_of_matches hLNil [] [encIrr] (.nil front) rfl
  | kt :: rest =>
    structuredVal_con_of_matches hLCons [] [encIrr]
      (.cons (structuredVal_tagsPair hDig hPair kt)
        (.cons (structuredVal_tagsList hDig hPair hLNil hLCons rest) (.nil front))) rfl

/-- Structured alignment for full `VerifyParams` records. -/
theorem structuredVal_verifyParams {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hm : pureVerifyCtorsMatch front P4 desc cids = true)
    (p : ParamsEntry.VerifyParams) :
    IxCC.Recheck.StructuredVal front
      (encVerifyParams cids (IxVMCertChain.toPureVerifyParams p))
      (ParamsEntry.firEncParams P4 desc p) := by
  simp only [pureVerifyCtorsMatch, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBNil, hBCons⟩, hDig⟩, hBPair⟩, hBLNil⟩, hBLCons⟩, hTPair⟩, hTLNil⟩, hTLCons⟩, hPar⟩ := hm
  exact structuredVal_con_of_matches hPar [] []
    (.cons (structuredVal_byteList hBNil hBCons p.claim)
      (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.consts)
        (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.blobs)
          (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.roles)
            (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.trees)
              (.cons (structuredVal_tagsList hDig hTPair hTLNil hTLCons p.hints)
                (.cons (structuredVal_bytesList hBNil hBCons hDig hBPair hBLNil hBLCons p.advice)
                  (.nil front)))))))) rfl

/-- Full 9-argument structured alignment for `IxCCAiur.IxVM.verify`:
`encVerifyArgs cids (toPureVerifyParams p) d` ↔ `firEncParams P4 desc p :: firEncDigestArgs d`. -/
theorem structuredArgs_encVerifyArgs {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hm : pureVerifyCtorsMatch front P4 desc cids = true)
    (p : ParamsEntry.VerifyParams) (d : IxCCAiur.IxVM.Wire.DigestWords) :
    IxCC.Recheck.StructuredArgs front
      (encVerifyArgs cids (IxVMCertChain.toPureVerifyParams p) d)
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) :=
  .cons (structuredVal_verifyParams hm p)
    (IxCC.Recheck.StructuredArgs.ofNats front (ParamsEntry.digestToNats d))

/-- **Headline CD3 Bridge (`cd3RootAgreement_of_pureVerifyRun`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from:
1. `pureVerifyRootArityOk front.src idx srcRoot = true` (root `idx` is `srcRoot` of arity 9),
2. `pureVerifyCtorsMatch front P4 desc cids = true` (the 7 `VerifyParams` constructors align), and
3. the CD3 translator totality theorem `hRun` for `IxCCAiur.IxVM.verify`. -/
theorem cd3RootAgreement_of_pureVerifyRun
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hCtors : pureVerifyCtorsMatch front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 where
  covered := Or.inl (exactDeclaredFO_of_rootArityOk hArity)
  agrees := fun p d _ _ _ => by
    obtain ⟨kSrc, hSrcRun⟩ := hRun (IxVMCertChain.toPureVerifyParams p)
      d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7
    exact ⟨encVerifyArgs cids (IxVMCertChain.toPureVerifyParams p) d, kSrc,
      .lit (IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
        d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7),
      structuredArgs_encVerifyArgs hCtors p d,
      hSrcRun,
      IxCC.Recheck.srcReadbackAll_eq_nat_iff.2 rfl⟩

/-- End-to-end front-half soundness from a CD3 translator totality theorem and a terminating
`Fir.run` returning `.lit (.nat 1)` to `IxCCAiur.IxVM.verify = 1`. -/
theorem verify_eq_one_of_pureVerifyRun
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hCtors : pureVerifyCtorsMatch front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_pureVerifyRun hArity hCtors hRun) hKeys hHints hdLt hrun

/-! ## Section 4: `pureVerifyFrontCtorsOk` → `pureVerifyCtorsMatch` Alignment (`H3` / `C1-3` / `A1b-10`) -/

/-- Every certified Fir-to-Fir pass in `FirPassCompose.FirChain` preserves `.ctors` verbatim. -/
theorem firChain_ctors_eq {P0 P1 P2 P3 P4 : IxCC.Fir.Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    (hc : FirPassCompose.FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.ctors = P0.ctors := by
  have h1 : P1.ctors = P0.ctors := by
    rcases hc.fuel with h | h
    · rw [h]
    · exact (FuelErase.eraseProgram?_spec h).2.1
  have h2 : P2.ctors = P1.ctors := by
    rcases hc.dead with h | h
    · rw [h]
    · exact (DeadFieldErase.eraseProgram?_spec h).2.1
  have h3 : P3.ctors = P2.ctors := by
    rcases hc.poly with h | h
    · rw [h]
    · exact (PolyFunSpecialize.checkCloneProgram_spec h).2.1
  have h4 : P4.ctors = P3.ctors := by
    rcases hc.split with h | h
    · rw [h]
    · exact (SplitFastpath.checkSplitProgram_spec h).2.1
  exact h4.trans (h3.trans (h2.trans h1))

/-- `ParamsEntry.ctorInfoAt` depends only on `P.ctors`. -/
theorem ctorInfoAt_eq_of_ctors_eq {P Q : IxCC.Fir.Program} (h : P.ctors = Q.ctors) (idx : Nat) :
    ParamsEntry.ctorInfoAt P idx = ParamsEntry.ctorInfoAt Q idx := by
  simp only [ParamsEntry.ctorInfoAt, h]

/-- Single-constructor bridge: `ctorFrontStructuredOk front c nf = true` together with
`ctorFirToP4Ok front P4 c idx = true` discharges `ctorMatchesStructured front P4 c idx nf = true`. -/
theorem ctorMatchesStructured_of_front {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx nf : Nat}
    (hFront : ctorFrontStructuredOk front c nf = true)
    (hP4 : ctorFirToP4Ok front P4 c idx = true) :
    ctorMatchesStructured front P4 c idx nf = true := by
  let I : IxCC.Lam.Erase.Input := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c),
            IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
      | some infoA, some infoF => decide (infoA = infoF ∧ infoA.arity = nf)
      | _, _ => false
    | _ => false) = true at hFront
  change (match IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
    | some infoF => decide (infoF = ParamsEntry.ctorInfoAt P4 idx)
    | none => false) = true at hP4
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ nf' _) =>
      decide (nf' = nf) &&
      decide (I.unbox? ind [] = none) &&
      allKeptFrom I c 0 nf &&
      match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
      | none => false
    | _ => false) = true
  cases hdecl : I.decl? c with
  | none => rw [hdecl] at hFront; cases hFront
  | some d =>
    rw [hdecl] at hFront
    cases d with
    | ctor _ _ ind _ _ nf' _ =>
      simp only [Bool.and_eq_true] at hFront ⊢
      obtain ⟨⟨⟨hnf, hunbox⟩, hkept⟩, hkeys⟩ := hFront
      refine ⟨⟨⟨hnf, hunbox⟩, hkept⟩, ?_⟩
      cases hA : IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
      | none => rw [hA] at hkeys; cases hkeys
      | some infoA =>
        cases hF : IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
        | none => rw [hA, hF] at hkeys; cases hkeys
        | some infoF =>
          rw [hA, hF] at hkeys
          rw [hF] at hP4
          obtain ⟨hAF, hAr⟩ := of_decide_eq_true hkeys
          have hFP4 : infoF = ParamsEntry.ctorInfoAt P4 idx := of_decide_eq_true hP4
          exact decide_eq_true ⟨hAF.trans hFP4, hAr⟩
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ => cases hFront

/-- Single-constructor bridge transferring `ctorFirToP4Ok` across `P4.ctors = front.fir.ctors`. -/
theorem ctorFirToP4Ok_of_ctors_eq {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {c : IxCC.Src.CId} {idx : Nat} (hctors : P4.ctors = front.fir.ctors)
    (h : ctorFirToP4Ok front front.fir c idx = true) :
    ctorFirToP4Ok front P4 c idx = true := by
  unfold ctorFirToP4Ok at h ⊢
  rw [ctorInfoAt_eq_of_ctors_eq hctors idx]
  exact h

/-- Whole-table bridge: `pureVerifyFrontCtorsOk front cids = true` (what `CheckAll.lean.in`
evaluates) together with `pureVerifyFirToP4CtorsOk front P4 desc cids = true` discharges
`pureVerifyCtorsMatch front P4 desc cids = true` (`C1-3` / `A1b-10`). -/
theorem pureVerifyCtorsMatch_of_frontCtorsOk {front : IxCC.Recheck.FrontFir} {P4 : IxCC.Fir.Program}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hFront : pureVerifyFrontCtorsOk front cids = true)
    (hP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true) :
    pureVerifyCtorsMatch front P4 desc cids = true := by
  simp only [pureVerifyFrontCtorsOk, Bool.and_eq_true] at hFront
  obtain ⟨⟨⟨⟨⟨⟨hBN, hBC⟩, hDig⟩, hLN⟩, hLC⟩, hPr⟩, hPar⟩ := hFront
  simp only [pureVerifyFirToP4CtorsOk, Bool.and_eq_true] at hP4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pBN, pBC⟩, pDig⟩, pBP⟩, pBLN⟩, pBLC⟩, pTP⟩, pTLN⟩, pTLC⟩, pPar⟩ := hP4
  simp only [pureVerifyCtorsMatch, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ctorMatchesStructured_of_front hBN pBN,
    ctorMatchesStructured_of_front hBC pBC⟩,
    ctorMatchesStructured_of_front hDig pDig⟩,
    ctorMatchesStructured_of_front hPr pBP⟩,
    ctorMatchesStructured_of_front hLN pBLN⟩,
    ctorMatchesStructured_of_front hLC pBLC⟩,
    ctorMatchesStructured_of_front hPr pTP⟩,
    ctorMatchesStructured_of_front hLN pTLN⟩,
    ctorMatchesStructured_of_front hLC pTLC⟩,
    ctorMatchesStructured_of_front hPar pPar⟩

/-- Whole-table `FirChain` bridge: `pureVerifyFrontCtorsOk front cids = true` +
`pureVerifyFrontDescOk front desc cids = true` + `FirChain front.fir P1 P2 P3 P4 ...`
discharges `pureVerifyCtorsMatch front P4 desc cids = true` without ever mentioning `front.anf`
in the backend (`C1-3` / `A1b-10`). -/
theorem pureVerifyCtorsMatch_of_frontCtorsOk_firChain
    {front : IxCC.Recheck.FrontFir} {P1 P2 P3 P4 : IxCC.Fir.Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hFront : pureVerifyFrontCtorsOk front cids = true)
    (hDesc : pureVerifyFrontDescOk front desc cids = true) :
    pureVerifyCtorsMatch front P4 desc cids = true := by
  have hctors := firChain_ctors_eq hc
  simp only [pureVerifyFrontDescOk, pureVerifyFirToP4CtorsOk, Bool.and_eq_true] at hDesc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨dBN, dBC⟩, dDig⟩, dBP⟩, dBLN⟩, dBLC⟩, dTP⟩, dTLN⟩, dTLC⟩, dPar⟩ := hDesc
  have hP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true := by
    simp only [pureVerifyFirToP4CtorsOk, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ctorFirToP4Ok_of_ctors_eq hctors dBN,
      ctorFirToP4Ok_of_ctors_eq hctors dBC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dDig⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBP⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBLN⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dBLC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTP⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTLN⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dTLC⟩,
      ctorFirToP4Ok_of_ctors_eq hctors dPar⟩
  exact pureVerifyCtorsMatch_of_frontCtorsOk hFront hP4

/-- **Aligned CD3 Bridge (`cd3RootAgreement_of_frontCtorsOk`, `H3` / `C1-3`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from `pureVerifyFrontCtorsOk` (the
front-half constructor predicate evaluated by `CheckAll.lean.in`) + `pureVerifyFirToP4CtorsOk`. -/
theorem cd3RootAgreement_of_frontCtorsOk
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFirToP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 :=
  cd3RootAgreement_of_pureVerifyRun hArity
    (pureVerifyCtorsMatch_of_frontCtorsOk hFrontCtors hFirToP4) hRun

/-- **Aligned `FirChain` CD3 Bridge (`cd3RootAgreement_of_frontCtorsOk_firChain`, `H3` / `C1-3`):**
Instantiates `IxVMCertChain.CD3RootAgreement` directly from `pureVerifyFrontCtorsOk` +
`pureVerifyFrontDescOk` + `FirPassCompose.FirChain front.fir P1 P2 P3 P4 ...`. -/
theorem cd3RootAgreement_of_frontCtorsOk_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {P1 P2 P3 P4 : IxCC.Fir.Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFrontDesc : pureVerifyFrontDescOk front desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))) :
    IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4 :=
  cd3RootAgreement_of_pureVerifyRun hArity
    (pureVerifyCtorsMatch_of_frontCtorsOk_firChain hc hFrontCtors hFrontDesc) hRun

/-- End-to-end front-half soundness from `pureVerifyFrontCtorsOk` + `pureVerifyFirToP4CtorsOk`. -/
theorem verify_eq_one_of_frontCtorsOk
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {P4 : IxCC.Fir.Program} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFirToP4 : pureVerifyFirToP4CtorsOk front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_frontCtorsOk hArity hFrontCtors hFirToP4 hRun) hKeys hHints hdLt hrun

/-- End-to-end front-half soundness from `pureVerifyFrontCtorsOk` + `pureVerifyFrontDescOk` +
`FirPassCompose.FirChain`. -/
theorem verify_eq_one_of_frontCtorsOk_firChain
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : IxCC.Fir.FunId}
    {P1 P2 P3 P4 : IxCC.Fir.Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array IxCC.Fir.FunId}
    {desc : ParamsEntry.ParamsDesc} {cids : PureVerifyCIds}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hc : FirPassCompose.FirChain front.fir P1 P2 P3 P4 plan minFuel isDead origOf)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hArity : pureVerifyRootArityOk front.src idx srcRoot = true)
    (hFrontCtors : pureVerifyFrontCtorsOk front cids = true)
    (hFrontDesc : pureVerifyFrontDescOk front desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : ParamsEntry.digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p :: ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (IxVMCertChain.toPureVerifyParams p)
      d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 :=
  IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexp
    (cd3RootAgreement_of_frontCtorsOk_firChain hc hArity hFrontCtors hFrontDesc hRun)
    hKeys hHints hdLt hrun

/-! ## Section 4: `H3` Exact Bridge from `CertifiedBuild` to `CD3RootAgreement` -/

section CertifiedBuildH3Bridge

/-- Convert `CertifiedBuild.FrontPureVerifyCIds` into `Translate.PureVerifyCIds`. -/
def toPureVerifyCIds (c : CertifiedBuild.FrontPureVerifyCIds) : PureVerifyCIds :=
  { byteListNil  := c.byteListNil
    byteListCons := c.byteListCons
    digestMk     := c.digestMk
    listNil      := c.listNil
    listCons     := c.listCons
    prodMk       := c.prodMk
    paramsMk     := c.paramsMk }

theorem frontAllKeptFrom_eq_allKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) :
    ∀ i n, CertifiedBuild.frontAllKeptFrom I c i n = allKeptFrom I c i n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [CertifiedBuild.frontAllKeptFrom, allKeptFrom,
      frontAllKeptFrom_eq_allKeptFrom I c (i + 1) n]

theorem checkFrontCtorOk_eq (front : IxCC.Recheck.FrontFir) (c : IxCC.Src.CId) (nf : Nat) :
    CertifiedBuild.checkFrontCtorOk front c nf = ctorFrontStructuredOk front c nf := by
  unfold CertifiedBuild.checkFrontCtorOk ctorFrontStructuredOk
  dsimp only
  cases IxCC.Lam.Erase.Input.decl? (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) c with
  | none => rfl
  | some d =>
    cases d with
    | ctor _ _ _ _ _ _ _ => rw [frontAllKeptFrom_eq_allKeptFrom]; rfl
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ => rfl

theorem checkFrontCtorMatchesP4_eq (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (c : IxCC.Src.CId) (idx nf : Nat) :
    CertifiedBuild.checkFrontCtorMatchesP4 front P4 c idx nf =
      ctorMatchesStructured front P4 c idx nf := by
  unfold CertifiedBuild.checkFrontCtorMatchesP4 ctorMatchesStructured
  dsimp only
  cases IxCC.Lam.Erase.Input.decl? (IxCC.Lam.Erase.Input.ofProgram front.src front.checked) c with
  | none => rfl
  | some d =>
    cases d with
    | ctor _ _ _ _ _ _ _ => rw [frontAllKeptFrom_eq_allKeptFrom]; rfl
    | defn _ _ _ _ _ | induct _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _
    | quot _ _ _ | axio _ _ _ => rfl

theorem checkFrontPureVerifyArity_eq (front : IxCC.Recheck.FrontFir)
    (rootIdx : Nat) (srcRoot : IxCC.Src.CId) :
    CertifiedBuild.checkFrontPureVerifyArity front rootIdx srcRoot =
      pureVerifyRootArityOk front.src rootIdx srcRoot := rfl

theorem checkFrontPureVerifyCtors_eq (front : IxCC.Recheck.FrontFir)
    (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyCtors front cids =
      pureVerifyFrontCtorsOk front (toPureVerifyCIds cids) := by
  simp only [CertifiedBuild.checkFrontPureVerifyCtors, pureVerifyFrontCtorsOk, toPureVerifyCIds,
    checkFrontCtorOk_eq]

theorem checkFrontPureVerifyDesc_eq (front : IxCC.Recheck.FrontFir)
    (desc : ParamsEntry.ParamsDesc) (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyDesc front desc cids =
      pureVerifyFrontDescOk front desc (toPureVerifyCIds cids) := rfl

theorem checkFrontPureVerifyP4_eq (front : IxCC.Recheck.FrontFir) (P4 : IxCC.Fir.Program)
    (desc : ParamsEntry.ParamsDesc) (cids : CertifiedBuild.FrontPureVerifyCIds) :
    CertifiedBuild.checkFrontPureVerifyP4 front P4 desc cids =
      pureVerifyCtorsMatch front P4 desc (toPureVerifyCIds cids) := by
  simp only [CertifiedBuild.checkFrontPureVerifyP4, pureVerifyCtorsMatch, toPureVerifyCIds,
    checkFrontCtorMatchesP4_eq]

/-- **In-band `H3` `CD3RootAgreement` Discharge from `CertifiedBuild.CertifiedCutoverHyps`:**
Discharges `IxVMCertChain.CD3RootAgreement` directly from the `--certified-build` boolean gate's
`CertifiedCutoverHyps` (`FirChain` + `rootArity9` + `frontCtorsOk` + `frontDescOk`) together with
the CD3 translator's `IxccAll.verify_run_of_agrees` theorem. -/
theorem cd3RootAgreement_of_certifiedCutoverHyps
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {desc : ParamsEntry.ParamsDesc} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr))
    (hDesc : l.paramsDesc? = some desc)
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7))) :
    IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels rootIdx srcRoot desc
      l.firWork := by
  obtain ⟨hFirEq, rA, sR, c0, hRoot', hCIds', hArity, hCtors, hDescOk, _⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  have hc : FirPassCompose.FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hFirEq, hCut.constFoldEq]
    exact hCut.firChain
  rw [checkFrontPureVerifyArity_eq] at hArity
  rw [checkFrontPureVerifyCtors_eq] at hCtors
  rw [checkFrontPureVerifyDesc_eq] at hDescOk
  exact cd3RootAgreement_of_frontCtorsOk_firChain hc hArity hCtors hDescOk hRun

end CertifiedBuildH3Bridge

/-! ## Section 5: `H10` Concrete Artifact Instantiation Template -/

section H10InstantiationTemplate

universe w u

/-- Concrete artifact-pin metadata record matching `<artifact>.ixa.pin.json` emitted by
`ixcc-aiur --preset ixvm --params-entry --certified-build` (ready to stamp with the live
compiled artifact's BLAKE3 digests and circuit parameters). -/
structure PinnedArtifactManifest where
  entry : String
  closureDigestHex : String
  equationsDigestHex : Option String
  programDigestHex : String
  packageDigestHex : String
  chosenMaxDegree : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  fuelEraseMin : Nat
  certifiedBuild : Bool
  certifiedArtifact : Bool
  constFold : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- **Unfused Alias-Wrapper Soundness (`ixvmC_sound_alias`):**
Unfused counterpart of `IxVMCertChain.ixvmC_sound_inlineFuse_except_alias` supporting a
passthrough alias entrypoint `entry.resolved.name` (such as `"IxVM::verify_claim"`) forwarding
`paramsEntryParamNames` directly to `Prog::<entryName>` (`"Prog::params_main0"`). Peels the
single alias step via `IxVMCertChain.evalFnN_alias_step` with zero clock-bound overhead. -/
theorem ixvmC_sound_alias (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : IxCC.Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : IxCC.Key.CtorKey → Nat → Bool}
    {origOf : Array IxCC.Fir.FunId}
    (hc : FirPassCompose.FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {bigPlan : BigNatLower.BigNatPlan}
    {bindings : List (IxCC.Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program IxVMCertChain.G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigNatWholeProof.BigLoweredWorld P4 cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : BigNatWholeProof.bigCoreProgram P4 cert bigPlan = true)
    (hix : WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : Gadgets.WorldHasFn prepared.environment.source.world entry.resolved.name
      ParamsEntry.paramsEntryParamNames
      (.call (Lower.qualified entryName) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := IxVMCertChain.G)))))
    {root : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsEntry.ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : IxVMCertChain.paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified entryName)
      ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF IxVMCertChain.G (ParamsEntry.paramsEntryBody desc (Lower.funName root))))
    (hreaders : ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : IxVMCertChain.CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : IxVMCertChain.ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMCertChain.IxVMKernelConclusion V p
        (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    BigNatChainBridge.prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := IxVMCertChain.represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    IxVMCertChain.evalFnN_alias_step (by decide : ParamsEntry.paramsEntryParamNames.Nodup) hAlias
      (Backward.EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : Aiur.SourceValue IxVMCertChain.G),
      (BigNatWholeProof.bigFast P4 cert).isPtrData dId = true →
      BigNatWholeProof.BTVR P4 cert bigPlan (BigNatWholeProof.bigFast P4 cert) heap (.base (.data dId)) v w →
      BigNatWholeProof.firValCtorDepth v ≤
        BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr =>
      BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    IxVMCertChain.paramsEntry_backward_big_bound_firChain_bounded hc
      TypedGadgets.fieldCompatible64_goldilocks
      lw hbc hix hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hbud hBound hEmpty
      hcap (Backward.EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry) hfuel
  obtain ⟨hdEq, hdLt'⟩ := IxVMCertChain.digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (ParamsEntry.firEncParams P4 desc p ::
        ParamsEntry.firEncDigestArgs (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := IxVMCertChain.verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, IxVMCertChain.ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

private theorem certifiedBuild_paramsBigRepClean_eq (P : IxCC.Fir.Program)
    (cert : IxCC.Fir.Shape.ShapeCert) (plan : BigNatLower.BigNatPlan)
    (desc : ParamsEntry.ParamsDesc) (root : IxCC.Fir.FunId) :
    CertifiedBuild.paramsBigRepClean P cert plan desc root =
      IxVMCertChain.paramsBigRepClean P cert plan desc root := rfl

/-- **Concrete `H10` End-to-End Instantiation Template (`h10_ixvmC_sound_of_certifiedCutover`):**
Composes:
1. `CertifiedBuild.CertifiedCutoverHyps` (discharged in one step by
   `CertifiedBuild.certifiedCutoverChecks_implies_hyps` on the live `--certified-build` artifact),
2. `cd3RootAgreement_of_certifiedCutoverHyps` (`H3`, from `IxccAll.verify_run_of_agrees`),
3. `Aiur.Trace.compileAndReplayParCertified` (`ArtifactValid` via `IxVMCertChain.compiledOfCertified`),
4. `ixvmC_sound_alias` (`IxVM::verify_claim` → `Prog::params_main0`),
yielding `ArtifactValid` AND `IxVMKernelConclusion V p (goldilocksDigestWords d0..d7)`. -/
theorem h10_ixvmC_sound_of_certifiedCutover (V : Type w) [Ix.Kernel.SetTheory V]
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {desc : ParamsEntry.ParamsDesc} (hDesc : l.paramsDesc? = some desc)
    {spec : CompressionIntrinsics.AliasSpec} (hAliasSpec : l.aliasSpec? = some spec)
    {lpOrig : TypedLower.LoweredProgram} (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
      .ok (lpOrig, l.bigNatPlan))
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hix : WitnessIO.IxVMIOWorld l.prepared.environment.source.world)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hEntryEq : entry.resolved.name = spec.entry)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel : IxVMCertChain.ixvmGroupedClockBound
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.IxVMKernelConclusion V p
          (IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨hValid, hEqOk⟩ := IxVMCertChain.compiledOfCertified_spec l.prepared compCfg
    perChipDegreeBudget logBlowup extDegree isZk hcomp
  obtain ⟨hFirEq, _⟩ := hCut.frontHyps fr rfl desc hDesc
  obtain ⟨root, fd, hexp0Get, hexp0Mem, hfun, hsz, hplan⟩ := hCut.rootInfo
  obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps rfl
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  have lw : BigNatWholeProof.BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpOrig
      l.bigNatPlan l.prepared.environment.source.world (bindings.map Prod.fst) := by
    rw [hBindFids]
    exact CertifiedBuild.bigLoweredWorld_of_checkUnfused TypedGadgets.fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  have hc : FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hCut.constFoldEq]
    exact hCut.firChain
  obtain ⟨hdescM, hcleanB, _, hUnfParams⟩ := hCut.paramsHyps desc hDesc root hexp0Get
  rw [certifiedBuild_paramsBigRepClean_eq] at hcleanB
  obtain ⟨hreaders, hentry, hAliasAll⟩ := hUnfParams rfl
  have hAlias : Gadgets.WorldHasFn l.prepared.environment.source.world entry.resolved.name
      ParamsEntry.paramsEntryParamNames
      (.call (Lower.qualified (l.paramsEntryName?.getD (Lower.entryName 0))) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := IxVMCertChain.G)))) := by
    rw [hEntryEq]
    exact hAliasAll spec hAliasSpec
  have hCD3 := cd3RootAgreement_of_certifiedCutoverHyps hCut hDesc hRoot hCIds hRun
  have hexpFront : fr.levels.fir.exports[rootIdx]? = some root := by
    rw [hFirEq]
    exact hexp0Get
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun he => by
    have hNil := hCut.emptyBindings he
    rw [← hBindFids] at hNil
    cases bindings with
    | nil => rfl
    | cons _ _ => cases hNil
  exact ⟨hValid, hEqOk,
    ixvmC_sound_alias V hc l.prepared lw hCut.bigCore hix
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      physical certified bits groupPlan activated selected hAlias hfun hsz hplan hexp0Mem
      desc hdescM hcleanB hentry hreaders hFront hFirEq hRoot hexpFront hCD3 valid signed rooted
      outside hrows checked arguments decoded hbud hBound hEmpty hfuel⟩

/-- **Concrete `VSet.{u}` `H10` `no-False` Corollary (`h10_ixvmC_check_no_False_VSet_of_certifiedCutover`):**
Eliminates the abstract `SetTheory V` typeclass via `Ix.Kernel.VSet.OmegaUniverses.{u}` and
yields the byte-tied `Check` `no-False` refutation (either a BLAKE3 collision against `refClaim`
or a BLAKE3 collision at `raw`) directly from `CertifiedBuild.CertifiedCutoverHyps`. -/
theorem h10_ixvmC_check_no_False_VSet_of_certifiedCutover
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {desc : ParamsEntry.ParamsDesc} (hDesc : l.paramsDesc? = some desc)
    {spec : CompressionIntrinsics.AliasSpec} (hAliasSpec : l.aliasSpec? = some spec)
    {lpOrig : TypedLower.LoweredProgram} (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
      .ok (lpOrig, l.bigNatPlan))
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    {cids : CertifiedBuild.FrontPureVerifyCIds}
    (hRoot : fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hCIds : CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids)
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k srcRoot
        [encVerifyParams (toPureVerifyCIds cids) p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (hix : WitnessIO.IxVMIOWorld l.prepared.environment.source.world)
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hEntryEq : entry.resolved.name = spec.entry)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {rom : Aiur.WidthROM IxVMCertChain.G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 : IxVMCertChain.G}
    {wires : List (Aiur.WireValue IxVMCertChain.G)} {output : Aiur.WireValue IxVMCertChain.G}
    (signed : Aiur.Circuit.Erasure.Signed
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message IxVMCertChain.G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow IxVMCertChain.G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched
      l.bigNatPlan ptrSlope ptrSlack)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel : IxVMCertChain.ixvmGroupedClockBound
      (IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin)
    {refClaim : ByteArray} {raw : IxCCAiur.IxVM.Wire.ByteList}
    {pc : IxCCAiur.IxVM.IxonWire.ParsedWConst}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      IxVMCertChain.goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRawHash : IxCCAiur.IxVM.blake3PureWords raw =
      (IxCCAiur.IxVM.Wire.parseAddrWords
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hParse : IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, Ix.Kernel.reservedBasisNames.contains
      (IxCCAiur.IxVM.IxonWire.keyOfAddr rt (IxCCAiur.IxVM.blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      IxCCAiur.IxVM.VerifySemantics.ModelKeysOnlyAux mk →
      IxCCAiur.IxVM.IxonWire.wSingletonToDeclPreWith rt mk
        (IxCCAiur.IxVM.blake3PureWords raw) pc.c (IxCCAiur.IxVM.ClaimVerify.hintOfTag hintTag)
        blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const Ix.Kernel.falseName []
      | _ => False) :
    let compiled := IxVMCertChain.compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMCertChain.CollidesWith (IxVMCertChain.toPureVerifyParams p) refClaim ∨
          IxCCAiur.IxVM.VerifySemantics.Blake3CollisionAt raw := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_certifiedCutover.{u + 1} Ix.Kernel.VSet.{u} l fr fuelEraseMin rootIdx
      hCut hDesc hAliasSpec hRaw hlow hRoot hCIds hFront hRun hcomp hix physical certified bits
      groupPlan activated selected hEntryEq hBindFids valid signed rooted outside hrows checked
      arguments decoded hbud hBound hfuel
  exact ⟨hValid, p,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet hΩ hRef hConc
      hKind hSC hRawHash hParse hSing
      (fun rt _ => hNotRes rt)
      (fun rt mk blobs ht d₀ pre1 _ hmk _ hsing => hTypeFalse rt mk blobs ht d₀ pre1 hmk hsing)⟩

end H10InstantiationTemplate

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.Translate.verify_eq_one_of_pureVerifyRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_pureVerifyRun

/--
info: 'IxCC.AiurBackend.Translate.firChain_ctors_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms firChain_ctors_eq

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_frontCtorsOk_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_frontCtorsOk_firChain

/--
info: 'IxCC.AiurBackend.Translate.verify_eq_one_of_frontCtorsOk_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_frontCtorsOk_firChain

/--
info: 'IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverHyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cd3RootAgreement_of_certifiedCutoverHyps

/--
info: 'IxCC.AiurBackend.Translate.ixvmC_sound_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_alias

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_certifiedCutover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_certifiedCutover

/--
info: 'IxCC.AiurBackend.Translate.h10_ixvmC_check_no_False_VSet_of_certifiedCutover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_VSet_of_certifiedCutover

end IxCC.AiurBackend.Translate
