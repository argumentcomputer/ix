import IxCCAiur.Frontend.Entry
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.PartitionGlue

/-! # Pure Semantic Soundness & Compositional Gluing for `IxCCAiur.Frontend`

Proves pure-Lean semantic soundness for all four `VerifyParams`-based certified frontend
entrypoints (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, and
`verifyElabIxonLitePure`), composes them with
the wire-codec injectivity theorems from `Ix.Frontend.Circuit.Wire` (`encodeSyntaxAcc_injective`,
`encodeAlphaEnv?_injective`), and proves compositional parse-then-elaborate gluing modulo
BLAKE3 collision.

Zero `sorry`, zero extra axioms (`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false

namespace IxCCAiur.Frontend.Semantics

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire
open IxCCAiur.IxVM
open IxCCAiur.Frontend

/-! ## Section 1: Conversion Injectivity Helpers -/

theorem toIxvmByteList_ofIxvmByteList :
    ∀ bs : IxCCAiur.IxVM.Wire.ByteList, toIxvmByteList (ofIxvmByteList bs) = bs
  | .nil => rfl
  | .cons b rest => by
    simp [toIxvmByteList, ofIxvmByteList, toIxvmByteList_ofIxvmByteList rest]

theorem ofIxvmByteList_toIxvmByteList :
    ∀ bs : Ix.Frontend.Circuit.Wire.ByteList, ofIxvmByteList (toIxvmByteList bs) = bs
  | .nil => rfl
  | .cons b rest => by
    simp [toIxvmByteList, ofIxvmByteList, ofIxvmByteList_toIxvmByteList rest]

theorem toIxvmByteList_inj {a b : Ix.Frontend.Circuit.Wire.ByteList}
    (h : toIxvmByteList a = toIxvmByteList b) : a = b := by
  have h' := congrArg ofIxvmByteList h
  rwa [ofIxvmByteList_toIxvmByteList, ofIxvmByteList_toIxvmByteList] at h'

theorem ofIxvmByteList_inj {a b : IxCCAiur.IxVM.Wire.ByteList}
    (h : ofIxvmByteList a = ofIxvmByteList b) : a = b := by
  have h' := congrArg toIxvmByteList h
  rwa [toIxvmByteList_ofIxvmByteList, toIxvmByteList_ofIxvmByteList] at h'

theorem ofFeDigest_inj {a b : Ix.Frontend.Circuit.Wire.DigestWords}
    (h : ofFeDigest a = ofFeDigest b) : a = b := by
  cases a; cases b
  simp only [ofFeDigest, IxCCAiur.IxVM.Wire.Addr64.mk.injEq,
    IxCCAiur.IxVM.Wire.DigestWords.mk.injEq, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel] at h
  rcases h with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rfl

private theorem feDigestWordsEq_eq_true {a b : Ix.Frontend.Circuit.Wire.DigestWords}
    (h : Ix.Frontend.Circuit.Wire.digestWordsEq a b = true) : a = b := by
  cases a; cases b
  unfold Ix.Frontend.Circuit.Wire.digestWordsEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h15, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩, h9⟩, h8⟩, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩, h0⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15
  rfl

private theorem ite_nat_eq_one_elim {c : Bool} {t e : Nat}
    (h : (if c = true then t else e) = 1) :
    (c = true ∧ t = 1) ∨ (c = false ∧ e = 1) := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

/-! ## Section 2: Semantic Conclusions for Parse, Elab, and Compositional ElabStx -/

/-- Pure semantic conclusion of an accepted `verifyParsePure` run at public claim digest `d`. -/
def ParseClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.kind = 0 ∧
  claim.seedPrelude = false ∧
  claim.hasImports = false ∧
  claim.hasSyntax = false ∧
  claim.hasExports = false ∧
  ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (pEnv' : IxParserEnv),
    ((ofFeDigest claim.sourceAddr).lo, srcIxvm) ∈ p.blobs ∧
    b2m16PureAddr64 srcIxvm = ofFeDigest claim.sourceAddr ∧
    Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
    parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stx, pEnv') ∧
    blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.outputAddr

/-- Pure semantic conclusion of an accepted `verifyElabPure` run at public claim digest `d`. -/
def ElabClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.hasImports = false ∧
  ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (pEnv' : IxParserEnv),
    ((ofFeDigest claim.sourceAddr).lo, srcIxvm) ∈ p.blobs ∧
    b2m16PureAddr64 srcIxvm = ofFeDigest claim.sourceAddr ∧
    Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
    parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stx, pEnv') ∧
    ((claim.kind = 0 ∧
      claim.seedPrelude = false ∧
      claim.hasSyntax = false ∧
      claim.hasExports = false ∧
      blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.outputAddr) ∨
     (claim.kind = 1 ∧
      (claim.hasSyntax = true →
        blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.syntaxAddr) ∧
      ∃ (elabEnv : IxElabEnv) (alphaBytes : Ix.Frontend.Circuit.Wire.ByteList),
        elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude = .ok elabEnv ∧
        encodeAlphaEnv? elabEnv = some alphaBytes ∧
        blake3FeWords alphaBytes = ofFeDigest claim.outputAddr ∧
        (claim.hasExports = true →
          ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
            blake3FeWords expBytes = ofFeDigest claim.exportsAddr)))

/-- Pure semantic conclusion of an accepted `verifyElabStxPure` run at public claim digest `d`. -/
def ElabStxClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.kind = 1 ∧
  claim.hasSyntax = true ∧
  claim.hasImports = false ∧
  claim.sourceAddr = zeroDigestWords ∧
  ∃ (stxIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (elabEnv : IxElabEnv)
    (alphaBytes : Ix.Frontend.Circuit.Wire.ByteList),
    ((ofFeDigest claim.syntaxAddr).lo, stxIxvm) ∈ p.blobs ∧
    b2m16PureAddr64 stxIxvm = ofFeDigest claim.syntaxAddr ∧
    decodeSyntax (ofIxvmByteList stxIxvm) = some stx ∧
    elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude = .ok elabEnv ∧
    encodeAlphaEnv? elabEnv = some alphaBytes ∧
    blake3FeWords alphaBytes = ofFeDigest claim.outputAddr ∧
    (claim.hasExports = true →
      ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
        blake3FeWords expBytes = ofFeDigest claim.exportsAddr)

/-- Pure semantic conclusion of an accepted `verifyElabIxonLitePure` run at public claim digest `d`.
    Binds authenticated UTF-8 Lean surface source all the way to canonical `Ixon` v5 content
    addresses composable with `IxVM` `CheckEnv` (`kind = 2`, canonical `AssumptionTree` Merkle
    root) and `Check` (`kind = 3`, final named declaration's `Ixon.Constant` content address). -/
def ElabIxonLiteClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.hasImports = false ∧
  ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (pEnv' : IxParserEnv)
    (elabEnv : IxElabEnv) (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv),
    ((ofFeDigest claim.sourceAddr).lo, srcIxvm) ∈ p.blobs ∧
    b2m16PureAddr64 srcIxvm = ofFeDigest claim.sourceAddr ∧
    Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
    parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stx, pEnv') ∧
    (claim.hasSyntax = true →
      blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.syntaxAddr) ∧
    elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude = .ok elabEnv ∧
    Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv ∧
    ((claim.kind = 2 ∧
      ∃ rootDig,
        Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest liteEnv.claimable = some rootDig ∧
        ofFeDigest rootDig = ofFeDigest claim.outputAddr ∧
        (claim.hasExports = true →
          ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
            blake3FeWords expBytes = ofFeDigest claim.exportsAddr)) ∨
     (claim.kind = 3 ∧
      claim.hasExports = false ∧
      ∃ (targetName : Ix.Name) (targetAddr : Ix.Frontend.Circuit.Wire.DigestWords),
        Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv = some (targetName, targetAddr) ∧
        ofFeDigest targetAddr = ofFeDigest claim.outputAddr))

/-! ## Section 3: Pure Soundness Theorems (`verify*Pure = 1 → *Semantic`) -/

theorem verifyParsePure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.Addr64}
    (h : verifyParsePure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    ParseClaimSemantic p d := by
  unfold verifyParsePure at h
  dsimp only at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    rw [IxCCAiur.IxVM.Wire.addr64OfWords16_eta] at hClaimHash
    set claim := parseElabClaim (ofIxvmByteList p.claim)
    rcases ite_nat_eq_one_elim h with ⟨_, h0⟩ | ⟨hFlags, hBody⟩
    · cases h0
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hFlags
      obtain ⟨⟨⟨⟨⟨hOk, hKind⟩, hSeed⟩, hImp⟩, hStx⟩, hExp⟩ := hFlags
      have hKind0 : claim.kind = 0 := Nat.eq_of_beq_eq_true hKind
      cases hrb : p.index.readBlob (ofFeDigest claim.sourceAddr) with
      | none => rw [hrb] at hBody; cases hBody
      | some srcIxvm =>
        rw [hrb] at hBody
        dsimp only at hBody
        obtain ⟨hLookup, hSrcHash⟩ := readAuth_sound hrb
        have hBlobMem := index_blobs_mem hLookup
        rcases ite_nat_eq_one_elim hBody with ⟨_, h0⟩ | ⟨hUtf8, hParse⟩
        · cases h0
        · simp only [Bool.not_eq_false'] at hUtf8
          cases hp : parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv with
          | none => rw [hp] at hParse; cases hParse
          | some res =>
            rcases res with ⟨stx, pEnv'⟩
            rw [hp] at hParse
            dsimp only at hParse
            rcases ite_nat_eq_one_elim hParse with ⟨hOutEq, _⟩ | ⟨_, h0⟩
            · exact ⟨hClaimHash, hOk, hKind0, hSeed, hImp, hStx, hExp,
                srcIxvm, stx, pEnv', hBlobMem, hSrcHash, hUtf8, hp,
                addr64Eq_eq_true hOutEq⟩
            · cases h0

theorem verifyElabPure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.Addr64}
    (h : verifyElabPure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    ElabClaimSemantic p d := by
  unfold verifyElabPure at h
  dsimp only at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    rw [IxCCAiur.IxVM.Wire.addr64OfWords16_eta] at hClaimHash
    set claim := parseElabClaim (ofIxvmByteList p.claim)
    rcases ite_nat_eq_one_elim h with ⟨_, h0⟩ | ⟨hFlags, hBody⟩
    · cases h0
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hFlags
      obtain ⟨hOk, hImp⟩ := hFlags
      cases hrb : p.index.readBlob (ofFeDigest claim.sourceAddr) with
      | none => rw [hrb] at hBody; cases hBody
      | some srcIxvm =>
        rw [hrb] at hBody
        dsimp only at hBody
        obtain ⟨hLookup, hSrcHash⟩ := readAuth_sound hrb
        have hBlobMem := index_blobs_mem hLookup
        rcases ite_nat_eq_one_elim hBody with ⟨_, h0⟩ | ⟨hUtf8, hParse⟩
        · cases h0
        · simp only [Bool.not_eq_false'] at hUtf8
          cases hp : parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv with
          | none => rw [hp] at hParse; cases hParse
          | some res =>
            rcases res with ⟨stx, pEnv'⟩
            rw [hp] at hParse
            dsimp only at hParse
            rcases ite_nat_eq_one_elim hParse with ⟨hk0, hKind0Body⟩ | ⟨_, hRest1⟩
            · have hk0' : claim.kind = 0 := Nat.eq_of_beq_eq_true hk0
              rcases ite_nat_eq_one_elim hKind0Body with ⟨_, h0⟩ | ⟨hF0, hOut0⟩
              · cases h0
              · simp only [Bool.or_eq_false_iff] at hF0
                obtain ⟨⟨hSeed, hStx⟩, hExp⟩ := hF0
                rcases ite_nat_eq_one_elim hOut0 with ⟨hOutEq, _⟩ | ⟨_, h0⟩
                · exact ⟨hClaimHash, hOk, hImp, srcIxvm, stx, pEnv',
                    hBlobMem, hSrcHash, hUtf8, hp,
                    Or.inl ⟨hk0', hSeed, hStx, hExp, addr64Eq_eq_true hOutEq⟩⟩
                · cases h0
            · rcases ite_nat_eq_one_elim hRest1 with ⟨hk1, hKind1Body⟩ | ⟨_, h0⟩
              · have hk1' : claim.kind = 1 := Nat.eq_of_beq_eq_true hk1
                rcases ite_nat_eq_one_elim hKind1Body with ⟨_, h0⟩ | ⟨hStxOk, hElabBody⟩
                · cases h0
                · simp only [Bool.not_eq_false'] at hStxOk
                  have hStxSound : claim.hasSyntax = true →
                      blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.syntaxAddr := by
                    intro hs
                    rw [hs] at hStxOk
                    exact addr64Eq_eq_true hStxOk
                  cases he : elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
                  | error _ => rw [he] at hElabBody; cases hElabBody
                  | ok elabEnv =>
                    rw [he] at hElabBody
                    dsimp only at hElabBody
                    cases ha : encodeAlphaEnv? elabEnv with
                    | none => rw [ha] at hElabBody; cases hElabBody
                    | some alphaBytes =>
                      rw [ha] at hElabBody
                      dsimp only at hElabBody
                      rcases ite_nat_eq_one_elim hElabBody with ⟨_, h0⟩ | ⟨hOutOk, hExpBody⟩
                      · cases h0
                      · simp only [Bool.not_eq_false'] at hOutOk
                        have hOutEq := addr64Eq_eq_true hOutOk
                        have hExpSound : claim.hasExports = true →
                            ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
                              blake3FeWords expBytes = ofFeDigest claim.exportsAddr := by
                          intro hexp
                          rw [hexp] at hExpBody
                          simp only [↓reduceIte] at hExpBody
                          cases hex : encodeExportsPure? elabEnv with
                          | none => rw [hex] at hExpBody; cases hExpBody
                          | some expBytes =>
                            rw [hex] at hExpBody
                            dsimp only at hExpBody
                            rcases ite_nat_eq_one_elim hExpBody with ⟨hEq, _⟩ | ⟨_, h0⟩
                            · exact ⟨expBytes, rfl, addr64Eq_eq_true hEq⟩
                            · cases h0
                        exact ⟨hClaimHash, hOk, hImp, srcIxvm, stx, pEnv',
                          hBlobMem, hSrcHash, hUtf8, hp,
                          Or.inr ⟨hk1', hStxSound, elabEnv, alphaBytes, he, ha, hOutEq, hExpSound⟩⟩
              · cases h0

theorem verifyElabStxPure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.Addr64}
    (h : verifyElabStxPure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    ElabStxClaimSemantic p d := by
  unfold verifyElabStxPure at h
  dsimp only at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    rw [IxCCAiur.IxVM.Wire.addr64OfWords16_eta] at hClaimHash
    set claim := parseElabClaim (ofIxvmByteList p.claim)
    rcases ite_nat_eq_one_elim h with ⟨_, h0⟩ | ⟨hFlags, hBody⟩
    · cases h0
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hFlags
      obtain ⟨⟨⟨⟨hOk, hKind⟩, hHasStx⟩, hImp⟩, hZeroSrc⟩ := hFlags
      have hKind1 : claim.kind = 1 := Nat.eq_of_beq_eq_true hKind
      have hSrc0 : claim.sourceAddr = zeroDigestWords := feDigestWordsEq_eq_true hZeroSrc
      cases hrb : p.index.readBlob (ofFeDigest claim.syntaxAddr) with
      | none => rw [hrb] at hBody; cases hBody
      | some stxIxvm =>
        rw [hrb] at hBody
        dsimp only at hBody
        obtain ⟨hLookup, hStxHash⟩ := readAuth_sound hrb
        have hBlobMem := index_blobs_mem hLookup
        cases hdec : decodeSyntax (ofIxvmByteList stxIxvm) with
        | none => rw [hdec] at hBody; cases hBody
        | some stx =>
          rw [hdec] at hBody
          dsimp only at hBody
          cases he : elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | error _ => rw [he] at hBody; cases hBody
          | ok elabEnv =>
            rw [he] at hBody
            dsimp only at hBody
            cases ha : encodeAlphaEnv? elabEnv with
            | none => rw [ha] at hBody; cases hBody
            | some alphaBytes =>
              rw [ha] at hBody
              dsimp only at hBody
              rcases ite_nat_eq_one_elim hBody with ⟨_, h0⟩ | ⟨hOutOk, hExpBody⟩
              · cases h0
              · simp only [Bool.not_eq_false'] at hOutOk
                have hOutEq := addr64Eq_eq_true hOutOk
                have hExpSound : claim.hasExports = true →
                    ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
                      blake3FeWords expBytes = ofFeDigest claim.exportsAddr := by
                  intro hexp
                  rw [hexp] at hExpBody
                  simp only [↓reduceIte] at hExpBody
                  cases hex : encodeExportsPure? elabEnv with
                  | none => rw [hex] at hExpBody; cases hExpBody
                  | some expBytes =>
                    rw [hex] at hExpBody
                    dsimp only at hExpBody
                    rcases ite_nat_eq_one_elim hExpBody with ⟨hEq, _⟩ | ⟨_, h0⟩
                    · exact ⟨expBytes, rfl, addr64Eq_eq_true hEq⟩
                    · cases h0
                exact ⟨hClaimHash, hOk, hKind1, hHasStx, hImp, hSrc0,
                  stxIxvm, stx, elabEnv, alphaBytes, hBlobMem, hStxHash, hdec, he, ha, hOutEq, hExpSound⟩

theorem verifyElabIxonLitePure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.Addr64}
    (h : verifyElabIxonLitePure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    ElabIxonLiteClaimSemantic p d := by
  unfold verifyElabIxonLitePure at h
  dsimp only at h
  cases hrc : p.index.readClaim (IxCCAiur.IxVM.Wire.addr64OfWords16 d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7) with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    rw [IxCCAiur.IxVM.Wire.addr64OfWords16_eta] at hClaimHash
    set claim := parseElabClaim (ofIxvmByteList p.claim)
    rcases ite_nat_eq_one_elim h with ⟨_, h0⟩ | ⟨hFlags1, hRest1⟩
    · cases h0
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hFlags1
      obtain ⟨hOk, hImp⟩ := hFlags1
      rcases ite_nat_eq_one_elim hRest1 with ⟨_, h0⟩ | ⟨hKindOk, hRest2⟩
      · cases h0
      · rcases ite_nat_eq_one_elim hRest2 with ⟨_, h0⟩ | ⟨hKind3Exp, hBody⟩
        · cases h0
        · cases hrb : p.index.readBlob (ofFeDigest claim.sourceAddr) with
          | none => rw [hrb] at hBody; cases hBody
          | some srcIxvm =>
            rw [hrb] at hBody
            dsimp only at hBody
            obtain ⟨hLookup, hSrcHash⟩ := readAuth_sound hrb
            have hBlobMem := index_blobs_mem hLookup
            rcases ite_nat_eq_one_elim hBody with ⟨_, h0⟩ | ⟨hUtf8, hParse⟩
            · cases h0
            · simp only [Bool.not_eq_false'] at hUtf8
              cases hp : parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv with
              | none => rw [hp] at hParse; cases hParse
              | some res =>
                rcases res with ⟨stx, pEnv'⟩
                rw [hp] at hParse
                dsimp only at hParse
                rcases ite_nat_eq_one_elim hParse with ⟨_, h0⟩ | ⟨hStxOk, hElabBody⟩
                · cases h0
                · simp only [Bool.not_eq_false'] at hStxOk
                  have hStxSound : claim.hasSyntax = true →
                      blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.syntaxAddr := by
                    intro hs
                    rw [hs] at hStxOk
                    exact addr64Eq_eq_true hStxOk
                  cases he : elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
                  | error _ => rw [he] at hElabBody; cases hElabBody
                  | ok elabEnv =>
                    rw [he] at hElabBody
                    dsimp only at hElabBody
                    cases hl : Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv with
                    | error _ => rw [hl] at hElabBody; cases hElabBody
                    | ok liteEnv =>
                      rw [hl] at hElabBody
                      dsimp only at hElabBody
                      rcases ite_nat_eq_one_elim hElabBody with ⟨hk2, hK2Body⟩ | ⟨hk2False, hK3Body⟩
                      · have hk2' : claim.kind = 2 := Nat.eq_of_beq_eq_true hk2
                        cases hm : Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest liteEnv.claimable with
                        | none => rw [hm] at hK2Body; cases hK2Body
                        | some rootDig =>
                          rw [hm] at hK2Body
                          dsimp only at hK2Body
                          rcases ite_nat_eq_one_elim hK2Body with ⟨_, h0⟩ | ⟨hOutOk, hExpBody⟩
                          · cases h0
                          · simp only [Bool.not_eq_false'] at hOutOk
                            have hOutEq := addr64Eq_eq_true hOutOk
                            have hExpSound : claim.hasExports = true →
                                ∃ expBytes, encodeExportsPure? elabEnv = some expBytes ∧
                                  blake3FeWords expBytes = ofFeDigest claim.exportsAddr := by
                              intro hexp
                              rw [hexp] at hExpBody
                              simp only [↓reduceIte] at hExpBody
                              cases hex : encodeExportsPure? elabEnv with
                              | none => rw [hex] at hExpBody; cases hExpBody
                              | some expBytes =>
                                rw [hex] at hExpBody
                                dsimp only at hExpBody
                                rcases ite_nat_eq_one_elim hExpBody with ⟨hEq, _⟩ | ⟨_, h0⟩
                                · exact ⟨expBytes, rfl, addr64Eq_eq_true hEq⟩
                                · cases h0
                            exact ⟨hClaimHash, hOk, hImp, srcIxvm, stx, pEnv', elabEnv, liteEnv,
                              hBlobMem, hSrcHash, hUtf8, hp, hStxSound, he, hl,
                              Or.inl ⟨hk2', rootDig, hm, hOutEq, hExpSound⟩⟩
                      · have hk3B : Nat.beq claim.kind 3 = true := by
                          rw [hk2False] at hKindOk
                          simp only [Bool.not_false, Bool.true_and, Bool.not_eq_false'] at hKindOk
                          exact hKindOk
                        have hk3' : claim.kind = 3 := Nat.eq_of_beq_eq_true hk3B
                        have hNoExp : claim.hasExports = false := by
                          rw [hk3B] at hKind3Exp
                          simp only [Bool.true_and] at hKind3Exp
                          exact hKind3Exp
                        cases hlast : Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv with
                        | none => rw [hlast] at hK3Body; cases hK3Body
                        | some pair =>
                          rcases pair with ⟨targetName, targetAddr⟩
                          rw [hlast] at hK3Body
                          dsimp only at hK3Body
                          rcases ite_nat_eq_one_elim hK3Body with ⟨hOutOk, _⟩ | ⟨_, h0⟩
                          · exact ⟨hClaimHash, hOk, hImp, srcIxvm, stx, pEnv', elabEnv, liteEnv,
                              hBlobMem, hSrcHash, hUtf8, hp, hStxSound, he, hl,
                              Or.inr ⟨hk3', hNoExp, targetName, targetAddr, hlast,
                                addr64Eq_eq_true hOutOk⟩⟩
                          · cases h0

/-! ## Section 4: Wire-Injectivity Uniqueness & Compositional Parse+Elab Gluing -/

/-- A concrete 64-byte `B2M16` collision between two distinct `IxCCAiur.IxVM.Wire.ByteList` streams. -/
def Blake3Collision (a b : IxCCAiur.IxVM.Wire.ByteList) : Prop :=
  a ≠ b ∧ b2m16PureAddr64 a = b2m16PureAddr64 b

/-- Two well-formed `Stx` trees with identical `blake3FeWords (encodeSyntaxAcc · .nil)`
    either exhibit a concrete BLAKE3 collision or have identical position-stripped syntax trees. -/
theorem parse_output_unique_modulo_blake3 {s₁ s₂ : Stx}
    (hw₁ : Stx.WellFormed s₁) (hw₂ : Stx.WellFormed s₂)
    (hHash : blake3FeWords (encodeSyntaxAcc s₁ .nil) = blake3FeWords (encodeSyntaxAcc s₂ .nil)) :
    Blake3Collision (toIxvmByteList (encodeSyntaxAcc s₁ .nil))
                    (toIxvmByteList (encodeSyntaxAcc s₂ .nil)) ∨
    Stx.stripInfo s₁ = Stx.stripInfo s₂ := by
  by_cases hEq : toIxvmByteList (encodeSyntaxAcc s₁ .nil) = toIxvmByteList (encodeSyntaxAcc s₂ .nil)
  · exact Or.inr (encodeSyntaxAcc_injective hw₁ hw₂ (toIxvmByteList_inj hEq))
  · exact Or.inl ⟨hEq, hHash⟩

/-- Two `IxElabEnv`s whose fail-closed `encodeAlphaEnv?` streams produce identical BLAKE3 digests
    either exhibit a concrete BLAKE3 collision or have identical alpha-canonical sorted constant
    sequences. -/
theorem alphaEnv_output_unique_modulo_blake3 {e₁ e₂ : IxElabEnv}
    {b₁ b₂ : Ix.Frontend.Circuit.Wire.ByteList}
    (hEnc₁ : encodeAlphaEnv? e₁ = some b₁)
    (hEnc₂ : encodeAlphaEnv? e₂ = some b₂)
    (hHash : blake3FeWords b₁ = blake3FeWords b₂) :
    Blake3Collision (toIxvmByteList b₁) (toIxvmByteList b₂) ∨
    (envSortedConsts e₁).map constantInfoAlphaCanon =
      (envSortedConsts e₂).map constantInfoAlphaCanon := by
  by_cases hEq : toIxvmByteList b₁ = toIxvmByteList b₂
  · have hbEq := toIxvmByteList_inj hEq
    subst hbEq
    exact Or.inr (encodeAlphaEnv?_injective e₁ e₂ b₁ hEnc₁ hEnc₂)
  · exact Or.inl ⟨hEq, hHash⟩

/-- **Compositional Parse-then-Elab Gluing (`verifyParsePure` + `verifyElabStxPure`):**
    If `verifyParsePure` accepts `(pP, dP)` (binding authenticated source bytes to `outputAddr`)
    and `verifyElabStxPure` accepts `(pE, dE)` whose `syntaxAddr` equals `outputAddr`, then
    either the prover exhibited a concrete BLAKE3 collision on the syntax wire stream, OR the
    exact canonical `encodeSyntaxAcc stxP .nil` bytes parsed from `srcIxvm` in `pP.blobs` are
    the exact stream decoded by `decodeSyntax` and elaborated by `elabModuleSyntaxCorePure`
    into `elabEnv` matching `claimE.outputAddr`. -/
theorem compositional_parse_then_elab_sound
    {pP pE : IxCCAiur.IxVM.VerifyParams} {dP dE : IxCCAiur.IxVM.Wire.Addr64}
    (hP : ParseClaimSemantic pP dP)
    (hE : ElabStxClaimSemantic pE dE)
    (hLink : (parseElabClaim (ofIxvmByteList pP.claim)).outputAddr =
             (parseElabClaim (ofIxvmByteList pE.claim)).syntaxAddr) :
    ∃ (srcIxvm stxIxvm : IxCCAiur.IxVM.Wire.ByteList) (stxP stxE : Stx)
      (pEnv' : IxParserEnv) (elabEnv : IxElabEnv)
      (alphaBytes : Ix.Frontend.Circuit.Wire.ByteList),
      ((ofFeDigest (parseElabClaim (ofIxvmByteList pP.claim)).sourceAddr).lo, srcIxvm) ∈ pP.blobs ∧
      Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
      parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stxP, pEnv') ∧
      decodeSyntax (ofIxvmByteList stxIxvm) = some stxE ∧
      elabModuleSyntaxCorePure stxE IxElabEnv.empty
        (parseElabClaim (ofIxvmByteList pE.claim)).seedPrelude = .ok elabEnv ∧
      encodeAlphaEnv? elabEnv = some alphaBytes ∧
      blake3FeWords alphaBytes =
        ofFeDigest (parseElabClaim (ofIxvmByteList pE.claim)).outputAddr ∧
      (Blake3Collision (toIxvmByteList (encodeSyntaxAcc stxP .nil)) stxIxvm ∨
       ofIxvmByteList stxIxvm = encodeSyntaxAcc stxP .nil) := by
  obtain ⟨_, _, _, _, _, _, _, srcIxvm, stxP, pEnv', hSrcMem, _, hUtf8, hParse, hOutP⟩ := hP
  obtain ⟨_, _, _, _, _, _, stxIxvm, stxE, elabEnv, alphaBytes, _, hStxHashE, hDec, hElab, hEnc, hOutE, _⟩ := hE
  refine ⟨srcIxvm, stxIxvm, stxP, stxE, pEnv', elabEnv, alphaBytes,
    hSrcMem, hUtf8, hParse, hDec, hElab, hEnc, hOutE, ?_⟩
  by_cases hEq : toIxvmByteList (encodeSyntaxAcc stxP .nil) = stxIxvm
  · right
    rw [← hEq, ofIxvmByteList_toIxvmByteList]
  · left
    refine ⟨hEq, ?_⟩
    show blake3FeWords (encodeSyntaxAcc stxP .nil) = b2m16PureAddr64 stxIxvm
    rw [hOutP, hLink, hStxHashE]

/-! ## Section 5: Concrete Non-Vacuity `#guard` Controls & Axiom Fences -/

private def feFixtureSrc : String := "def idType (x : Type) : Type := x"

private def feFixtureSrcBytes : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListOfByteArray feFixtureSrc.toUTF8

private def feFixtureSrcAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureSrcBytes

private def feFixtureStx : Stx :=
  match parseModuleBytesRaw (ixvmWireToSym feFixtureSrcBytes) defaultParserEnv with
  | some (stx, _) => stx
  | none => .missing

private def feFixtureStxBytes : IxCCAiur.IxVM.Wire.ByteList :=
  toIxvmByteList (encodeSyntaxAcc feFixtureStx .nil)

private def feFixtureStxAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureStxBytes

private def feFixtureElabEnv : IxElabEnv :=
  match elabModuleSyntaxCorePure feFixtureStx IxElabEnv.empty false with
  | .ok env => env
  | .error _ => IxElabEnv.empty

private def feFixtureAlphaAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 (toIxvmByteList (encodeAlphaEnv feFixtureElabEnv))

private def feFixtureParseClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x00, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr))

private def feFixtureParseDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureParseClaim

private def feFixtureParseParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureParseClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureElabClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr)))

private def feFixtureElabDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureElabClaim

private def feFixtureElabParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureElabStxClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList IxCCAiur.IxVM.Wire.zeroAddr64)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureStxAddr)))

private def feFixtureElabStxDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureElabStxClaim

private def feFixtureElabStxParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabStxClaim
    blobs := [(feFixtureStxAddr.lo, feFixtureStxBytes)] }

private def feFixtureIxonLiteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv :=
  match Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest feFixtureElabEnv with
  | .ok e => e
  | .error _ => Ix.Frontend.Circuit.IxonLite.IxonLiteEnv.empty

private def feFixtureIxonRootAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  match Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest feFixtureIxonLiteEnv.claimable with
  | some r => ofFeDigest r
  | none => IxCCAiur.IxVM.Wire.zeroAddr64

private def feFixtureSingleConstAddr : IxCCAiur.IxVM.Wire.Addr64 :=
  match Ix.Frontend.Circuit.IxonLite.lastElem? feFixtureIxonLiteEnv.named with
  | some (_, a) => ofFeDigest a
  | none => IxCCAiur.IxVM.Wire.zeroAddr64

private def feFixtureIxonEnvClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x02, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureIxonRootAddr))

private def feFixtureIxonEnvDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureIxonEnvClaim

private def feFixtureIxonEnvParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureIxonEnvClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

private def feFixtureSingleConstClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x03, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.addr64ToByteList feFixtureSingleConstAddr))

private def feFixtureSingleConstDigest : IxCCAiur.IxVM.Wire.Addr64 :=
  b2m16PureAddr64 feFixtureSingleConstClaim

private def feFixtureSingleConstParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureSingleConstClaim
    blobs := [(feFixtureSrcAddr.lo, feFixtureSrcBytes)] }

-- Positive & negative controls on `verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, `verifyElabIxonLitePure`
#guard verifyParsePure feFixtureParseParams
  feFixtureParseDigest.lo.w0 feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
  feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
  feFixtureParseDigest.hi.w0 feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
  feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 1

#guard verifyParsePure feFixtureParseParams
  (feFixtureParseDigest.lo.w0 + 1) feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
  feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
  feFixtureParseDigest.hi.w0 feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
  feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 0

#guard verifyParsePure feFixtureParseParams
  feFixtureParseDigest.lo.w0 feFixtureParseDigest.lo.w1 feFixtureParseDigest.lo.w2 feFixtureParseDigest.lo.w3
  feFixtureParseDigest.lo.w4 feFixtureParseDigest.lo.w5 feFixtureParseDigest.lo.w6 feFixtureParseDigest.lo.w7
  (feFixtureParseDigest.hi.w0 + 1) feFixtureParseDigest.hi.w1 feFixtureParseDigest.hi.w2 feFixtureParseDigest.hi.w3
  feFixtureParseDigest.hi.w4 feFixtureParseDigest.hi.w5 feFixtureParseDigest.hi.w6 feFixtureParseDigest.hi.w7 == 0

#guard verifyElabPure feFixtureElabParams
  feFixtureElabDigest.lo.w0 feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
  feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
  feFixtureElabDigest.hi.w0 feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
  feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 1

#guard verifyElabPure feFixtureElabParams
  (feFixtureElabDigest.lo.w0 + 1) feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
  feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
  feFixtureElabDigest.hi.w0 feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
  feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 0

#guard verifyElabPure feFixtureElabParams
  feFixtureElabDigest.lo.w0 feFixtureElabDigest.lo.w1 feFixtureElabDigest.lo.w2 feFixtureElabDigest.lo.w3
  feFixtureElabDigest.lo.w4 feFixtureElabDigest.lo.w5 feFixtureElabDigest.lo.w6 feFixtureElabDigest.lo.w7
  (feFixtureElabDigest.hi.w0 + 1) feFixtureElabDigest.hi.w1 feFixtureElabDigest.hi.w2 feFixtureElabDigest.hi.w3
  feFixtureElabDigest.hi.w4 feFixtureElabDigest.hi.w5 feFixtureElabDigest.hi.w6 feFixtureElabDigest.hi.w7 == 0

#guard verifyElabStxPure feFixtureElabStxParams
  feFixtureElabStxDigest.lo.w0 feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
  feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
  feFixtureElabStxDigest.hi.w0 feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
  feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 1

#guard verifyElabStxPure feFixtureElabStxParams
  (feFixtureElabStxDigest.lo.w0 + 1) feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
  feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
  feFixtureElabStxDigest.hi.w0 feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
  feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 0

#guard verifyElabStxPure feFixtureElabStxParams
  feFixtureElabStxDigest.lo.w0 feFixtureElabStxDigest.lo.w1 feFixtureElabStxDigest.lo.w2 feFixtureElabStxDigest.lo.w3
  feFixtureElabStxDigest.lo.w4 feFixtureElabStxDigest.lo.w5 feFixtureElabStxDigest.lo.w6 feFixtureElabStxDigest.lo.w7
  (feFixtureElabStxDigest.hi.w0 + 1) feFixtureElabStxDigest.hi.w1 feFixtureElabStxDigest.hi.w2 feFixtureElabStxDigest.hi.w3
  feFixtureElabStxDigest.hi.w4 feFixtureElabStxDigest.hi.w5 feFixtureElabStxDigest.hi.w6 feFixtureElabStxDigest.hi.w7 == 0

#guard verifyElabIxonLitePure feFixtureIxonEnvParams
  feFixtureIxonEnvDigest.lo.w0 feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
  feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
  feFixtureIxonEnvDigest.hi.w0 feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
  feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 1

#guard verifyElabIxonLitePure feFixtureIxonEnvParams
  (feFixtureIxonEnvDigest.lo.w0 + 1) feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
  feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
  feFixtureIxonEnvDigest.hi.w0 feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
  feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 0

#guard verifyElabIxonLitePure feFixtureIxonEnvParams
  feFixtureIxonEnvDigest.lo.w0 feFixtureIxonEnvDigest.lo.w1 feFixtureIxonEnvDigest.lo.w2 feFixtureIxonEnvDigest.lo.w3
  feFixtureIxonEnvDigest.lo.w4 feFixtureIxonEnvDigest.lo.w5 feFixtureIxonEnvDigest.lo.w6 feFixtureIxonEnvDigest.lo.w7
  (feFixtureIxonEnvDigest.hi.w0 + 1) feFixtureIxonEnvDigest.hi.w1 feFixtureIxonEnvDigest.hi.w2 feFixtureIxonEnvDigest.hi.w3
  feFixtureIxonEnvDigest.hi.w4 feFixtureIxonEnvDigest.hi.w5 feFixtureIxonEnvDigest.hi.w6 feFixtureIxonEnvDigest.hi.w7 == 0

#guard verifyElabIxonLitePure feFixtureSingleConstParams
  feFixtureSingleConstDigest.lo.w0 feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
  feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
  feFixtureSingleConstDigest.hi.w0 feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
  feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 1

#guard verifyElabIxonLitePure feFixtureSingleConstParams
  (feFixtureSingleConstDigest.lo.w0 + 1) feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
  feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
  feFixtureSingleConstDigest.hi.w0 feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
  feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 0

#guard verifyElabIxonLitePure feFixtureSingleConstParams
  feFixtureSingleConstDigest.lo.w0 feFixtureSingleConstDigest.lo.w1 feFixtureSingleConstDigest.lo.w2 feFixtureSingleConstDigest.lo.w3
  feFixtureSingleConstDigest.lo.w4 feFixtureSingleConstDigest.lo.w5 feFixtureSingleConstDigest.lo.w6 feFixtureSingleConstDigest.lo.w7
  (feFixtureSingleConstDigest.hi.w0 + 1) feFixtureSingleConstDigest.hi.w1 feFixtureSingleConstDigest.hi.w2 feFixtureSingleConstDigest.hi.w3
  feFixtureSingleConstDigest.hi.w4 feFixtureSingleConstDigest.hi.w5 feFixtureSingleConstDigest.hi.w6 feFixtureSingleConstDigest.hi.w7 == 0

/-- info: 'IxCCAiur.Frontend.Semantics.verifyParsePure_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyParsePure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.verifyElabPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabPure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.verifyElabStxPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabStxPure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.verifyElabIxonLitePure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabIxonLitePure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.parse_output_unique_modulo_blake3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parse_output_unique_modulo_blake3

/-- info: 'IxCCAiur.Frontend.Semantics.alphaEnv_output_unique_modulo_blake3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alphaEnv_output_unique_modulo_blake3

/-- info: 'IxCCAiur.Frontend.Semantics.compositional_parse_then_elab_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compositional_parse_then_elab_sound

end IxCCAiur.Frontend.Semantics
