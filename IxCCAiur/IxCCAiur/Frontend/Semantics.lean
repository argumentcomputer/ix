import IxCCAiur.Frontend.Entry
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.PartitionGlue

/-! # Pure Semantic Soundness & Compositional Gluing for `IxCCAiur.Frontend` (`E11`)

Proves pure-Lean semantic soundness for all three `VerifyParams`-based certified frontend
entrypoints (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`), composes them with
the wire-codec injectivity theorems from `Ix.Frontend.Circuit.Wire` (`encodeSyntaxAcc_injective`,
`encodeAlphaEnv_injective`), and proves compositional parse-then-elaborate gluing modulo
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
  | .cons b rest => congrArg (IxCCAiur.IxVM.Wire.ByteList.cons b) (toIxvmByteList_ofIxvmByteList rest)

theorem ofIxvmByteList_toIxvmByteList :
    ∀ bs : Ix.Frontend.Circuit.Wire.ByteList, ofIxvmByteList (toIxvmByteList bs) = bs
  | .nil => rfl
  | .cons b rest => congrArg (Ix.Frontend.Circuit.Wire.ByteList.cons b) (ofIxvmByteList_toIxvmByteList rest)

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
  cases a; cases b; cases h; rfl

private theorem feDigestWordsEq_eq_true {a b : Ix.Frontend.Circuit.Wire.DigestWords}
    (h : Ix.Frontend.Circuit.Wire.digestWordsEq a b = true) : a = b := by
  cases a; cases b
  unfold Ix.Frontend.Circuit.Wire.digestWordsEq at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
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
    (d : IxCCAiur.IxVM.Wire.DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.kind = 0 ∧
  claim.seedPrelude = false ∧
  claim.hasImports = false ∧
  claim.hasSyntax = false ∧
  claim.hasExports = false ∧
  ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (pEnv' : IxParserEnv),
    (ofFeDigest claim.sourceAddr, srcIxvm) ∈ p.blobs ∧
    blake3PureWords srcIxvm = ofFeDigest claim.sourceAddr ∧
    Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
    parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stx, pEnv') ∧
    blake3FeWords (encodeSyntaxAcc stx .nil) = ofFeDigest claim.outputAddr

/-- Pure semantic conclusion of an accepted `verifyElabPure` run at public claim digest `d`. -/
def ElabClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.hasImports = false ∧
  ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (pEnv' : IxParserEnv),
    (ofFeDigest claim.sourceAddr, srcIxvm) ∈ p.blobs ∧
    blake3PureWords srcIxvm = ofFeDigest claim.sourceAddr ∧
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
      ∃ elabEnv : IxElabEnv,
        elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude = .ok elabEnv ∧
        blake3FeWords (encodeAlphaEnv elabEnv) = ofFeDigest claim.outputAddr ∧
        (claim.hasExports = true →
          blake3FeWords (encodeExportsPure elabEnv) = ofFeDigest claim.exportsAddr)))

/-- Pure semantic conclusion of an accepted `verifyElabStxPure` run at public claim digest `d`. -/
def ElabStxClaimSemantic (p : IxCCAiur.IxVM.VerifyParams)
    (d : IxCCAiur.IxVM.Wire.DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  let claim := parseElabClaim (ofIxvmByteList p.claim)
  claim.ok = true ∧
  claim.kind = 1 ∧
  claim.hasSyntax = true ∧
  claim.hasImports = false ∧
  claim.sourceAddr = zeroDigestWords ∧
  ∃ (stxIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Stx) (elabEnv : IxElabEnv),
    (ofFeDigest claim.syntaxAddr, stxIxvm) ∈ p.blobs ∧
    blake3PureWords stxIxvm = ofFeDigest claim.syntaxAddr ∧
    decodeSyntax (ofIxvmByteList stxIxvm) = some stx ∧
    elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude = .ok elabEnv ∧
    blake3FeWords (encodeAlphaEnv elabEnv) = ofFeDigest claim.outputAddr ∧
    (claim.hasExports = true →
      blake3FeWords (encodeExportsPure elabEnv) = ofFeDigest claim.exportsAddr)

/-! ## Section 3: Pure Soundness Theorems (`verify*Pure = 1 → *Semantic`) -/

theorem verifyParsePure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.DigestWords}
    (h : verifyParsePure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    ParseClaimSemantic p d := by
  unfold verifyParsePure at h
  dsimp only at h
  cases hrc : p.index.readClaim ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    have hdEq : (⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ : IxCCAiur.IxVM.Wire.DigestWords) = d := by
      cases d; rfl
    rw [hdEq] at hClaimHash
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
                digestWordsEq_eq_true hOutEq⟩
            · cases h0

theorem verifyElabPure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.DigestWords}
    (h : verifyElabPure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    ElabClaimSemantic p d := by
  unfold verifyElabPure at h
  dsimp only at h
  cases hrc : p.index.readClaim ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    have hdEq : (⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ : IxCCAiur.IxVM.Wire.DigestWords) = d := by
      cases d; rfl
    rw [hdEq] at hClaimHash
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
                    Or.inl ⟨hk0', hSeed, hStx, hExp, digestWordsEq_eq_true hOutEq⟩⟩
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
                    exact digestWordsEq_eq_true hStxOk
                  cases he : elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
                  | error _ => rw [he] at hElabBody; cases hElabBody
                  | ok elabEnv =>
                    rw [he] at hElabBody
                    dsimp only at hElabBody
                    rcases ite_nat_eq_one_elim hElabBody with ⟨_, h0⟩ | ⟨hOutOk, hExpBody⟩
                    · cases h0
                    · simp only [Bool.not_eq_false'] at hOutOk
                      have hOutEq := digestWordsEq_eq_true hOutOk
                      have hExpSound : claim.hasExports = true →
                          blake3FeWords (encodeExportsPure elabEnv) = ofFeDigest claim.exportsAddr := by
                        intro hexp
                        rw [hexp] at hExpBody
                        simp only [↓reduceIte] at hExpBody
                        rcases ite_nat_eq_one_elim hExpBody with ⟨hEq, _⟩ | ⟨_, h0⟩
                        · exact digestWordsEq_eq_true hEq
                        · cases h0
                      exact ⟨hClaimHash, hOk, hImp, srcIxvm, stx, pEnv',
                        hBlobMem, hSrcHash, hUtf8, hp,
                        Or.inr ⟨hk1', hStxSound, elabEnv, he, hOutEq, hExpSound⟩⟩
              · cases h0

theorem verifyElabStxPure_sound {p : IxCCAiur.IxVM.VerifyParams}
    {d : IxCCAiur.IxVM.Wire.DigestWords}
    (h : verifyElabStxPure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    ElabStxClaimSemantic p d := by
  unfold verifyElabStxPure at h
  dsimp only at h
  cases hrc : p.index.readClaim ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ with
  | none => rw [hrc] at h; cases h
  | some claimIxvm =>
    rw [hrc] at h
    dsimp only at h
    obtain ⟨hClaimEq, hClaimHash⟩ := readClaim_sound hrc
    have hClaimEq' : claimIxvm = p.claim := hClaimEq
    subst hClaimEq'
    have hdEq : (⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ : IxCCAiur.IxVM.Wire.DigestWords) = d := by
      cases d; rfl
    rw [hdEq] at hClaimHash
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
            rcases ite_nat_eq_one_elim hBody with ⟨_, h0⟩ | ⟨hOutOk, hExpBody⟩
            · cases h0
            · simp only [Bool.not_eq_false'] at hOutOk
              have hOutEq := digestWordsEq_eq_true hOutOk
              have hExpSound : claim.hasExports = true →
                  blake3FeWords (encodeExportsPure elabEnv) = ofFeDigest claim.exportsAddr := by
                intro hexp
                rw [hexp] at hExpBody
                simp only [↓reduceIte] at hExpBody
                rcases ite_nat_eq_one_elim hExpBody with ⟨hEq, _⟩ | ⟨_, h0⟩
                · exact digestWordsEq_eq_true hEq
                · cases h0
              exact ⟨hClaimHash, hOk, hKind1, hHasStx, hImp, hSrc0,
                stxIxvm, stx, elabEnv, hBlobMem, hStxHash, hdec, he, hOutEq, hExpSound⟩

/-! ## Section 4: Wire-Injectivity Uniqueness & Compositional Parse+Elab Gluing -/

/-- A concrete BLAKE3 collision between two distinct `IxCCAiur.IxVM.Wire.ByteList` streams. -/
def Blake3Collision (a b : IxCCAiur.IxVM.Wire.ByteList) : Prop :=
  a ≠ b ∧ blake3PureWords a = blake3PureWords b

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

/-- Two `IxElabEnv`s with identical `blake3FeWords (encodeAlphaEnv ·)` either exhibit a concrete
    BLAKE3 collision or have identical alpha-canonical sorted constant sequences. -/
theorem alphaEnv_output_unique_modulo_blake3 {e₁ e₂ : IxElabEnv}
    (hHash : blake3FeWords (encodeAlphaEnv e₁) = blake3FeWords (encodeAlphaEnv e₂)) :
    Blake3Collision (toIxvmByteList (encodeAlphaEnv e₁)) (toIxvmByteList (encodeAlphaEnv e₂)) ∨
    (envSortedConsts e₁).map constantInfoAlphaCanon =
      (envSortedConsts e₂).map constantInfoAlphaCanon := by
  by_cases hEq : toIxvmByteList (encodeAlphaEnv e₁) = toIxvmByteList (encodeAlphaEnv e₂)
  · exact Or.inr (encodeAlphaEnv_injective e₁ e₂ (toIxvmByteList_inj hEq))
  · exact Or.inl ⟨hEq, hHash⟩

/-- **Compositional Parse-then-Elab Gluing (`verifyParsePure` + `verifyElabStxPure`):**
    If `verifyParsePure` accepts `(pP, dP)` (binding authenticated source bytes to `outputAddr`)
    and `verifyElabStxPure` accepts `(pE, dE)` whose `syntaxAddr` equals `outputAddr`, then
    either the prover exhibited a concrete BLAKE3 collision on the syntax wire stream, OR the
    exact canonical `encodeSyntaxAcc stxP .nil` bytes parsed from `srcIxvm` in `pP.blobs` are
    the exact stream decoded by `decodeSyntax` and elaborated by `elabModuleSyntaxCorePure`
    into `elabEnv` matching `claimE.outputAddr`. -/
theorem compositional_parse_then_elab_sound
    {pP pE : IxCCAiur.IxVM.VerifyParams} {dP dE : IxCCAiur.IxVM.Wire.DigestWords}
    (hP : ParseClaimSemantic pP dP)
    (hE : ElabStxClaimSemantic pE dE)
    (hLink : (parseElabClaim (ofIxvmByteList pP.claim)).outputAddr =
             (parseElabClaim (ofIxvmByteList pE.claim)).syntaxAddr) :
    ∃ (srcIxvm stxIxvm : IxCCAiur.IxVM.Wire.ByteList) (stxP stxE : Stx)
      (pEnv' : IxParserEnv) (elabEnv : IxElabEnv),
      (ofFeDigest (parseElabClaim (ofIxvmByteList pP.claim)).sourceAddr, srcIxvm) ∈ pP.blobs ∧
      Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
      parseModuleBytesRaw (ixvmWireToSym srcIxvm) defaultParserEnv = some (stxP, pEnv') ∧
      decodeSyntax (ofIxvmByteList stxIxvm) = some stxE ∧
      elabModuleSyntaxCorePure stxE IxElabEnv.empty
        (parseElabClaim (ofIxvmByteList pE.claim)).seedPrelude = .ok elabEnv ∧
      blake3FeWords (encodeAlphaEnv elabEnv) =
        ofFeDigest (parseElabClaim (ofIxvmByteList pE.claim)).outputAddr ∧
      (Blake3Collision (toIxvmByteList (encodeSyntaxAcc stxP .nil)) stxIxvm ∨
       ofIxvmByteList stxIxvm = encodeSyntaxAcc stxP .nil) := by
  obtain ⟨_, _, _, _, _, _, _, srcIxvm, stxP, pEnv', hSrcMem, _, hUtf8, hParse, hOutP⟩ := hP
  obtain ⟨_, _, _, _, _, _, stxIxvm, stxE, elabEnv, _, hStxHashE, hDec, hElab, hOutE, _⟩ := hE
  refine ⟨srcIxvm, stxIxvm, stxP, stxE, pEnv', elabEnv,
    hSrcMem, hUtf8, hParse, hDec, hElab, hOutE, ?_⟩
  by_cases hEq : toIxvmByteList (encodeSyntaxAcc stxP .nil) = stxIxvm
  · right
    rw [← hEq, ofIxvmByteList_toIxvmByteList]
  · left
    refine ⟨hEq, ?_⟩
    show blake3FeWords (encodeSyntaxAcc stxP .nil) = blake3PureWords stxIxvm
    rw [hOutP, hLink, hStxHashE]

/-! ## Section 5: Concrete Non-Vacuity `#guard` Controls & Axiom Fences -/

private def feFixtureSrc : String := "def idType (x : Type) : Type := x"

private def feFixtureSrcBytes : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListOfByteArray feFixtureSrc.toUTF8

private def feFixtureSrcAddr : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords feFixtureSrcBytes

private def feFixtureStx : Stx :=
  match parseModuleBytesRaw (ixvmWireToSym feFixtureSrcBytes) defaultParserEnv with
  | some (stx, _) => stx
  | none => .missing

private def feFixtureStxBytes : IxCCAiur.IxVM.Wire.ByteList :=
  toIxvmByteList (encodeSyntaxAcc feFixtureStx .nil)

private def feFixtureStxAddr : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords feFixtureStxBytes

private def feFixtureElabEnv : IxElabEnv :=
  match elabModuleSyntaxCorePure feFixtureStx IxElabEnv.empty false with
  | .ok env => env
  | .error _ => IxElabEnv.empty

private def feFixtureAlphaAddr : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords (toIxvmByteList (encodeAlphaEnv feFixtureElabEnv))

private def feFixtureParseClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x00, 0x00])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureStxAddr))

private def feFixtureParseDigest : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords feFixtureParseClaim

private def feFixtureParseParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureParseClaim
    blobs := [(feFixtureSrcAddr, feFixtureSrcBytes)] }

private def feFixtureElabClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureSrcAddr)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureStxAddr)))

private def feFixtureElabDigest : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords feFixtureElabClaim

private def feFixtureElabParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabClaim
    blobs := [(feFixtureSrcAddr, feFixtureSrcBytes)] }

private def feFixtureElabStxClaim : IxCCAiur.IxVM.Wire.ByteList :=
  IxCCAiur.IxVM.Wire.byteListAppend
    (IxCCAiur.IxVM.Wire.byteListOfNatList [0xE8, 0x0B, 0x04, 0x03, 0x01, 0x04])
    (IxCCAiur.IxVM.Wire.byteListAppend
      (IxCCAiur.IxVM.Wire.digestWordsToByteList IxCCAiur.IxVM.Wire.zeroDigestWords)
      (IxCCAiur.IxVM.Wire.byteListAppend
        (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureAlphaAddr)
        (IxCCAiur.IxVM.Wire.digestWordsToByteList feFixtureStxAddr)))

private def feFixtureElabStxDigest : IxCCAiur.IxVM.Wire.DigestWords :=
  blake3PureWords feFixtureElabStxClaim

private def feFixtureElabStxParams : IxCCAiur.IxVM.VerifyParams :=
  { claim := feFixtureElabStxClaim
    blobs := [(feFixtureStxAddr, feFixtureStxBytes)] }

-- Positive & negative controls on `verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`
#guard verifyParsePure feFixtureParseParams
  feFixtureParseDigest.w0 feFixtureParseDigest.w1 feFixtureParseDigest.w2 feFixtureParseDigest.w3
  feFixtureParseDigest.w4 feFixtureParseDigest.w5 feFixtureParseDigest.w6 feFixtureParseDigest.w7 == 1

#guard verifyParsePure feFixtureParseParams
  (feFixtureParseDigest.w0 + 1) feFixtureParseDigest.w1 feFixtureParseDigest.w2 feFixtureParseDigest.w3
  feFixtureParseDigest.w4 feFixtureParseDigest.w5 feFixtureParseDigest.w6 feFixtureParseDigest.w7 == 0

#guard verifyElabPure feFixtureElabParams
  feFixtureElabDigest.w0 feFixtureElabDigest.w1 feFixtureElabDigest.w2 feFixtureElabDigest.w3
  feFixtureElabDigest.w4 feFixtureElabDigest.w5 feFixtureElabDigest.w6 feFixtureElabDigest.w7 == 1

#guard verifyElabPure feFixtureElabParams
  (feFixtureElabDigest.w0 + 1) feFixtureElabDigest.w1 feFixtureElabDigest.w2 feFixtureElabDigest.w3
  feFixtureElabDigest.w4 feFixtureElabDigest.w5 feFixtureElabDigest.w6 feFixtureElabDigest.w7 == 0

#guard verifyElabStxPure feFixtureElabStxParams
  feFixtureElabStxDigest.w0 feFixtureElabStxDigest.w1 feFixtureElabStxDigest.w2 feFixtureElabStxDigest.w3
  feFixtureElabStxDigest.w4 feFixtureElabStxDigest.w5 feFixtureElabStxDigest.w6 feFixtureElabStxDigest.w7 == 1

#guard verifyElabStxPure feFixtureElabStxParams
  (feFixtureElabStxDigest.w0 + 1) feFixtureElabStxDigest.w1 feFixtureElabStxDigest.w2 feFixtureElabStxDigest.w3
  feFixtureElabStxDigest.w4 feFixtureElabStxDigest.w5 feFixtureElabStxDigest.w6 feFixtureElabStxDigest.w7 == 0

/-- info: 'IxCCAiur.Frontend.Semantics.verifyParsePure_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyParsePure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.verifyElabPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabPure_sound

/-- info: 'IxCCAiur.Frontend.Semantics.verifyElabStxPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyElabStxPure_sound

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
