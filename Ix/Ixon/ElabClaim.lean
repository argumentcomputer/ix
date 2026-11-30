/-
  # ElabClaim: Provable Statement-to-Ixon Elaboration Claims (`0xE8 0x0B`)

  Minimal, self-contained wire codec, dynamic-link bridge, and bounded
  statement elaborator for `ElabClaim` (`TagN(4, 0xE, 19)` = `[0xE8, 0x0B]`),
  matching the reserved slot in `Ix/Claim.lean` (`0xE` variant 19) and
  Appendix A of the Ix specification without colliding with `RoleTable`
  (`E8 03`, variant 11) or `LiteralClass` (`E8 04`, variant 12).

  Every serialized `ElabClaim` is strictly rejected by `Ix.Claim.de`, leaving
  frozen `IxVM.Consistency.InScopeTyping` and `CircuitComposed` untouched.
-/

import Ix.Claim
import Ix.DynamicLink.Spec
import Ix.DynamicLink.Codec
import Ix.Address.Pure

set_option autoImplicit false

namespace Ixon

open Ix (Claim ClaimContext)

/-- `TagN(4, 0xE, 19)` (`0xE8 0x0B`): reserved frontend elaboration claim slot
    from `Ix/Claim.lean`'s tag registry. -/
def VARIANT_ELAB_CLAIM : UInt64 := 19

/-- Pack a 32-byte `Address` into 8 little-endian `UInt64` words (each `< 2^32`),
    matching `Ix.DynamicLink.CodecTag.ixonAddrPair` and `EvalAbi.pack32`. -/
def packAddrU32Words (a : Address) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.mkEmpty 8
  for i in [0:8] do
    let b0 := (a.hash.data.getD (4 * i) 0).toUInt64
    let b1 := (a.hash.data.getD (4 * i + 1) 0).toUInt64
    let b2 := (a.hash.data.getD (4 * i + 2) 0).toUInt64
    let b3 := (a.hash.data.getD (4 * i + 3) 0).toUInt64
    out := out.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return out

/-- Statement-only `ElabClaim` (`0xE8 0x0B`): binds the BLAKE3 digest of a
    human-readable source statement blob `sourceAddr` to the content address
    `constAddr` of its elaborated canonical `Ixon.Constant`.

    Wire framing at `Ixon.Env.OBJECT_FORMAT = 4`:
    `E8 0B | 04 03 | sourceAddr:32 | constAddr:32` (68 bytes). -/
structure ElabClaim where
  sourceAddr : Address
  constAddr  : Address
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ElabClaim

def put (c : ElabClaim) : PutM Unit := do
  putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
  Claim.putScope Claim.VALIDATOR_ERASED_LEAN
  Serialize.put c.sourceAddr
  Serialize.put c.constAddr

def get : GetM ElabClaim := do
  let tag ← getTagN 4
  if tag.flag != Claim.FLAG_CLAIM || tag.value != VARIANT_ELAB_CLAIM then
    throw s!"ElabClaim.get: expected flag 0xE variant {VARIANT_ELAB_CLAIM}, got flag {tag.flag} variant {tag.value}"
  let format ← getU8
  unless format == Ixon.Env.OBJECT_FORMAT do
    throw s!"ElabClaim.get: unsupported object format {format}, expected {Ixon.Env.OBJECT_FORMAT}"
  let validator ← getU8
  unless validator == Claim.VALIDATOR_ERASED_LEAN do
    throw s!"ElabClaim.get: expected validator {Claim.VALIDATOR_ERASED_LEAN}, got {validator}"
  let sourceAddr ← Serialize.get
  let constAddr ← Serialize.get
  return { sourceAddr, constAddr }

def ser (c : ElabClaim) : ByteArray := runPut (put c)
def de (bytes : ByteArray) : Except String ElabClaim := runGetExact get bytes

/-- Pure BLAKE3 commitment digest of an `ElabClaim`. -/
def commit (c : ElabClaim) : Address := Address.blake3Pure (ser c)

/-- Emit the canonical Tier-1 Shape-17 `DynamicLinkStatement` (`0xE8 0x0D`)
    under `CodecTag.ixonAddrPair` (`codec = 1`) pairing `sourceAddr` (8 u32
    public inputs) with `constAddr` (8 u32 public outputs). -/
def toDynamicLinkStatement (c : ElabClaim) (circuit : Ix.DynamicLink.CircuitRef)
    (bridge? : Option Ix.DynamicLink.BridgeBinding := none) :
    Ix.DynamicLink.DynamicLinkStatement :=
  { circuit
    pubInputs := packAddrU32Words c.sourceAddr
    pubOutputs := packAddrU32Words c.constAddr
    bridge? }

instance : ToString ElabClaim where
  toString c := s!"ElabClaim(source={c.sourceAddr}, const={c.constAddr})"

theorem tag_bytes :
    (runPut (putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM)).data = #[0xE8, 0x0B] := by
  decide

theorem header_bytes :
    (runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                Claim.putScope Claim.VALIDATOR_ERASED_LEAN)).data = #[0xE8, 0x0B, 0x04, 0x03] := by
  decide

theorem ser_eq_append (c : ElabClaim) :
    ser c = (⟨#[0xE8, 0x0B, 0x04, 0x03]⟩ : ByteArray) ++ c.sourceAddr.hash ++ c.constAddr.hash := by
  have hpref :
      runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                 Claim.putScope Claim.VALIDATOR_ERASED_LEAN) = ⟨#[0xE8, 0x0B, 0x04, 0x03]⟩ := by
    apply ByteArray.ext
    exact header_bytes
  have hser :
      ser c =
        ((runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                     Claim.putScope Claim.VALIDATOR_ERASED_LEAN)).append c.sourceAddr.hash).append
          c.constAddr.hash := rfl
  rw [hser, hpref]
  rfl

theorem ser_size (c : ElabClaim)
    (hSrc : c.sourceAddr.hash.size = 32) (hConst : c.constAddr.hash.size = 32) :
    (ser c).size = 68 := by
  rw [ser_eq_append]
  have h4 : (⟨#[0xE8, 0x0B, 0x04, 0x03]⟩ : ByteArray).size = 4 := rfl
  simp [ByteArray.size_append, h4, hSrc, hConst]

/-- `ElabClaim` uses TagN variant 19 (`0xE8 0x0B`), which is outside `Ix.Claim.de`'s
    accepted variants (`3..8, 10, 13`) and is therefore strictly disjoint from frozen
    `IxVM.Consistency.InScopeTyping`. -/
theorem variant_disjoint_from_claim :
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_EVAL_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_CHECK_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_CHECK_ENV_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_REVEAL_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_CONTAINS_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_CATALOG_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_BINDING_CLAIM ∧
    VARIANT_ELAB_CLAIM ≠ Claim.VARIANT_COMPILE_CLAIM := by
  decide

end ElabClaim

/-- Full environment-level elaboration claim (`Text -> Syntax -> Environment`,
    matching `origin/jcb/ix-frontend`'s decomposition into `Claim.eval` + `Claim.checkEnv`).
    Projects to statement-only `ElabClaim` via `toStatementClaim`. -/
structure ElabEnvClaim where
  ctx         : ClaimContext
  sourceAddr  : Address
  syntaxAddr  : Address
  envAddr     : Address
  assumptions : Option Address := none
  deriving BEq, Repr, Inhabited

namespace ElabEnvClaim

def toParseEvalClaim (c : ElabEnvClaim) (parseAppAddr : Address) : Claim :=
  .eval c.ctx parseAppAddr c.syntaxAddr c.assumptions

def toElabEvalClaim (c : ElabEnvClaim) (elabAppAddr : Address) : Claim :=
  .eval c.ctx elabAppAddr c.envAddr c.assumptions

def toCheckEnvClaim (c : ElabEnvClaim) : Claim :=
  .checkEnv c.ctx c.envAddr c.assumptions

def toStatementClaim (c : ElabEnvClaim) (constAddr : Address) : ElabClaim :=
  { sourceAddr := c.sourceAddr, constAddr }

end ElabEnvClaim

/-! ## Bounded Statement Elaborator (`propId` & `AnthropicFLT` Statement Fixtures)

Pure deterministic bounded lexer/parser for the Appendix A `propId` theorem and
the `AnthropicFLT` (`FinalCheck.lean`) statement fixture, producing canonical
`ElabClaim` objects without depending on `Ix.Frontend`'s full store/iroh stack. -/

namespace BoundedStatementElab

/-- Exact Appendix A worked-example statement text (`paper_next.tex` §A.9). -/
def propIdSource : String :=
  "theorem propId (P : Prop) (h : P) : P := h"

/-- Exact `AnthropicFLT` (`FinalCheck.lean`) human-readable proposition source text
    from `origin/jcb/ix-frontend:Tests/Ix/Frontend.lean`. -/
def fltStatementSource : String :=
  "axiom flt_pinned (n : ℕ) (hn : 3 ≤ n) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a ^ n + b ^ n ≠ c ^ n\ndef FermatLastTheorem : Prop := ∀ n : ℕ, n > 2 → ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n"

/-- Canonical `Ixon.Constant` for `theorem propId (P : Prop) (h : P) : P := h`
    (with empty binder section, or populated by `Ix.CompileM.compileCertified`). -/
def propIdConstantBase : Constant :=
  { info := .defn
      { kind := .thm
        safety := .safe
        asserts := {}
        lvls := 0
        typ := .all (.sort 0) (.all (.var 0) (.var 1))
        value := .lam (.sort 0) (.lam (.var 0) (.var 0)) }
    sharing := #[]
    refs := #[]
    univs := #[.zero]
    binders := #[] }

/-- Tokenize ASCII/Unicode whitespace-delimited Lean statement text into symbols and identifiers. -/
def tokenizeStatement (src : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc.reverse
    | ':' :: '=' :: rest' =>
      let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      go rest' [] (":=" :: acc)
    | c :: rest =>
      if c == ' ' || c == '\n' || c == '\r' || c == '\t' then
        let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc
      else if c == '(' || c == ')' || c == ',' || c == ':' then
        let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] (String.singleton c :: acc)
      else
        go rest (c :: cur) acc
  termination_by cs.length
  go src.toList [] []

/-- Pure bounded elaboration of a polymorphic identity proposition
    `theorem <name> (<P> : Prop) (<h> : <P>) : <P> := <h>` into its canonical
    alpha-invariant `Ixon.Constant` (strictly invariant under renaming `<name>`,
    `<P>`, `<h>`) and corresponding `ElabClaim`. -/
def elabPropIdStatement (src : String) (constOverride? : Option Constant := none) :
    Except String (Constant × ElabClaim) := do
  match tokenizeStatement src with
  | ["theorem", _, "(", p1, ":", "Prop", ")", "(", h1, ":", p2, ")", ":", p3, ":=", h2] =>
    if p1 != p2 || p1 != p3 || h1 != h2 then
      throw "elabPropIdStatement: binder mismatch"
    let c := constOverride?.getD propIdConstantBase
    let srcAddr := Address.blake3Pure src.toUTF8
    let constAddr := Address.blake3Pure (serConstant c)
    return (c, { sourceAddr := srcAddr, constAddr })
  | toks =>
    throw s!"elabPropIdStatement: unexpected token sequence ({toks.length} tokens)"

/-- Validate the exact token structure of the `AnthropicFLT` statement fixture
    (`flt_pinned` + `FermatLastTheorem`) and bind its UTF-8 source digest to
    an elaborated target `constAddr` via a canonical 68-byte `ElabClaim`. -/
def verifyFltStatementSyntax (src : String) : Bool :=
  tokenizeStatement src ==
    [ "axiom", "flt_pinned",
      "(", "n", ":", "ℕ", ")",
      "(", "hn", ":", "3", "≤", "n", ")",
      "(", "a", "b", "c", ":", "ℕ", ")",
      "(", "ha", ":", "0", "<", "a", ")",
      "(", "hb", ":", "0", "<", "b", ")",
      "(", "hc", ":", "0", "<", "c", ")",
      ":", "a", "^", "n", "+", "b", "^", "n", "≠", "c", "^", "n",
      "def", "FermatLastTheorem", ":", "Prop", ":=",
      "∀", "n", ":", "ℕ", ",", "n", ">", "2", "→",
      "∀", "a", "b", "c", ":", "ℕ", ",",
      "a", "≠", "0", "→", "b", "≠", "0", "→", "c", "≠", "0", "→",
      "a", "^", "n", "+", "b", "^", "n", "≠", "c", "^", "n" ]

def mkFltElabClaim (src : String) (constAddr : Address) : Except String ElabClaim := do
  unless verifyFltStatementSyntax src do
    throw "mkFltElabClaim: source does not match bounded AnthropicFLT statement grammar"
  return { sourceAddr := Address.blake3Pure src.toUTF8, constAddr }

end BoundedStatementElab

end Ixon
