module

public import Ix.Claim
public import Ix.DynamicLink.Spec
public import Ix.DynamicLink.Codec
public import Ix.Address.Pure
import all Ix.Claim
import all Ix.Ixon
import all Ix.Common
import all IxCK.Ixon.Codec

/-!
  # ElabClaim: Unified Content-Addressed Elaboration Claim (`0xE8 0x0B | 04 03`)

  Single canonical elaboration claim format under the reserved slot
  `TagN(4, 0xE, 19)` (`[0xE8, 0x0B]`) and scope `[0x04, 0x03]`
  (`OBJECT_FORMAT = 4`, `VALIDATOR_ERASED_LEAN = 3`), binding a UTF-8 source
  blob digest (`sourceAddr`) to its elaborated output (`outputAddr`), with
  explicit commitment `kind`, `flags`, and optional content-addressed
  `importsAddr`, `syntaxAddr`, and `exportsAddr`:

  ```text
  E8 0B | 04 03 | kind:u8 | flags:u8 | sourceAddr:32 | outputAddr:32
    [if flags & 0x02 : importsAddr:32]
    [if flags & 0x04 : syntaxAddr:32]
    [if flags & 0x08 : exportsAddr:32]
  ```

  Covers single-statement claims (`kind = .singleConst`, 70 B), parse-only
  claims (`kind = .parseOnly`, 70 B), compositional syntax-to-environment
  elaboration (`kind = .alphaEnv` / `.ixonEnv` with `syntaxAddr`, 102 B),
  and full export-bound module claims (`+ exportsAddr`, 134 B).

  Every serialized `ElabClaim` is strictly rejected by `Ix.Claim.de`, leaving
  frozen `IxVM.Consistency.InScopeTyping` and `CircuitComposed` untouched.
-/

public section

set_option autoImplicit false

namespace Ixon

open Ix (Claim ClaimContext)

/-- `TagN(4, 0xE, 19)` (`0xE8 0x0B`): reserved frontend elaboration claim slot
    from `Ix/Claim.lean`'s tag registry. -/
def VARIANT_ELAB_CLAIM : UInt64 := 19

/-- Pack a 32-byte `Address` into 8 little-endian `UInt64` words (each `< 2^32`),
    matching `Ix.DynamicLink.CodecTag.ixonAddrSingle` / `ixonAddrPair` and
    `EvalAbi.pack32`. -/
def packAddrU32Words (a : Address) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.mkEmpty 8
  for i in [0:8] do
    let b0 := (a.hash.data.getD (4 * i) 0).toUInt64
    let b1 := (a.hash.data.getD (4 * i + 1) 0).toUInt64
    let b2 := (a.hash.data.getD (4 * i + 2) 0).toUInt64
    let b3 := (a.hash.data.getD (4 * i + 3) 0).toUInt64
    out := out.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return out

/-- What `ElabClaim.outputAddr` commits to. -/
inductive ElabOutputKind where
  /-- `0`: parse-only claim (`outputAddr` = canonical syntax tree digest). -/
  | parseOnly
  /-- `1`: alpha-canonical elaborated environment digest (omitting binder names / cached hashes). -/
  | alphaEnv
  /-- `2`: canonical `Ixon.Env` / Merkle root of elaborated `Ixon.Constant`s. -/
  | ixonEnv
  /-- `3`: single canonical `Ixon.Constant` content address. -/
  | singleConst
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ElabOutputKind

def toU8 : ElabOutputKind → UInt8
  | .parseOnly   => 0
  | .alphaEnv    => 1
  | .ixonEnv     => 2
  | .singleConst => 3

def ofU8? : UInt8 → Option ElabOutputKind
  | 0 => some .parseOnly
  | 1 => some .alphaEnv
  | 2 => some .ixonEnv
  | 3 => some .singleConst
  | _ => none

theorem ofU8?_toU8 (k : ElabOutputKind) : ofU8? k.toU8 = some k := by
  cases k <;> rfl

end ElabOutputKind

/-- Unified content-addressed elaboration claim (`0xE8 0x0B | 04 03`). -/
structure ElabClaim where
  /-- Commitment kind for `outputAddr`. -/
  kind        : ElabOutputKind := .alphaEnv
  /-- Whether elaboration seeds the standard Ix prelude. -/
  seedPrelude : Bool := true
  /-- BLAKE3 digest of the UTF-8 `.ix` source text blob. -/
  sourceAddr  : Address
  /-- Content address of the elaborated output (semantics governed by `kind`). -/
  outputAddr  : Address
  /-- Optional content address of imported Ixon environment / dependency map. -/
  importsAddr : Option Address := none
  /-- Optional canonical digest of the parsed syntax tree. -/
  syntaxAddr  : Option Address := none
  /-- Optional content address of sorted `Name -> Address` export bindings. -/
  exportsAddr : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ElabClaim

def FLAG_SEED_PRELUDE : UInt8 := 0x01
def FLAG_HAS_IMPORTS  : UInt8 := 0x02
def FLAG_HAS_SYNTAX   : UInt8 := 0x04
def FLAG_HAS_EXPORTS  : UInt8 := 0x08

/-- Construct a minimal single-constant elaboration claim (`kind = .singleConst`, `flags = 0`). -/
def ofStatement (sourceAddr constAddr : Address) : ElabClaim :=
  { kind := .singleConst, seedPrelude := false, sourceAddr, outputAddr := constAddr }

def flagsByte (c : ElabClaim) : UInt8 :=
  (if c.seedPrelude then FLAG_SEED_PRELUDE else 0) |||
  (if c.importsAddr.isSome then FLAG_HAS_IMPORTS else 0) |||
  (if c.syntaxAddr.isSome then FLAG_HAS_SYNTAX else 0) |||
  (if c.exportsAddr.isSome then FLAG_HAS_EXPORTS else 0)

def put (c : ElabClaim) : PutM Unit := do
  putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
  Claim.putScope Claim.VALIDATOR_ERASED_LEAN
  putU8 c.kind.toU8
  putU8 c.flagsByte
  Serialize.put c.sourceAddr
  Serialize.put c.outputAddr
  if let some a := c.importsAddr then
    Serialize.put a
  if let some a := c.syntaxAddr then
    Serialize.put a
  if let some a := c.exportsAddr then
    Serialize.put a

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
  let kindByte ← getU8
  let some kind := ElabOutputKind.ofU8? kindByte
    | throw s!"ElabClaim.get: invalid output kind {kindByte}"
  let flags ← getU8
  if (flags &&& 0xF0) != 0 then
    throw s!"ElabClaim.get: reserved flag bits set in {flags}"
  let sourceAddr ← Serialize.get
  let outputAddr ← Serialize.get
  let importsAddr ← if (flags &&& FLAG_HAS_IMPORTS) != 0 then some <$> Serialize.get else pure none
  let syntaxAddr ← if (flags &&& FLAG_HAS_SYNTAX) != 0 then some <$> Serialize.get else pure none
  let exportsAddr ← if (flags &&& FLAG_HAS_EXPORTS) != 0 then some <$> Serialize.get else pure none
  return {
    kind
    seedPrelude := (flags &&& FLAG_SEED_PRELUDE) != 0
    sourceAddr
    outputAddr
    importsAddr
    syntaxAddr
    exportsAddr
  }

def ser (c : ElabClaim) : ByteArray := runPut (put c)
def de (bytes : ByteArray) : Except String ElabClaim := runGetExact get bytes

/-- Pure BLAKE3 commitment digest of an `ElabClaim`. -/
def commit (c : ElabClaim) : Address := Address.blake3Pure (ser c)

/-- Emit a Tier-1 Shape-17 `DynamicLinkStatement` (`0xE8 0x0D`) under
    `CodecTag.ixonAddrSingle` (`codec = 2`) passing the 8 `u32` words of
    `c.commit` as public input, matching the 8-word `IxFrontend::verify_*` /
    `IxVM::verify_claim` ABI. -/
def toDynamicLinkStatement (c : ElabClaim) (circuit : Ix.DynamicLink.CircuitRef)
    (bridge? : Option Ix.DynamicLink.BridgeBinding := none) :
    Ix.DynamicLink.DynamicLinkStatement :=
  { circuit
    pubInputs := packAddrU32Words c.commit
    pubOutputs := #[]
    bridge? }

/-- Emit a Tier-1 Shape-17 `DynamicLinkStatement` (`0xE8 0x0D`) under
    `CodecTag.ixonAddrPair` (`codec = 1`) pairing `sourceAddr` (8 `u32` public
    inputs) with `outputAddr` (8 `u32` public outputs). -/
def toPairDynamicLinkStatement (c : ElabClaim) (circuit : Ix.DynamicLink.CircuitRef)
    (bridge? : Option Ix.DynamicLink.BridgeBinding := none) :
    Ix.DynamicLink.DynamicLinkStatement :=
  { circuit
    pubInputs := packAddrU32Words c.sourceAddr
    pubOutputs := packAddrU32Words c.outputAddr
    bridge? }

/-- Project to an `Ix.Claim.eval` claim for parsing (`parseAppAddr ↦ syntaxAddr`). -/
def toParseEvalClaim? (c : ElabClaim) (ctx : ClaimContext) (parseAppAddr : Address)
    (assumptions : Option Address := none) : Option Claim :=
  c.syntaxAddr.map fun stxAddr => .eval ctx parseAppAddr stxAddr assumptions

/-- Project to an `Ix.Claim.eval` claim for elaboration (`elabAppAddr ↦ outputAddr`). -/
def toElabEvalClaim (c : ElabClaim) (ctx : ClaimContext) (elabAppAddr : Address)
    (assumptions : Option Address := none) : Claim :=
  .eval ctx elabAppAddr c.outputAddr assumptions

/-- Project to an `Ix.Claim.checkEnv` claim over `outputAddr`. -/
def toCheckEnvClaim (c : ElabClaim) (ctx : ClaimContext)
    (assumptions : Option Address := none) : Claim :=
  .checkEnv ctx c.outputAddr assumptions

instance : ToString ElabClaim where
  toString c := s!"ElabClaim(kind={repr c.kind}, source={c.sourceAddr}, output={c.outputAddr})"

theorem tag_bytes :
    (runPut (putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM)).data = #[0xE8, 0x0B] := by
  exact rfl

theorem header_bytes :
    (runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                Claim.putScope Claim.VALIDATOR_ERASED_LEAN)).data = #[0xE8, 0x0B, 0x04, 0x03] := by
  exact rfl

theorem ser_minimal_eq_append (c : ElabClaim)
    (hImp : c.importsAddr = none) (hStx : c.syntaxAddr = none) (hExp : c.exportsAddr = none) :
    ser c =
      (⟨#[0xE8, 0x0B, 0x04, 0x03, c.kind.toU8, c.flagsByte]⟩ : ByteArray) ++
        c.sourceAddr.hash ++ c.outputAddr.hash := by
  have hpref :
      runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                 Claim.putScope Claim.VALIDATOR_ERASED_LEAN
                 putU8 c.kind.toU8
                 putU8 c.flagsByte) =
        ⟨#[0xE8, 0x0B, 0x04, 0x03, c.kind.toU8, c.flagsByte]⟩ := by
    apply ByteArray.ext
    rfl
  unfold ser put
  rw [hImp, hStx, hExp]
  have hser :
      runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                 Claim.putScope Claim.VALIDATOR_ERASED_LEAN
                 putU8 c.kind.toU8
                 putU8 c.flagsByte
                 Serialize.put c.sourceAddr
                 Serialize.put c.outputAddr) =
        ((runPut (do putTagN 4 Claim.FLAG_CLAIM VARIANT_ELAB_CLAIM
                     Claim.putScope Claim.VALIDATOR_ERASED_LEAN
                     putU8 c.kind.toU8
                     putU8 c.flagsByte)).append c.sourceAddr.hash).append
          c.outputAddr.hash := rfl
  simpa [hpref] using hser

theorem ser_minimal_size (c : ElabClaim)
    (hImp : c.importsAddr = none) (hStx : c.syntaxAddr = none) (hExp : c.exportsAddr = none)
    (hSrc : c.sourceAddr.hash.size = 32) (hOut : c.outputAddr.hash.size = 32) :
    (ser c).size = 70 := by
  rw [ser_minimal_eq_append c hImp hStx hExp]
  have h6 : (⟨#[0xE8, 0x0B, 0x04, 0x03, c.kind.toU8, c.flagsByte]⟩ : ByteArray).size = 6 := rfl
  simp [ByteArray.size_append, h6, hSrc, hOut]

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
    return (c, ElabClaim.ofStatement srcAddr constAddr)
  | toks =>
    throw s!"elabPropIdStatement: unexpected token sequence ({toks.length} tokens)"

/-- Validate the exact token structure of the `AnthropicFLT` statement fixture
    (`flt_pinned` + `FermatLastTheorem`) and bind its UTF-8 source digest to
    an elaborated target `constAddr` via a canonical `ElabClaim`. -/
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
  return ElabClaim.ofStatement (Address.blake3Pure src.toUTF8) constAddr

end BoundedStatementElab

end Ixon

end
