import Aiur.Generic.Refinement.ObsG
import IxCCAiur.Compression.Oracle.V7.WireBridgeV7G

/-! # Protocol `v7` / `v7-zk` Shrinker Oracle-Gate & Refinement (`Oracle.V7.StarkShrinkV7RefinesG`)

Independent `ObsFnV7` oracle-gate world transformer, hint soundness lift, and verifier refinement
theorems for the Protocol `v7` shrinker entry points (`StarkShrinkV7::verify_root`,
`FixedHopV7::verify_root`, `CompressWrapV7::verify_root`):

1. **Oracle-gate world transformer (`toV7OracleGateProgram`, `toV7OracleGateSource`,
   `toV7OracleGateWorld`) and hint relation (`V7OracleHintRel` / `v7OracleHintRel`):**
   Replaces the three Protocol `v7` keyed `BLAKE2b-512` entry points
   (`TranscriptV7::ch_sample8`, `PcsV7::leaf_hash_at`, `MmcsV7::mmcs_compress`) with genuine
   `Aiur.Generic.Expr F` hint-and-store gates on channels `"oracle:*"`, and lifts any
   hint-consistent `ObsFnV7Hints` execution to `ObsFnV7 s.world G` with a call sublist
   (`obsFnWithHints_v7OracleGateWorld_to_obsFnV7`,
   `obsFnWithHints_v7OracleGateSource_to_obsFnV7`).
2. **Shrinker mirror refinement & non-vacuity:**
   - `V7TraceConsistent`, `V7LogAllDomains`, `SampleBoundV7G`, `fixedActiveOk`,
     `V7ShrinkEntry`, `V7OracleGateWitness`.
   - `v7_shrink_verify_shard_refinesG`, `v7_shrink_verify_batch_refinesG`,
     `v7_shrink_verify_root_refinesG`, `v7_fixed_hop_verify_root_refinesG`,
     `v7_compress_wrap_verify_root_refinesG`, and `v7_shrink_refinesG`.
   - Unconditional gate realizability for every oracle `G` and concrete `v7_shrink_refinesG_nonvacuous`
     witness under `Ix.Cert.V7.ep1Lb4Params` and `V7Header.decode`.

100% independent of `MultiStark/Modules/V7/*` and `MultiStark/V7Program.lean`.
Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace Oracle.V7.StarkShrinkV7RefinesG

open Aiur (SourceValue Constant Heap loadValue projectValue evalNeg evalBinOp
  Environment BinOp EvalError)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Oracle.V7.CompressWrapPureV7G
open Oracle.V7.WireBridgeV7G
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5)
open Cryptix.CertiFRI.P3.V7
open Ix.Cert.V7 (ExtDegree V7Params V7Header ep1Lb4Params zkLeafSaltBytes
  meetsCdhz25Floor validBatchShards)

/-! ## Section 1: Oracle-Gate Expressions, Program/Source/World Transformers, and Hint Relation -/

/-- Dedicated hint channel name for Protocol `v7` oracle-gated function `name`. -/
abbrev v7OracleChannel (name : String) : String := "oracle:" ++ name

/-- Elaborated `Digest64 = [[Field; 8]; 8]` source type. -/
abbrev digest64Ty : Ty := .array (.array .field 8) 8

/-- Oracle-gate body for `TranscriptV7::ch_sample8(zk, roundW, state, ctr)`. -/
def v7ChSample8GateBody (zkName rName sName cName : String) : Expr F :=
  .store (.hint digest64Ty (.tuple [.var zkName, .var rName, .var sName, .var cName])
    (v7OracleChannel "TranscriptV7::ch_sample8"))

/-- Oracle-gate body for `PcsV7::leaf_hash_at(zk, salt, payload)`. -/
def v7LeafHashAtGateBody (zkName saltName payloadName : String) : Expr F :=
  .store (.hint digest64Ty (.tuple [.var zkName, .var saltName, .var payloadName])
    (v7OracleChannel "PcsV7::leaf_hash_at"))

/-- Oracle-gate body for `MmcsV7::mmcs_compress(zk, ap, bp)`. -/
def v7MmcsCompressGateBody (zkName aName bName : String) : Expr F :=
  .store (.hint digest64Ty (.tuple [.var zkName, .var aName, .var bName])
    (v7OracleChannel "MmcsV7::mmcs_compress"))

private def distinctNames (xs : List String) : Bool :=
  xs.length == xs.eraseDups.length

/-- Concrete oracle-gate body dispatcher for the three Protocol `v7` oracle entry points. -/
def v7OracleGateBody (f : Function F) : Option (Expr F) :=
  match f.name, f.params with
  | "TranscriptV7::ch_sample8", [(zk, _), (r, _), (s, _), (c, _)] =>
    if distinctNames [zk, r, s, c] then some (v7ChSample8GateBody zk r s c) else none
  | "PcsV7::leaf_hash_at", [(zk, _), (salt, _), (payload, _)] =>
    if distinctNames [zk, salt, payload] then some (v7LeafHashAtGateBody zk salt payload) else none
  | "MmcsV7::mmcs_compress", [(zk, _), (a, _), (b, _)] =>
    if distinctNames [zk, a, b] then some (v7MmcsCompressGateBody zk a b) else none
  | _, _ => none

/-- Replace bodies of non-generic `v7IsOracle` functions in `p` via `gateBody`. -/
def toV7OracleGateProgramWith (gateBody : Function F → Option (Expr F)) (p : Program F) :
    Program F :=
  { p with
    functions := p.functions.map fun f =>
      if v7IsOracle f.name && f.typeParams.isEmpty then
        match gateBody f with
        | some b => { f with body := b }
        | none => f
      else f }

/-- Replace the three Protocol `v7` oracle functions in `p` with concrete hint-and-store gates. -/
def toV7OracleGateProgram (p : Program F) : Program F :=
  toV7OracleGateProgramWith v7OracleGateBody p

/-- Source-level Protocol `v7` oracle-gate transformer parameterized by `gateBody`. -/
def toV7OracleGateSourceWith (gateBody : Function F → Option (Expr F)) (s : Source F) :
    Source F :=
  { program := toV7OracleGateProgramWith gateBody s.program
    tables := s.tables
    tablesChecked := s.tablesChecked }

/-- Concrete source-level Protocol `v7` oracle-gate transformer. -/
def toV7OracleGateSource (s : Source F) : Source F :=
  toV7OracleGateSourceWith v7OracleGateBody s

/-- World-level Protocol `v7` oracle-gate semantics matching `toV7OracleGateProgramWith` on
`v7IsOracle` calls and reusing `s.program` identically elsewhere. -/
def toV7OracleGateWorldWith (gateBody : Function F → Option (Expr F)) (s : Source F) : World F :=
  sourceWorld s fun name =>
    if v7IsOracle name then
      (toV7OracleGateProgramWith gateBody s.program).sourceFunction? name
    else
      s.program.sourceFunction? name

/-- Concrete world-level Protocol `v7` oracle-gate semantics. -/
def toV7OracleGateWorld (s : Source F) : World F :=
  toV7OracleGateWorldWith v7OracleGateBody s

/-- Well-formedness predicate ensuring `p` declares all three non-generic `v7IsOracle` functions
with distinct parameter names so `toV7OracleGateProgram` replaces each with its gate body. -/
def HasV7OracleGates (p : Program F) : Prop :=
  (∃ f, p.findFunction? "TranscriptV7::ch_sample8" = some f ∧ f.typeParams = [] ∧
    (v7OracleGateBody f).isSome) ∧
  (∃ f, p.findFunction? "PcsV7::leaf_hash_at" = some f ∧ f.typeParams = [] ∧
    (v7OracleGateBody f).isSome) ∧
  (∃ f, p.findFunction? "MmcsV7::mmcs_compress" = some f ∧ f.typeParams = [] ∧
    (v7OracleGateBody f).isSome)

/-- Pointer-free `Constant F` of a little-endian 64-bit word matching `u64ToV7Val`. -/
def u64ConstV7 (w : UInt64) : Constant F :=
  .tuple [
    .field ((w.toUInt8.toNat : Nat) : F),
    .field (((w >>> 8).toUInt8.toNat : Nat) : F),
    .field (((w >>> 16).toUInt8.toNat : Nat) : F),
    .field (((w >>> 24).toUInt8.toNat : Nat) : F),
    .field (((w >>> 32).toUInt8.toNat : Nat) : F),
    .field (((w >>> 40).toUInt8.toNat : Nat) : F),
    .field (((w >>> 48).toUInt8.toNat : Nat) : F),
    .field (((w >>> 56).toUInt8.toNat : Nat) : F)]

/-- Pointer-free `Constant F` of a 64-byte `Digest64` matching `digest64V`. -/
def digest64ConstV7 (d : Digest64) : Constant F :=
  .tuple [u64ConstV7 d.w0, u64ConstV7 d.w1, u64ConstV7 d.w2, u64ConstV7 d.w3,
          u64ConstV7 d.w4, u64ConstV7 d.w5, u64ConstV7 d.w6, u64ConstV7 d.w7]

theorem u64ConstV7_toValue (w : UInt64) :
    ((u64ConstV7 w).toValue : SourceValue F) = u64ToV7Val w := by
  simp [u64ConstV7, u64ToV7Val, Constant.toValue, Aiur.Value.mapAddress]

theorem digest64ConstV7_toValue (d : Digest64) :
    ((digest64ConstV7 d).toValue : SourceValue F) = digest64V d := by
  simp [digest64ConstV7, digest64V, u64ConstV7, u64ToV7Val, Constant.toValue, Aiur.Value.mapAddress]

theorem hasType_digest64ConstV7 (enums : String → Option Aiur.EnumDecl) (d : Digest64) :
    Aiur.Generic.hasType enums digest64Ty.toCore (digest64ConstV7 d) = true := by
  simp [Aiur.Generic.hasType, digest64ConstV7, u64ConstV7, digest64Ty, Ty.toCore,
    Aiur.Value.type, Aiur.Generic.wellFormed]

/-- Heap-aware predicate constraining `.hint` outcomes. -/
abbrev V7HintPred : Type :=
  Heap F → String → SourceValue F → Constant F → Prop

/-- Hint constraint enforcing that the three `"oracle:*V7::*"` channels answer strictly according
to `G : V7ByteOracleFn` on every represented input, leaving all other channels unconstrained. -/
def V7OracleHintRel (G : V7ByteOracleFn) : V7HintPred :=
  fun heap channel key val =>
    match channel with
    | "oracle:TranscriptV7::ch_sample8" =>
      ∀ (zk : Bool) (roundW ctr : UInt64) (state : Digest64)
        (zkV rV sV cV : SourceValue F),
        key = .tuple [zkV, rV, sV, cV] →
        RepV7SqueezeState heap zk roundW state ctr zkV rV sV cV →
        val = digest64ConstV7 (G (v7SqueezeBatchDomain zk, squeezeMsg roundW state ctr))
    | "oracle:PcsV7::leaf_hash_at" =>
      ∀ (zk : Bool) (salt payload : ByteArray) (zkV sp pp : SourceValue F),
        key = .tuple [zkV, sp, pp] →
        zkV = boolV7 zk →
        RepBytesV7 heap salt sp →
        RepBytesV7 heap payload pp →
        v7LeafSaltOk zk salt = true ∧
          ∃ d, v7MerkleLeafG G zk salt payload = some d ∧ val = digest64ConstV7 d
    | "oracle:MmcsV7::mmcs_compress" =>
      ∀ (zk : Bool) (a b : Digest64) (zkV ap bp : SourceValue F),
        key = .tuple [zkV, ap, bp] →
        zkV = boolV7 zk →
        RepDigest64P heap a ap →
        RepDigest64P heap b bp →
        val = digest64ConstV7 (v7MerkleCompressG G zk a b)
    | _ => True

/-- Lower-camel alias matching the v6 naming convention. -/
abbrev v7OracleHintRel (G : V7ByteOracleFn) : V7HintPred := V7OracleHintRel G

/-! ## Section 2: Hint-Constrained Source Evaluation (`ObsFnV7Hints`) and Lift to `ObsFnV7` -/

mutual
  inductive ObsExprV7Hints (world : World F) (accept : V7HintPred) :
      Types → Environment F Nat → Expr F → Heap F → SourceValue F → Heap F →
        List (Call F) → Prop where
    | block {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (body : ObsExprV7Hints world accept types locals expr before result after calls) :
        ObsExprV7Hints world accept types locals (.control (.block label) expr)
          before result after calls
    | blockExit {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (body : ObsExitV7Hints world accept types locals expr before (.block label)
          result after calls) :
        ObsExprV7Hints world accept types locals (.control (.block label) expr)
          before result after calls
    | literal {types : Types} {locals : Environment F Nat} {value : F} {heap : Heap F} :
        ObsExprV7Hints world accept types locals (.literal value) heap (.field value) heap []
    | var {types : Types} {locals : Environment F Nat} {name : String} {value : SourceValue F}
        {heap : Heap F}
        (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ObsExprV7Hints world accept types locals (.var name) heap value heap []
    | global {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExprV7Hints world accept [] [] body before result after calls) :
        ObsExprV7Hints world accept types locals (.global name (some type))
          before result after calls
    | tuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls) :
        ObsExprV7Hints world accept types locals (.tuple exprs) before (.tuple values) after calls
    | array {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls) :
        ObsExprV7Hints world accept types locals (.array exprs) before (.tuple values) after calls
    | «repeat» {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {before after : Heap F} {input : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls) :
        ObsExprV7Hints world accept types locals (.repeat expr length)
          before (.tuple (List.replicate length input)) after calls
    | index {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls)
        (projected : projectValue input index = .ok result) :
        ObsExprV7Hints world accept types locals (.index expr index) before result after calls
    | slice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {before after : Heap F} {input result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls)
        (sliced : sliceValue input start stop = .ok result) :
        ObsExprV7Hints world accept types locals (.slice expr start stop) before result after calls
    | builtin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls)
        (applied : Builtin.rec (motive := fun _ => Prop)
          (fun t => (Builtin.ascribe t).apply values = .ok result)
          (fun l => (Builtin.debug l).apply values = .ok result)
          (fun a => (Builtin.assertEq a).apply values = .ok result)
          (Builtin.ptrEqEval after values result)
          operation) :
        ObsExprV7Hints world accept types locals (.builtin operation exprs)
          before result after calls
    | update {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls)
        (updated : Update.value types paths values = .ok result) :
        ObsExprV7Hints world accept types locals (.update paths exprs) before result after calls
    | record {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)}
        {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls) :
        ObsExprV7Hints world accept types locals (.record head exprs) before
          (.construct (constructorName types head.type) structConstructor
            (head.order values (.tuple []))) after calls
    | member {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {before after : Heap F} {input result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls)
        (projected : memberValue types field input = .ok result) :
        ObsExprV7Hints world accept types locals (.member expr field) before result after calls
    | construct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls) :
        ObsExprV7Hints world accept types locals (.construct name args ctor exprs) before
          (.construct (instanceName types name args) ctor values) after calls
    | constructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)}
        {before after : Heap F} {values : List (SourceValue F)} {calls : List (Call F)}
        (items : ObsArgsV7Hints world accept types locals exprs before values after calls) :
        ObsExprV7Hints world accept types locals (.constructAs params t ctor exprs) before
          (.construct (constructorName types t) ctor values) after calls
    | project {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {before after : Heap F} {input result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls)
        (projected : projectValue input index = .ok result) :
        ObsExprV7Hints world accept types locals (.project expr index) before result after calls
    | letValue {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input middle calls₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExprV7Hints world accept types (bindings ++ locals) rest
          middle result after calls₂) :
        ObsExprV7Hints world accept types locals (.letValue pattern expr rest)
          before result after (calls₁ ++ calls₂)
    | store {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before middle : Heap F} {input : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input middle calls) :
        ObsExprV7Hints world accept types locals (.store expr)
          before (.ptr input.type middle.length) (middle ++ [input]) calls
    | load {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F} {calls : List (Call F)}
        (pointer : ObsExprV7Hints world accept types locals expr before input after calls)
        (loaded : loadValue after input = .ok result) :
        ObsExprV7Hints world accept types locals (.load expr) before result after calls
    | hint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {before after : Heap F} {input : SourceValue F} {calls : List (Call F)}
        (key : ObsExprV7Hints world accept types locals expr before input after calls)
        {value : Constant F} (typed : world.typed (t.subst types).toCore value = true)
        (ok : accept after channel input value) :
        ObsExprV7Hints world accept types locals (.hint t expr channel)
          before value.toValue after calls
    | neg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {before after : Heap F} {input result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input after calls)
        (operation : evalNeg input = .ok result) :
        ObsExprV7Hints world accept types locals (.neg expr) before result after calls
    | binary {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {before middle after : Heap F} {x y result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (left : ObsExprV7Hints world accept types locals lhs before x middle calls₁)
        (right : ObsExprV7Hints world accept types locals rhs middle y after calls₂)
        (operation : evalBinOp op x y = .ok result) :
        ObsExprV7Hints world accept types locals (.binary op lhs rhs)
          before result after (calls₁ ++ calls₂)
    | call {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)}
        {before middle after : Heap F} {values : List (SourceValue F)} {result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (arguments : ObsArgsV7Hints world accept types locals args before values middle calls₁)
        (callee : ObsFnV7Hints world accept (instanceName types name typeArgs)
          values middle result after calls₂) :
        ObsExprV7Hints world accept types locals (.call name typeArgs args) before result after
          (calls₁ ++ ⟨instanceName types name typeArgs, values, middle⟩ :: calls₂)
    | matchValue {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input middle calls₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExprV7Hints world accept types (bindings ++ locals) body
          middle result after calls₂) :
        ObsExprV7Hints world accept types locals (.matchValue expr arms)
          before result after (calls₁ ++ calls₂)

  inductive ObsArgsV7Hints (world : World F) (accept : V7HintPred) :
      Types → Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F →
        List (Call F) → Prop where
    | nil {types : Types} {locals : Environment F Nat} {heap : Heap F} :
        ObsArgsV7Hints world accept types locals [] heap [] heap []
    | cons {types : Types} {locals : Environment F Nat} {expr : Expr F} {exprs : List (Expr F)}
        {before middle after : Heap F} {value : SourceValue F} {values : List (SourceValue F)}
        {calls₁ calls₂ : List (Call F)}
        (head : ObsExprV7Hints world accept types locals expr before value middle calls₁)
        (tail : ObsArgsV7Hints world accept types locals exprs middle values after calls₂) :
        ObsArgsV7Hints world accept types locals (expr :: exprs)
          before (value :: values) after (calls₁ ++ calls₂)

  inductive ObsFnV7Hints (world : World F) (accept : V7HintPred) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
        List (Call F) → Prop where
    | intro {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExprV7Hints world accept types locals expr before result after calls) :
        ObsFnV7Hints world accept name args before result after calls
    | returned {name : String} {args : List (SourceValue F)} {types : Types}
        {locals : Environment F Nat} {expr : Expr F} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ObsExitV7Hints world accept types locals expr before .function
          result after calls) :
        ObsFnV7Hints world accept name args before result after calls

  inductive ObsExitV7Hints (world : World F) (accept : V7HintPred) :
      Types → Environment F Nat → Expr F → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → Prop where
    | exit {types : Types} {locals : Environment F Nat} {expr : Expr F} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before result after calls) :
        ObsExitV7Hints world accept types locals (.control (.exit target) expr)
          before target result after calls
    | exitPayload {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {outer target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.control (.exit outer) expr)
          before target result after calls
    | fromBlock {types : Types} {locals : Environment F Nat} {label : String} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (different : target ≠ .block label)
        (body : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.control (.block label) expr)
          before target result after calls
    | fromGlobal {types : Types} {locals : Environment F Nat} {name : String} {type : Ty}
        {pattern : Pattern F} {body : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ObsExitV7Hints world accept [] [] body before target result after calls) :
        ObsExitV7Hints world accept types locals (.global name (some type))
          before target result after calls
    | fromTuple {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.tuple exprs) before target result after calls
    | fromArray {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.array exprs) before target result after calls
    | fromRepeat {types : Types} {locals : Environment F Nat} {expr : Expr F} {length : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.repeat expr length)
          before target result after calls
    | fromIndex {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.index expr index) before target result after calls
    | fromSlice {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {start : Nat} {stop : Option Nat} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.slice expr start stop)
          before target result after calls
    | fromBuiltin {types : Types} {locals : Environment F Nat} {operation : Builtin}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.builtin operation exprs)
          before target result after calls
    | fromUpdate {types : Types} {locals : Environment F Nat} {paths : List UpdatePath}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.update paths exprs)
          before target result after calls
    | fromRecord {types : Types} {locals : Environment F Nat} {head : RecordHead}
        {exprs : List (Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.record head exprs)
          before target result after calls
    | fromMember {types : Types} {locals : Environment F Nat} {expr : Expr F} {field : FieldRef}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.member expr field)
          before target result after calls
    | fromConstruct {types : Types} {locals : Environment F Nat} {name : String}
        {args : Option (List Ty)} {ctor : String} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.construct name args ctor exprs)
          before target result after calls
    | fromConstructAs {types : Types} {locals : Environment F Nat} {params : List String}
        {t : Ty} {ctor : String} {exprs : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (items : ObsArgsExitV7Hints world accept types locals exprs before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.constructAs params t ctor exprs)
          before target result after calls
    | fromProject {types : Types} {locals : Environment F Nat} {expr : Expr F} {index : Nat}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.project expr index)
          before target result after calls
    | fromLetValue {types : Types} {locals : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.letValue pattern expr rest)
          before target result after calls
    | letBody {types : Types} {locals bindings : Environment F Nat} {pattern : Pattern F}
        {expr rest : Expr F} {target : ExitTarget} {before middle after : Heap F}
        {input result : SourceValue F} {calls₁ calls₂ : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input middle calls₁)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ObsExitV7Hints world accept types (bindings ++ locals) rest middle target
          result after calls₂) :
        ObsExitV7Hints world accept types locals (.letValue pattern expr rest)
          before target result after (calls₁ ++ calls₂)
    | fromStore {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.store expr) before target result after calls
    | fromLoad {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.load expr) before target result after calls
    | fromHint {types : Types} {locals : Environment F Nat} {t : Ty} {expr : Expr F}
        {channel : String} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (key : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.hint t expr channel)
          before target result after calls
    | fromNeg {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.neg expr) before target result after calls
    | binaryLeft {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (left : ObsExitV7Hints world accept types locals lhs before target result after calls) :
        ObsExitV7Hints world accept types locals (.binary op lhs rhs)
          before target result after calls
    | binaryRight {types : Types} {locals : Environment F Nat} {op : BinOp} {lhs rhs : Expr F}
        {target : ExitTarget} {before middle after : Heap F} {x result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (left : ObsExprV7Hints world accept types locals lhs before x middle calls₁)
        (right : ObsExitV7Hints world accept types locals rhs middle target result after calls₂) :
        ObsExitV7Hints world accept types locals (.binary op lhs rhs)
          before target result after (calls₁ ++ calls₂)
    | fromCall {types : Types} {locals : Environment F Nat} {name : String}
        {typeArgs : Option (List Ty)} {args : List (Expr F)} {target : ExitTarget}
        {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
        (arguments : ObsArgsExitV7Hints world accept types locals args before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.call name typeArgs args)
          before target result after calls
    | fromMatchValue {types : Types} {locals : Environment F Nat} {expr : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsExitV7Hints world accept types locals (.matchValue expr arms)
          before target result after calls
    | matchBody {types : Types} {locals bindings : Environment F Nat} {expr body : Expr F}
        {arms : List (Pattern F × Expr F)} {target : ExitTarget}
        {before middle after : Heap F} {input result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (value : ObsExprV7Hints world accept types locals expr before input middle calls₁)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ObsExitV7Hints world accept types (bindings ++ locals) body middle target
          result after calls₂) :
        ObsExitV7Hints world accept types locals (.matchValue expr arms)
          before target result after (calls₁ ++ calls₂)

  inductive ObsArgsExitV7Hints (world : World F) (accept : V7HintPred) :
      Types → Environment F Nat → List (Expr F) → Heap F → ExitTarget → SourceValue F → Heap F →
        List (Call F) → Prop where
    | head {types : Types} {locals : Environment F Nat} {expr : Expr F} {exprs : List (Expr F)}
        {target : ExitTarget} {before after : Heap F} {result : SourceValue F}
        {calls : List (Call F)}
        (value : ObsExitV7Hints world accept types locals expr before target
          result after calls) :
        ObsArgsExitV7Hints world accept types locals (expr :: exprs)
          before target result after calls
    | tail {types : Types} {locals : Environment F Nat} {expr : Expr F} {exprs : List (Expr F)}
        {target : ExitTarget} {before middle after : Heap F} {value result : SourceValue F}
        {calls₁ calls₂ : List (Call F)}
        (head : ObsExprV7Hints world accept types locals expr before value middle calls₁)
        (rest : ObsArgsExitV7Hints world accept types locals exprs middle target
          result after calls₂) :
        ObsArgsExitV7Hints world accept types locals (expr :: exprs)
          before target result after (calls₁ ++ calls₂)
end

private theorem obsExitV7Hints_no_control {world : World F} {accept : V7HintPred}
    {types : Types} {locals : Environment F Nat} {expr : Expr F} {target : ExitTarget}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsExitV7Hints world accept types locals expr before target result after calls) :
    ControlLower.hasControl expr = false → False := by
  induction ev using ObsExitV7Hints.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ es _ _ _ _ _ _ =>
      (∀ e ∈ es, ControlLower.hasControl e = false) → False) with
  | exit | exitPayload | fromBlock => simp [ControlLower.hasControl]
  | fromGlobal _ interp _ ih => intro _; exact ih (Consts.toExpr_closed _ interp).noControl
  | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih | fromTuple _ ih | fromArray _ ih
  | fromConstruct _ ih | fromConstructAs _ ih | fromCall _ ih =>
    intro h; apply ih; simpa [ControlLower.hasControl, List.any_eq_false] using h
  | fromMember _ ih | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih | fromProject _ ih
  | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih =>
    simpa only [ControlLower.hasControl] using ih
  | fromLetValue _ ih | binaryLeft _ ih | fromMatchValue _ ih =>
    intro h; simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h; exact ih h.1
  | letBody _ _ _ _ ih | binaryRight _ _ _ ih =>
    intro h; simp only [ControlLower.hasControl, Bool.or_eq_false_iff] at h; exact ih h.2
  | matchBody _ sel _ _ ih =>
    intro h
    obtain ⟨pat, hmem⟩ := selected_member sel
    simp only [ControlLower.hasControl, Bool.or_eq_false_iff,
      List.any_map, List.any_eq_false, Function.comp_def, id_eq] at h
    exact ih (by simpa using h.2 _ hmem)
  | head _ ih => rename_i h; exact ih (h _ List.mem_cons_self)
  | tail _ _ _ ih => rename_i h; exact ih (fun e he => h e (List.mem_cons_of_mem _ he))
  | _ => trivial

/-- Lift `ObsFnV7Hints` in `w₁` to `ObsFnV7 w₂ G` given agreement on typing, constants, constant
depth, non-oracle preparation, and soundness of oracle-gate bodies. -/
theorem obsFnWithHints_to_obsFnG_v7 {w₁ w₂ : World F} {accept : V7HintPred} {G : V7ByteOracleFn}
    (htyped : ∀ t c, w₁.typed t c = w₂.typed t c)
    (hconst : ∀ n t, w₁.constant n t = w₂.constant n t)
    (hdepth : w₁.constDepth = w₂.constDepth)
    (hprep : ∀ n args, v7IsOracle n = false → w₁.prepare n args = w₂.prepare n args)
    (horacle : ∀ n args b r a cs, v7IsOracle n = true →
      ObsFnV7Hints w₁ accept n args b r a cs → ∃ log, V7OracleRel G n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnV7Hints w₁ accept name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV7 w₂ G name args before result after calls' log := by
  have hconstFun : w₁.constant = w₂.constant := funext fun n => funext fun t => hconst n t
  have hmatch : ∀ types heap pat v,
      w₁.matchPattern types heap pat v = w₂.matchPattern types heap pat v := by
    intro types heap pat v
    simp only [World.matchPattern, hconstFun, hdepth]
  have hsel : ∀ types heap v arms,
      selectArm w₁ types heap v arms = selectArm w₂ types heap v arms := by
    intro types heap v arms
    induction arms with
    | nil => rfl
    | cons arm rest ih => simp only [SourceSemantics.selectArm, hmatch, ih]
  induction h using ObsFnV7Hints.rec
    (motive_1 := fun ts ls e b r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExprG w₂ v7IsOracle (V7OracleRel G) ts ls e b r a cs' lg)
    (motive_2 := fun ts ls es b vs a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsG w₂ v7IsOracle (V7OracleRel G) ts ls es b vs a cs' lg)
    (motive_4 := fun ts ls e b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsExitG w₂ v7IsOracle (V7OracleRel G) ts ls e b tgt r a cs' lg)
    (motive_5 := fun ts ls es b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧ ObsArgsExitG w₂ v7IsOracle (V7OracleRel G) ts ls es b tgt r a cs' lg) with
  | block _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .block d⟩
  | blockExit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .blockExit d⟩
  | literal => exact ⟨[], [], .slnil, .literal⟩
  | var lookup => exact ⟨[], [], .slnil, .var lookup⟩
  | global lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .global ((hconst _ _).symm.trans lookup) interp d⟩
  | tuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .tuple d⟩
  | array _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .array d⟩
  | «repeat» _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .«repeat» d⟩
  | index _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .index d p⟩
  | slice _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .slice d p⟩
  | builtin _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .builtin d p⟩
  | update _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .update d p⟩
  | record _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .record d⟩
  | member _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .member d p⟩
  | construct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .construct d⟩
  | constructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .constructAs d⟩
  | project _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .project d p⟩
  | letValue _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letValue d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | store _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .store d⟩
  | load _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .load d p⟩
  | hint _ typed _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .hint d ((htyped _ _).symm.trans typed)⟩
  | neg _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .neg d p⟩
  | binary _ _ p ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binary d₁ d₂ p⟩
  | call _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append (s₂.cons_cons _), .call d₁ d₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchValue d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | nil => exact ⟨[], [], .slnil, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .cons d₁ d₂⟩
  | @intro n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : v7IsOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .intro ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ _ ho (.intro prepared body)
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | @returned n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : v7IsOracle n with
    | false =>
      obtain ⟨c, l, hs, d⟩ := ih
      exact ⟨c, l, hs, .returned ho ((hprep n as ho).symm.trans prepared) d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ _ ho (.returned prepared body)
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | exit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exit d⟩
  | exitPayload _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exitPayload d⟩
  | fromBlock diff _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBlock diff d⟩
  | fromGlobal lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih
    exact ⟨c, l, hs, .fromGlobal ((hconst _ _).symm.trans lookup) interp d⟩
  | fromTuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromTuple d⟩
  | fromArray _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromArray d⟩
  | fromRepeat _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRepeat d⟩
  | fromIndex _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromIndex d⟩
  | fromSlice _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromSlice d⟩
  | fromBuiltin _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBuiltin d⟩
  | fromUpdate _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromUpdate d⟩
  | fromRecord _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRecord d⟩
  | fromMember _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMember d⟩
  | fromConstruct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstruct d⟩
  | fromConstructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstructAs d⟩
  | fromProject _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromProject d⟩
  | fromLetValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLetValue d⟩
  | letBody _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letBody d₁ ((hmatch _ _ _ _).symm.trans matched) d₂⟩
  | fromStore _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromStore d⟩
  | fromLoad _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLoad d⟩
  | fromHint _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromHint d⟩
  | fromNeg _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromNeg d⟩
  | binaryLeft _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .binaryLeft d⟩
  | binaryRight _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binaryRight d₁ d₂⟩
  | fromCall _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromCall d⟩
  | fromMatchValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMatchValue d⟩
  | matchBody _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchBody d₁ ((hsel _ _ _ _).symm.trans selected) d₂⟩
  | head _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .head d⟩
  | tail _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .tail d₁ d₂⟩

private theorem findFunction_toV7OracleGateProgramWith (gateBody : Function F → Option (Expr F))
    (p : Program F) (name : String) :
    (toV7OracleGateProgramWith gateBody p).findFunction? name =
      (p.findFunction? name).map fun f =>
        if v7IsOracle f.name && f.typeParams.isEmpty then
          match gateBody f with
          | some b => { f with body := b }
          | none => f
        else f := by
  unfold toV7OracleGateProgramWith Program.findFunction?
  dsimp only
  induction p.functions with
  | nil => rfl
  | cons f fs ih =>
    have hname : (if v7IsOracle f.name && f.typeParams.isEmpty then
        match gateBody f with | some b => { f with body := b } | none => f
        else f).name = f.name := by
      split
      · split <;> rfl
      · rfl
    rw [List.map_cons, List.find?_cons, hname, List.find?_cons]
    by_cases h : (f.name == name) = true
    · simp only [h, Option.map_some]
    · have hf : (f.name == name) = false := Bool.eq_false_iff.mpr h
      simp only [hf]
      exact ih

private theorem sourceFunction_toV7OracleGateProgramWith_nonOracle
    (gateBody : Function F → Option (Expr F)) (p : Program F) {name : String}
    (hcanon : ∀ k, Instance.ofSymbol name = .ok k → v7IsOracle k.name = false) :
    (toV7OracleGateProgramWith gateBody p).sourceFunction? name = p.sourceFunction? name := by
  unfold Program.sourceFunction?
  cases hof : Instance.ofSymbol name with
  | error _ => rfl
  | ok k =>
    have hno := hcanon k hof
    simp only [Except.toOption, bind, Option.bind, findFunction_toV7OracleGateProgramWith]
    cases hff : p.findFunction? k.name with
    | none => rfl
    | some f =>
      have hfn : f.name = k.name :=
        beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == k.name) hff)
      simp only [Option.map_some, hfn, hno, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem eraseDups_length_le_len {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  have haux : ∀ n (ys : List α), ys.length ≤ n → ys.eraseDups.length ≤ ys.length := by
    intro n
    induction n with
    | zero =>
      intro ys h
      cases ys with
      | nil => simp
      | cons _ _ => simp at h
    | succ n ih =>
      intro ys h
      cases ys with
      | nil => simp
      | cons a bs =>
        rw [List.eraseDups_cons, List.length_cons, List.length_cons]
        have hflen : (bs.filter (fun b => !(b == a))).length ≤ bs.length := List.length_filter_le _ _
        have hsub := ih (bs.filter (fun b => !(b == a))) (by simp at h; omega)
        omega
  exact haux xs.length xs (Nat.le_refl _)

private theorem distinctNames_head_not_mem {a : String} {bs : List String}
    (h : distinctNames (a :: bs) = true) : a ∉ bs := by
  intro hmem
  unfold distinctNames at h
  have heq : (a :: bs).length = (a :: bs).eraseDups.length := beq_iff_eq.mp h
  rw [List.eraseDups_cons, List.length_cons, List.length_cons] at heq
  have hlt : ∀ {ys : List String}, a ∈ ys →
      (ys.filter (fun b => !(b == a))).length < ys.length := by
    intro ys hm
    induction ys with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.mem_cons] at hm
      simp only [List.filter_cons, List.length_cons]
      by_cases hxa : x = a
      · subst hxa
        simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have := List.length_filter_le (fun b => !(b == x)) xs
        omega
      · rcases hm with hax | hm
        · exact absurd hax.symm hxa
        · have hsub := ih hm
          by_cases hcond : (!(x == a)) = true
          · simp only [hcond, ↓reduceIte, List.length_cons]; omega
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; omega
  have hlt' := hlt hmem
  have hle := eraseDups_length_le_len (bs.filter (fun b => !(b == a)))
  omega

private theorem distinctNames_tail {a : String} {bs : List String}
    (h : distinctNames (a :: bs) = true) : distinctNames bs = true := by
  have hnm := distinctNames_head_not_mem h
  unfold distinctNames at h ⊢
  have heq : (a :: bs).length = (a :: bs).eraseDups.length := beq_iff_eq.mp h
  rw [List.eraseDups_cons, List.length_cons, List.length_cons] at heq
  have hfilt : bs.filter (fun b => !(b == a)) = bs := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun hxa => hnm (hxa ▸ hx)
  rw [hfilt] at heq
  exact beq_iff_eq.mpr (by omega)

private theorem distinctNames_pair_ne {a b : String} (h : distinctNames [a, b] = true) :
    a ≠ b := fun heq => distinctNames_head_not_mem h (by simp [heq])

private theorem distinctNames_triple {a b c : String} (h : distinctNames [a, b, c] = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨fun heq => distinctNames_head_not_mem h (by simp [heq]),
   fun heq => distinctNames_head_not_mem h (by simp [heq]),
   distinctNames_pair_ne (distinctNames_tail h)⟩

private theorem distinctNames_quad {a b c d : String} (h : distinctNames [a, b, c, d] = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨hbc, hbd, hcd⟩ := distinctNames_triple (distinctNames_tail h)
  exact ⟨fun heq => distinctNames_head_not_mem h (by simp [heq]),
         fun heq => distinctNames_head_not_mem h (by simp [heq]),
         fun heq => distinctNames_head_not_mem h (by simp [heq]),
         hbc, hbd, hcd⟩

private theorem loadValue_snoc_v7 (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  simp [loadValue]

private theorem v7OracleGate_fn_sound {s : Source F} {w : World F} {G : V7ByteOracleFn}
    (hgates : HasV7OracleGates s.program)
    (hprepO : ∀ n args, v7IsOracle n = true →
      w.prepare n args = (toV7OracleGateWorld s).prepare n args)
    {n : String} {args : List (SourceValue F)} {b a : Heap F} {r : SourceValue F}
    {cs : List (Call F)} (ho : v7IsOracle n = true)
    (h : ObsFnV7Hints w (V7OracleHintRel G) n args b r a cs) :
    ∃ log, V7OracleRel G n args b r a log := by
  have extractBody : ∀ (ts : Types) (ls : Environment F Nat) (body : Expr F),
      w.prepare n args = .ok (ts, ls, body) →
      ∃ f bExpr, s.program.findFunction? n = some f ∧
        f.typeParams = [] ∧
        v7OracleGateBody f = some bExpr ∧
        ts = [] ∧ ls = (f.params.map Prod.fst).zip args ∧ body = bExpr ∧
        args.length = f.params.length := by
    intro ts ls body hprep
    rw [hprepO n args ho] at hprep
    simp only [toV7OracleGateWorld, toV7OracleGateWorldWith, sourceWorld, ho, ↓reduceIte] at hprep
    have hof : Instance.ofSymbol n = .ok ⟨n, []⟩ := by
      have hp : n.toList.head? ≠ some '$' := by
        simp only [v7IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
        rcases ho with (rfl | rfl) | rfl <;> decide
      simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨n, []⟩ (fun _ => hp)
    have hfind : ∃ f, s.program.findFunction? n = some f ∧ f.typeParams = [] ∧
        (v7OracleGateBody f).isSome := by
      simp only [v7IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
      rcases ho with (rfl | rfl) | rfl
      · exact hgates.1
      · exact hgates.2.1
      · exact hgates.2.2
    obtain ⟨f, hff, htp, hsome⟩ := hfind
    cases hgb : v7OracleGateBody f with
    | none => simp [hgb] at hsome
    | some bExpr =>
      have hfn : f.name = n :=
        beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == n) hff)
      have hsf : (toV7OracleGateProgramWith v7OracleGateBody s.program).sourceFunction? n =
          some { types := [], params := f.params.map fun (pn, t) => (pn, (t.subst []).toCore),
                 body := bExpr } := by
        rw [Program.sourceFunction?, hof]
        simp only [Except.toOption, bind, Option.bind, Except.bind,
          findFunction_toV7OracleGateProgramWith, hff, Option.map_some, hfn, ho, htp,
          List.isEmpty_nil, Bool.and_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hgb, arguments, List.length_nil, pure, Except.pure, List.zip_nil_right]
      rw [hsf] at hprep
      simp only [SourceFunction.prepare] at hprep
      split at hprep
      · next hty =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        have hlenEq : args.length = f.params.length := by
          have hl := congrArg List.length hty.1
          simp only [List.length_map] at hl
          exact hl.symm
        exact ⟨f, bExpr, hff, htp, hgb, rfl,
          by simp only [List.map_map, Function.comp_def], rfl, hlenEq⟩
      · cases hprep
  have hasControl_gate : ∀ f bExpr, v7OracleGateBody f = some bExpr →
      ControlLower.hasControl bExpr = false := by
    intro f bExpr hgb
    unfold v7OracleGateBody at hgb
    split at hgb <;> try split at hgb
    all_goals cases hgb
    all_goals simp [v7ChSample8GateBody, v7LeafHashAtGateBody,
      v7MmcsCompressGateBody, ControlLower.hasControl]
  cases h with
  | returned hprep evx =>
    obtain ⟨f, bExpr, _, _, hgb, _, _, hbody, _⟩ := extractBody _ _ _ hprep
    exact (obsExitV7Hints_no_control evx (hbody ▸ hasControl_gate f bExpr hgb)).elim
  | intro hprep evb =>
    obtain ⟨f, bExpr, hff, _, hgb, rfl, rfl, rfl, hlenArgs⟩ := extractBody _ _ _ hprep
    have hfn : f.name = n :=
      beq_iff_eq.mp (List.find?_some (p := fun g : Function F => g.name == n) hff)
    simp only [v7IsOracle, Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with (rfl | rfl) | rfl
    · -- TranscriptV7::ch_sample8
      unfold v7OracleGateBody at hgb
      rw [hfn] at hgb
      rcases hp : f.params with _ | ⟨⟨zkN, _⟩, _ | ⟨⟨rN, _⟩, _ | ⟨⟨sN, _⟩, _ | ⟨⟨cN, _⟩, _ | _⟩⟩⟩⟩ <;>
        simp [hp] at hgb
      obtain ⟨hdist, rfl⟩ := hgb
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := distinctNames_quad hdist
      rcases args with _ | ⟨zkV, _ | ⟨rV, _ | ⟨sV, _ | ⟨cV, _ | _⟩⟩⟩⟩ <;>
        simp [hp] at hlenArgs
      cases evb with | store evh =>
      cases evh with | hint evk _ hok =>
      cases evk with | tuple evargs =>
      cases evargs with | cons ev0 rest1 =>
      cases rest1 with | cons ev1 rest2 =>
      cases rest2 with | cons ev2 rest3 =>
      cases rest3 with | cons ev3 rest4 =>
      cases rest4 with | nil =>
      cases ev0 with | var l0 =>
      cases ev1 with | var l1 =>
      cases ev2 with | var l2 =>
      cases ev3 with | var l3 =>
      have h1_0 : [(zkN, zkV), (rN, rV), (sN, sV), (cN, cV)].find? (·.1 == zkN) = some (zkN, zkV) := by
        simp
      have h1_1 : [(zkN, zkV), (rN, rV), (sN, sV), (cN, cV)].find? (·.1 == rN) = some (rN, rV) := by
        simp [beq_eq_false_iff_ne.mpr h01]
      have h1_2 : [(zkN, zkV), (rN, rV), (sN, sV), (cN, cV)].find? (·.1 == sN) = some (sN, sV) := by
        simp [beq_eq_false_iff_ne.mpr h02, beq_eq_false_iff_ne.mpr h12]
      have h1_3 : [(zkN, zkV), (rN, rV), (sN, sV), (cN, cV)].find? (·.1 == cN) = some (cN, cV) := by
        simp [beq_eq_false_iff_ne.mpr h03, beq_eq_false_iff_ne.mpr h13,
          beq_eq_false_iff_ne.mpr h23]
      rw [hp] at l0 l1 l2 l3
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at l0 l1 l2 l3
      rw [h1_0] at l0; rw [h1_1] at l1; rw [h1_2] at l2; rw [h1_3] at l3
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at l0 l1 l2 l3
      subst l0 l1 l2 l3
      classical
      by_cases hex : ∃ zk roundW ctr state,
          RepV7SqueezeState b zk roundW state ctr zkV rV sV cV
      · obtain ⟨zk₀, r₀, c₀, s₀, hst₀⟩ := hex
        let k : V7KeyedInput := (v7SqueezeBatchDomain zk₀, squeezeMsg r₀ s₀ c₀)
        have hval := hok zk₀ r₀ c₀ s₀ zkV rV sV cV rfl hst₀
        have hq : IsV7BatchQuery k := by
          cases zk₀
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
        refine ⟨[(k, G k)], Heap.Extends.snoc b _, traceConsistent_singleton G k,
          allV7BatchQueries_singleton hq, Nat.le_refl 1, ?_⟩
        intro zk' r' c' s' zkV' rV' sV' cV' hargs hst'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
        have hzkEq : zk' = zk₀ := boolV7_inj (hst'.1.symm.trans hst₀.1)
        have hrEq : r' = r₀ := u64ToV7Val_inj (hst'.2.1.symm.trans hst₀.2.1)
        have hsEq : s' = s₀ := repDigest64P_inj hst'.2.2.1 hst₀.2.2.1
        have hcEq : c' = c₀ := u64ToV7Val_inj (hst'.2.2.2.symm.trans hst₀.2.2.2)
        subst hzkEq hrEq hsEq hcEq
        rw [hval, digest64ConstV7_toValue]
        exact ⟨loadValue_snoc_v7 b (digest64V (G k)), rfl⟩
      · refine ⟨[], Heap.Extends.snoc b _, traceConsistent_nil G, allV7BatchQueries_nil,
          Nat.zero_le 1, ?_⟩
        intro zk' r' c' s' zkV' rV' sV' cV' hargs hst'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hargs
        exact absurd ⟨zk', r', c', s', hst'⟩ hex
    · -- PcsV7::leaf_hash_at
      unfold v7OracleGateBody at hgb
      rw [hfn] at hgb
      rcases hp : f.params with _ | ⟨⟨zkN, _⟩, _ | ⟨⟨saltN, _⟩, _ | ⟨⟨payN, _⟩, _ | _⟩⟩⟩ <;>
        simp [hp] at hgb
      obtain ⟨hdist, rfl⟩ := hgb
      obtain ⟨h01, h02, h12⟩ := distinctNames_triple hdist
      rcases args with _ | ⟨zkV, _ | ⟨sp, _ | ⟨pp, _ | _⟩⟩⟩ <;>
        simp [hp] at hlenArgs
      cases evb with | store evh =>
      cases evh with | hint evk _ hok =>
      cases evk with | tuple evargs =>
      cases evargs with | cons ev0 rest1 =>
      cases rest1 with | cons ev1 rest2 =>
      cases rest2 with | cons ev2 rest3 =>
      cases rest3 with | nil =>
      cases ev0 with | var l0 =>
      cases ev1 with | var l1 =>
      cases ev2 with | var l2 =>
      have h1_0 : [(zkN, zkV), (saltN, sp), (payN, pp)].find? (·.1 == zkN) = some (zkN, zkV) := by
        simp
      have h1_1 : [(zkN, zkV), (saltN, sp), (payN, pp)].find? (·.1 == saltN) = some (saltN, sp) := by
        simp [beq_eq_false_iff_ne.mpr h01]
      have h1_2 : [(zkN, zkV), (saltN, sp), (payN, pp)].find? (·.1 == payN) = some (payN, pp) := by
        simp [beq_eq_false_iff_ne.mpr h02, beq_eq_false_iff_ne.mpr h12]
      rw [hp] at l0 l1 l2
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at l0 l1 l2
      rw [h1_0] at l0; rw [h1_1] at l1; rw [h1_2] at l2
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at l0 l1 l2
      subst l0 l1 l2
      classical
      by_cases hex : ∃ zk salt payload,
          zkV = boolV7 zk ∧ RepBytesV7 b salt sp ∧ RepBytesV7 b payload pp
      · obtain ⟨zk₀, salt₀, pay₀, hzk₀, hs₀, hp₀⟩ := hex
        obtain ⟨hsaltOk, d₀, hleaf₀, hval₀⟩ := hok zk₀ salt₀ pay₀ zkV sp pp rfl hzk₀ hs₀ hp₀
        have ht := v7MerkleLeafGWithLog_tracksV7 G zk₀ salt₀ pay₀
        have hlen : (v7MerkleLeafGWithLog G zk₀ salt₀ pay₀).2.length ≤ 1 := by
          unfold v7MerkleLeafGWithLog
          split <;> simp [logMap, v7QueryWithLog]
        refine ⟨(v7MerkleLeafGWithLog G zk₀ salt₀ pay₀).2, Heap.Extends.snoc b _,
          ht.consistent, ht.allBatch, hlen, ?_⟩
        intro zk' salt' pay' zkV' sp' pp' hargs hzk' hs' hp'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        have hzkEq : zk' = zk₀ := boolV7_inj (hzk'.symm.trans hzk₀)
        have hsEq : salt' = salt₀ := repBytesV7_inj hs' hs₀
        have hpEq : pay' = pay₀ := repBytesV7_inj hp' hp₀
        subst hzkEq hsEq hpEq
        rw [hval₀, digest64ConstV7_toValue]
        exact ⟨hsaltOk, ⟨d₀, hleaf₀, loadValue_snoc_v7 b (digest64V d₀)⟩, rfl⟩
      · refine ⟨[], Heap.Extends.snoc b _, traceConsistent_nil G, allV7BatchQueries_nil,
          Nat.zero_le 1, ?_⟩
        intro zk' salt' pay' zkV' sp' pp' hargs hzk' hs' hp'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        exact absurd ⟨zk', salt', pay', hzk', hs', hp'⟩ hex
    · -- MmcsV7::mmcs_compress
      unfold v7OracleGateBody at hgb
      rw [hfn] at hgb
      rcases hp : f.params with _ | ⟨⟨zkN, _⟩, _ | ⟨⟨aN, _⟩, _ | ⟨⟨bN, _⟩, _ | _⟩⟩⟩ <;>
        simp [hp] at hgb
      obtain ⟨hdist, rfl⟩ := hgb
      obtain ⟨h01, h02, h12⟩ := distinctNames_triple hdist
      rcases args with _ | ⟨zkV, _ | ⟨ap, _ | ⟨bp, _ | _⟩⟩⟩ <;>
        simp [hp] at hlenArgs
      cases evb with | store evh =>
      cases evh with | hint evk _ hok =>
      cases evk with | tuple evargs =>
      cases evargs with | cons ev0 rest1 =>
      cases rest1 with | cons ev1 rest2 =>
      cases rest2 with | cons ev2 rest3 =>
      cases rest3 with | nil =>
      cases ev0 with | var l0 =>
      cases ev1 with | var l1 =>
      cases ev2 with | var l2 =>
      have h1_0 : [(zkN, zkV), (aN, ap), (bN, bp)].find? (·.1 == zkN) = some (zkN, zkV) := by
        simp
      have h1_1 : [(zkN, zkV), (aN, ap), (bN, bp)].find? (·.1 == aN) = some (aN, ap) := by
        simp [beq_eq_false_iff_ne.mpr h01]
      have h1_2 : [(zkN, zkV), (aN, ap), (bN, bp)].find? (·.1 == bN) = some (bN, bp) := by
        simp [beq_eq_false_iff_ne.mpr h02, beq_eq_false_iff_ne.mpr h12]
      rw [hp] at l0 l1 l2
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at l0 l1 l2
      rw [h1_0] at l0; rw [h1_1] at l1; rw [h1_2] at l2
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at l0 l1 l2
      subst l0 l1 l2
      classical
      by_cases hex : ∃ zk a₀ b₀,
          zkV = boolV7 zk ∧ RepDigest64P b a₀ ap ∧ RepDigest64P b b₀ bp
      · obtain ⟨zk₀, a₀, b₀, hzk₀, ha₀, hb₀⟩ := hex
        have hval := hok zk₀ a₀ b₀ zkV ap bp rfl hzk₀ ha₀ hb₀
        have ht := v7MerkleCompressGWithLog_tracksV7 G zk₀ a₀ b₀
        refine ⟨(v7MerkleCompressGWithLog G zk₀ a₀ b₀).2, Heap.Extends.snoc b _,
          ht.consistent, ht.allBatch, Nat.le_refl 1, ?_⟩
        intro zk' a' b' zkV' ap' bp' hargs hzk' ha' hb'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        have hzkEq : zk' = zk₀ := boolV7_inj (hzk'.symm.trans hzk₀)
        have haEq : a' = a₀ := repDigest64P_inj ha' ha₀
        have hbEq : b' = b₀ := repDigest64P_inj hb' hb₀
        subst hzkEq haEq hbEq
        rw [hval, digest64ConstV7_toValue]
        exact ⟨loadValue_snoc_v7 b (digest64V (v7MerkleCompressG G zk' a' b')), rfl⟩
      · refine ⟨[], Heap.Extends.snoc b _, traceConsistent_nil G, allV7BatchQueries_nil,
          Nat.zero_le 1, ?_⟩
        intro zk' a' b' zkV' ap' bp' hargs hzk' ha' hb'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        exact absurd ⟨zk', a', b', hzk', ha', hb'⟩ hex

/-- Lift any hint-consistent execution of `toV7OracleGateWorld s` to `ObsFnV7 s.world G`. -/
theorem obsFnWithHints_v7OracleGateWorld_to_obsFnV7 {s : Source F} {G : V7ByteOracleFn}
    (hgates : HasV7OracleGates s.program)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnV7Hints (toV7OracleGateWorld s) (V7OracleHintRel G) name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV7 s.world G name args before result after calls' log :=
  obsFnWithHints_to_obsFnG_v7 (w₁ := toV7OracleGateWorld s) (w₂ := s.world)
    (accept := V7OracleHintRel G) (G := G)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (fun n as hno => by
      simp only [toV7OracleGateWorld, toV7OracleGateWorldWith, Source.world, sourceWorld, hno,
        Bool.false_eq_true, ↓reduceIte])
    (fun _ _ _ _ _ _ ho hd => v7OracleGate_fn_sound hgates (fun _ _ _ => rfl) ho hd)
    h

/-- Source-level lift from `(toV7OracleGateSource s).world` to `ObsFnV7 s.world G`. -/
theorem obsFnWithHints_v7OracleGateSource_to_obsFnV7 {s : Source F} {G : V7ByteOracleFn}
    (hgates : HasV7OracleGates s.program)
    (hconst : ∀ n t, (toV7OracleGateSource s).world.constant n t = s.world.constant n t)
    (hcanon : ∀ n k, v7IsOracle n = false → Instance.ofSymbol n = .ok k → v7IsOracle k.name = false)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFnV7Hints (toV7OracleGateSource s).world (V7OracleHintRel G)
      name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV7 s.world G name args before result after calls' log := by
  have hprepO : ∀ n as, v7IsOracle n = true →
      (toV7OracleGateSource s).world.prepare n as = (toV7OracleGateWorld s).prepare n as := by
    intro n as ho
    simp only [toV7OracleGateSource, toV7OracleGateSourceWith, toV7OracleGateWorld,
      toV7OracleGateWorldWith, Source.world, sourceWorld, ho, ↓reduceIte]
    rfl
  exact obsFnWithHints_to_obsFnG_v7 (w₁ := (toV7OracleGateSource s).world) (w₂ := s.world)
    (accept := V7OracleHintRel G) (G := G)
    (fun _ _ => rfl) hconst rfl
    (fun n as hno => by
      simp only [toV7OracleGateSource, toV7OracleGateSourceWith, Source.world, sourceWorld]
      rw [sourceFunction_toV7OracleGateProgramWith_nonOracle v7OracleGateBody s.program
        (hcanon n · hno)]
      rfl)
    (fun _ _ _ _ _ _ ho hd => v7OracleGate_fn_sound hgates hprepO ho hd)
    h

/-! ## Section 3: Shrinker Mirror Predicates, `V7OracleGateWitness`, and Refinements -/

/-- Alias for oracle trace consistency under `G`. -/
abbrev V7TraceConsistent (G : V7ByteOracleFn) (log : V7OracleTrace) : Prop :=
  TraceConsistent G log

/-- Alias asserting every query in `log` lies in the 8 `v7`/`v7-zk` batch domains. -/
abbrev V7LogAllDomains (log : V7OracleTrace) : Prop :=
  AllV7BatchQueries log

/-- Canonical rejection-sampling fuel bound on every `TranscriptV7::ch_sample_ext5` call in `calls`. -/
def SampleBoundV7G (G : V7ByteOracleFn) (fuel : Nat) (calls : List (Call F)) : Prop :=
  ∀ c ∈ calls, c.name = "TranscriptV7::ch_sample_ext5" →
    ∀ (zk : Bool) (roundW ctr : UInt64) (state : Digest64)
      (zkV rV sV cV : SourceValue F),
      c.args = [zkV, rV, sV, cV] →
      RepV7SqueezeState c.heap zk roundW state ctr zkV rV sV cV →
      let ch : V7Challenger :=
        { absorbDomain := v7AbsorbBatchDomain zk
          squeezeDomain := v7SqueezeBatchDomain zk
          state := state
          round := roundW
          pending := ByteArray.empty
          squeezeCtr := ctr
          outWords := #[]
          outPos := 8 }
      (v7SampleExt5AuxG G fuel ch).2.isSome = true

theorem SampleBoundV7G.mono {G : V7ByteOracleFn} {fuel : Nat} {cs₁ cs₂ : List (Call F)}
    (hsub : cs₁.Sublist cs₂) (h : SampleBoundV7G G fuel cs₂) : SampleBoundV7G G fuel cs₁ :=
  fun c hc => h c (hsub.subset hc)

theorem sampleBoundV7G_of_no_calls (G : V7ByteOracleFn) (fuel : Nat) :
    SampleBoundV7G G fuel [] :=
  fun _ hc => nomatch hc

/-- Validate the active-circuit bitmask for a fixed-hop shrinker node. -/
def fixedActiveOk (activeMask numCircuits : Nat) : Bool :=
  activeMask != 0 && decide (activeMask < 2 ^ numCircuits)

/-- Protocol `v7` shrinker entry points covered by `StarkShrinkV7RefinesG`. -/
inductive V7ShrinkEntry where
  | starkShrinkV7
  | fixedHopV7
  | compressWrapV7
  deriving BEq, DecidableEq, Repr, Inhabited

def V7ShrinkEntry.fnName : V7ShrinkEntry → String
  | .starkShrinkV7  => "StarkShrinkV7::verify_root"
  | .fixedHopV7     => "FixedHopV7::verify_root"
  | .compressWrapV7 => "CompressWrapV7::verify_root"

theorem v7ShrinkEntry_not_oracle (e : V7ShrinkEntry) : v7IsOracle e.fnName = false := by
  cases e <;> rfl

/-- Witness bundle certifying an accepted Protocol `v7` shrinker run under `ObsFnV7`. -/
structure V7OracleGateWitness (world : World F) (G : V7ByteOracleFn) where
  entry : V7ShrinkEntry
  args : List (SourceValue F)
  before : Heap F
  result : SourceValue F
  after : Heap F
  calls : List (Call F)
  log : V7OracleTrace
  fuel : Nat
  floorOk : V7Params → Bool
  shardCapOk : ExtDegree → Nat → Bool
  headerBytes : ByteArray
  expectedVk : Digest64
  expectedClaim : Digest64
  activeMask : Nat
  numCircuits : Nat
  proof : V7BatchProof
  obs : ObsFnV7 world G entry.fnName args before result after calls log
  traceConsistent : V7TraceConsistent G log
  allDomains : V7LogAllDomains log
  logBound : log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length
  sampleBound : SampleBoundV7G G fuel calls
  fixedActive : fixedActiveOk activeMask numCircuits = true
  rootAccepted :
    v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof = true
  mirrorLogInfix :
    (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 <:+: log

/-- Shard-level mirror refinement under `ObsFnV7`. -/
theorem v7_shrink_verify_shard_refinesG {G : V7ByteOracleFn} {zk : Bool} {params : V7Params}
    {c : V7Challenger} {s : V7ShardProof}
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain)
    (hacc : (v7VerifyShardG G zk params c s).2 = true) :
    (v7VerifyShardGWithLog G zk params c s).1.2 = true ∧
    V7TraceConsistent G (v7VerifyShardGWithLog G zk params c s).2 ∧
    V7LogAllDomains (v7VerifyShardGWithLog G zk params c s).2 := by
  have ht := v7VerifyShardGWithLog_tracksV7 G zk params c s habs hsqz
  exact ⟨by rw [ht.val_eq, hacc], ht.consistent, ht.allBatch⟩

/-- Batch-level mirror refinement under `ObsFnV7` (polymorphic in `floorOk` and `shardCapOk`). -/
theorem v7_shrink_verify_batch_refinesG {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn} {proof : V7BatchProof}
    (hacc : v7VerifyBatchGWith floorOk shardCapOk G proof = true) :
    (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).1 = true ∧
    V7TraceConsistent G (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).2 ∧
    V7LogAllDomains (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof).2 ∧
    floorOk proof.params = true ∧
    shardCapOk proof.extDegree proof.shards.length = true := by
  have hs := v7VerifyBatchG_sound_bridge hacc
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

/-- Root-level mirror refinement connecting `V7Header.decode` + `v7VerifyRootGWith` to trace
consistency, domain confinement, and envelope binding. -/
theorem v7_shrink_verify_root_refinesG {floorOk : V7Params → Bool}
    {shardCapOk : ExtDegree → Nat → Bool} {G : V7ByteOracleFn}
    {headerBytes : ByteArray} {expectedVk expectedClaim : Digest64} {proof : V7BatchProof}
    (hacc : v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof = true) :
    (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).1 = true ∧
    V7TraceConsistent G
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 ∧
    V7LogAllDomains
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 ∧
    (∃ hdr, V7Header.decode headerBytes = .ok hdr ∧
      hdr.zk = proof.zk ∧ hdr.extDegree = proof.extDegree ∧ hdr.params = proof.params ∧
      proof.vkDigest = expectedVk ∧ proof.claimDigest = expectedClaim) ∧
    floorOk proof.params = true ∧
    shardCapOk proof.extDegree proof.shards.length = true := by
  have ht := v7VerifyRootGWithLogWith_tracksV7 floorOk shardCapOk G headerBytes expectedVk
    expectedClaim proof
  have hdec : ∃ hdr, V7Header.decode headerBytes = .ok hdr ∧
      hdr.zk = proof.zk ∧ hdr.extDegree = proof.extDegree ∧ hdr.params = proof.params ∧
      proof.vkDigest = expectedVk ∧ proof.claimDigest = expectedClaim ∧
      v7VerifyBatchGWith floorOk shardCapOk G proof = true := by
    unfold v7VerifyRootGWith at hacc
    cases hd : V7Header.decode headerBytes with
    | error _ => simp [hd] at hacc
    | ok hdr =>
      have hextEq : ∀ a b : ExtDegree, (a == b) = true → a = b := by
        intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      have hparEq : ∀ a b : V7Params, (a == b) = true → a = b := by
        intro a b h
        rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
        rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
        change (a1 == b1 && (a2 == b2 && (a3 == b3 && (a4 == b4 && (a5 == b5 && (a6 == b6 && a7 == b7)))))) = true at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        rfl
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at hacc
      exact ⟨hdr, rfl, hacc.1.1.1.1.1.1.1.1.1,
        hextEq _ _ hacc.1.1.1.1.1.1.1.1.2,
        hparEq _ _ hacc.1.1.1.1.1.1.1.2, hacc.1.1.2, hacc.1.2, hacc.2⟩
  obtain ⟨hdr, hd, hzk, hext, hpar, hvk, hcl, hbatch⟩ := hdec
  obtain ⟨hfl, hcap, -, -⟩ := v7VerifyBatchGWith_policy_of_accept hbatch
  exact ⟨ht.val_eq.trans hacc, ht.consistent, ht.allBatch,
    ⟨hdr, hd, hzk, hext, hpar, hvk, hcl⟩, hfl, hcap⟩

/-- Master Protocol `v7` shrinker refinement lifting an `ObsFnV7` derivation of any
`V7ShrinkEntry` (with verified root envelope, `fixedActiveOk`, and `SampleBoundV7G`) into a
complete `V7OracleGateWitness`. -/
theorem v7_shrink_refinesG {world : World F} {G : V7ByteOracleFn}
    {entry : V7ShrinkEntry} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : V7OracleTrace}
    {fuel activeMask numCircuits : Nat}
    {floorOk : V7Params → Bool} {shardCapOk : ExtDegree → Nat → Bool}
    {headerBytes : ByteArray} {expectedVk expectedClaim : Digest64} {proof : V7BatchProof}
    (obs : ObsFnV7 world G entry.fnName args before result after calls log)
    (hsamp : SampleBoundV7G G fuel calls)
    (hact : fixedActiveOk activeMask numCircuits = true)
    (hroot : v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof = true)
    (hinf :
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 <:+: log) :
    Nonempty (V7OracleGateWitness world G) ∧
      V7TraceConsistent G log ∧
      V7LogAllDomains log ∧
      log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length ∧
      Heap.Extends before after := by
  have hcons := obsFnG_v7_traceConsistent obs
  have hdom := obsFnG_v7_allV7Batch obs
  have hlen : log.length ≤ (calls.filter (fun c => v7IsOracle c.name)).length := by
    have h0 := obsFnG_v7_log_length_le obs
    simpa only [v7ShrinkEntry_not_oracle entry, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add] using h0
  exact ⟨⟨{ entry, args, before, result, after, calls, log, fuel, floorOk, shardCapOk,
            headerBytes, expectedVk, expectedClaim, activeMask, numCircuits, proof,
            obs, traceConsistent := hcons, allDomains := hdom, logBound := hlen,
            sampleBound := hsamp, fixedActive := hact, rootAccepted := hroot,
            mirrorLogInfix := hinf }⟩,
    hcons, hdom, hlen, obsFnG_v7_heap_extends obs⟩

/-- Specialization for `FixedHopV7::verify_root`. -/
theorem v7_fixed_hop_verify_root_refinesG {world : World F} {G : V7ByteOracleFn}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : V7OracleTrace}
    {fuel activeMask numCircuits : Nat}
    {floorOk : V7Params → Bool} {shardCapOk : ExtDegree → Nat → Bool}
    {headerBytes : ByteArray} {expectedVk expectedClaim : Digest64} {proof : V7BatchProof}
    (obs : ObsFnV7 world G "FixedHopV7::verify_root" args before result after calls log)
    (hsamp : SampleBoundV7G G fuel calls)
    (hact : fixedActiveOk activeMask numCircuits = true)
    (hroot : v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof = true)
    (hinf :
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 <:+: log) :
    Nonempty (V7OracleGateWitness world G) ∧ V7TraceConsistent G log ∧ V7LogAllDomains log := by
  obtain ⟨hw, hc, hd, -, -⟩ :=
    v7_shrink_refinesG (entry := .fixedHopV7) obs hsamp hact hroot hinf
  exact ⟨hw, hc, hd⟩

/-- Specialization for `CompressWrapV7::verify_root`. -/
theorem v7_compress_wrap_verify_root_refinesG {world : World F} {G : V7ByteOracleFn}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} {log : V7OracleTrace}
    {fuel activeMask numCircuits : Nat}
    {floorOk : V7Params → Bool} {shardCapOk : ExtDegree → Nat → Bool}
    {headerBytes : ByteArray} {expectedVk expectedClaim : Digest64} {proof : V7BatchProof}
    (obs : ObsFnV7 world G "CompressWrapV7::verify_root" args before result after calls log)
    (hsamp : SampleBoundV7G G fuel calls)
    (hact : fixedActiveOk activeMask numCircuits = true)
    (hroot : v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof = true)
    (hinf :
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof).2 <:+: log) :
    Nonempty (V7OracleGateWitness world G) ∧ V7TraceConsistent G log ∧ V7LogAllDomains log := by
  obtain ⟨hw, hc, hd, -, -⟩ :=
    v7_shrink_refinesG (entry := .compressWrapV7) obs hsamp hact hroot hinf
  exact ⟨hw, hc, hd⟩

/-! ## Section 4: Gate Realizability & Non-Vacuity Witnesses -/

/-- Unconditional realizability of `v7MmcsCompressGateBody` for every oracle `G`. -/
theorem v7OracleGate_mmcs_realizable (s : Source F) (G : V7ByteOracleFn)
    {before : Heap F} (zk : Bool) {a b : Digest64} {ap bp : SourceValue F}
    (ha : RepDigest64P before a ap) (hb : RepDigest64P before b bp) :
    ∃ result after log,
      ObsExprV7Hints (toV7OracleGateWorld s) (V7OracleHintRel G) []
        [("zk", boolV7 zk), ("ap", ap), ("bp", bp)]
        (v7MmcsCompressGateBody "zk" "ap" "bp") before result after [] ∧
      V7OracleRel G "MmcsV7::mmcs_compress" [boolV7 zk, ap, bp] before result after log := by
  let d := v7MerkleCompressG G zk a b
  have hkey : ObsExprV7Hints (toV7OracleGateWorld s) (V7OracleHintRel G) []
      [("zk", boolV7 zk), ("ap", ap), ("bp", bp)]
      (.tuple [.var "zk", .var "ap", .var "bp"]) before (.tuple [boolV7 zk, ap, bp]) before [] :=
    .tuple (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  have hok : V7OracleHintRel G before (v7OracleChannel "MmcsV7::mmcs_compress")
      (.tuple [boolV7 zk, ap, bp]) (digest64ConstV7 d) := by
    intro zk' a' b' zkV' ap' bp' hargs hzk' ha' hb'
    simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl, rfl⟩ := hargs
    rw [boolV7_inj (hzk'.symm), repDigest64P_inj ha' ha, repDigest64P_inj hb' hb]
  let dv : SourceValue F := (digest64ConstV7 d).toValue
  have hev : ObsExprV7Hints (toV7OracleGateWorld s) (V7OracleHintRel G) []
      [("zk", boolV7 zk), ("ap", ap), ("bp", bp)]
      (v7MmcsCompressGateBody "zk" "ap" "bp") before
      (.ptr dv.type before.length) (before ++ [dv]) [] :=
    .store (.hint hkey (by
      simpa only [toV7OracleGateWorld, toV7OracleGateWorldWith, sourceWorld, Ty.subst] using
        hasType_digest64ConstV7 s.program.enum? d) hok)
  have ht := v7MerkleCompressGWithLog_tracksV7 G zk a b
  have hrel : V7OracleRel G "MmcsV7::mmcs_compress" [boolV7 zk, ap, bp] before
      (.ptr dv.type before.length) (before ++ [dv]) (v7MerkleCompressGWithLog G zk a b).2 := by
    refine ⟨Heap.Extends.snoc before _, ht.consistent, ht.allBatch, Nat.le_refl 1, ?_⟩
    intro zk' a' b' zkV' ap' bp' hargs hzk' ha' hb'
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨rfl, rfl, rfl⟩ := hargs
    have hzkEq := boolV7_inj hzk'.symm
    have haEq := repDigest64P_inj ha' ha
    have hbEq := repDigest64P_inj hb' hb
    subst hzkEq haEq hbEq
    exact ⟨by dsimp [dv]; rw [digest64ConstV7_toValue]; exact loadValue_snoc_v7 before (digest64V d), rfl⟩
  exact ⟨_, _, _, hev, hrel⟩

private def zeroWordsV7 (c : V7Challenger) : Prop :=
  c.outWords = #[] ∨ c.outWords = #[0, 0, 0, 0, 0, 0, 0, 0]

private theorem v7FlushIfPendingG_zeroWords (G : V7ByteOracleFn) (c : V7Challenger)
    (hz : zeroWordsV7 c) : zeroWordsV7 (v7FlushIfPendingG G c) := by
  unfold v7FlushIfPendingG
  split
  · exact hz
  · exact Or.inl rfl

private theorem v7SampleU64G_zero (G : V7ByteOracleFn) (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
    (c : V7Challenger) (hz : zeroWordsV7 c) :
    ∃ c', v7SampleU64G G c = (c', 0) ∧ zeroWordsV7 c' := by
  have hzf := v7FlushIfPendingG_zeroWords G c hz
  unfold v7SampleU64G
  dsimp only
  generalize hcf : v7FlushIfPendingG G c = cf at hzf ⊢
  by_cases hlt : cf.outPos < cf.outWords.size
  · refine ⟨{ cf with outPos := cf.outPos + 1 }, ?_, hzf⟩
    simp only [hlt, ↓reduceDIte]
    congr 1
    rcases hzf with he | h8
    · simp [he] at hlt
    · simp only [h8, List.size_toArray, List.length_cons, List.length_nil] at hlt ⊢
      have : cf.outPos = 0 ∨ cf.outPos = 1 ∨ cf.outPos = 2 ∨ cf.outPos = 3 ∨
          cf.outPos = 4 ∨ cf.outPos = 5 ∨ cf.outPos = 6 ∨ cf.outPos = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  · refine ⟨{ v7FlushIfPendingG G cf with
              squeezeCtr := (v7FlushIfPendingG G cf).squeezeCtr + 1,
              outWords := #[0, 0, 0, 0, 0, 0, 0, 0], outPos := 1 }, ?_, Or.inr rfl⟩
    simp only [hlt, ↓reduceDIte]
    unfold v7SqueezeBlockG digest64Words
    dsimp only
    rw [hG]
    rfl

private theorem v7SampleBaseAuxG_zero (G : V7ByteOracleFn) (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
    (c : V7Challenger) (hz : zeroWordsV7 c) :
    ∃ c', v7SampleBaseAuxG G 64 c = (c', some Goldilocks.zero) ∧ zeroWordsV7 c' := by
  obtain ⟨c', hu, hz'⟩ := v7SampleU64G_zero G hG c hz
  refine ⟨c', ?_, hz'⟩
  rw [v7SampleBaseAuxG.eq_def]
  dsimp only
  rw [hu]
  have h0 : Goldilocks.ofCanonical? 0 = some Goldilocks.zero := rfl
  rw [h0]

private theorem v7SampleExt5G_zero (G : V7ByteOracleFn) (hG : ∀ k, G k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)
    (c : V7Challenger) (hz : zeroWordsV7 c) :
    ∃ c', v7SampleExt5G G c = (c', some GoldilocksExt5.zero) ∧ zeroWordsV7 c' := by
  obtain ⟨c0, h0, hz0⟩ := v7SampleBaseAuxG_zero G hG c hz
  obtain ⟨c1, h1, hz1⟩ := v7SampleBaseAuxG_zero G hG c0 hz0
  obtain ⟨c2, h2, hz2⟩ := v7SampleBaseAuxG_zero G hG c1 hz1
  obtain ⟨c3, h3, hz3⟩ := v7SampleBaseAuxG_zero G hG c2 hz2
  obtain ⟨c4, h4, hz4⟩ := v7SampleBaseAuxG_zero G hG c3 hz3
  refine ⟨c4, ?_, hz4⟩
  unfold v7SampleExt5G v7SampleExt5AuxG
  rw [h0]; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only
  rw [h3]; dsimp only; rw [h4]; rfl

private def ep1TestHdr : V7Header :=
  { zk := false, extDegree := .fp5, params := ep1Lb4Params,
    fixedOuterShape := true, saltBytes := 0,
    shrinkerVkDigest64 := Ix.Crypto.Blake2b512.Digest64.zero,
    claimDigest64 := Ix.Crypto.Blake2b512.Digest64.zero }

private def ep1TestHbsData : Array UInt8 :=
  #[0xF9, 0x00, 0x00, 0x06, 5, 4, 136, 0, 28, 3, 8, 1, 0] ++
    Array.replicate 64 0 ++ Array.replicate 64 0

private def ep1TestHbs : ByteArray := ByteArray.mk ep1TestHbsData

private theorem ixZeroDigest64_toBytes :
    Ix.Crypto.Blake2b512.Digest64.zero.toBytes = ByteArray.mk (Array.replicate 64 0) := by
  apply ByteArray.ext
  change Ix.Crypto.Blake2b512.Digest64.zero.toBytes.data = Array.replicate 64 0
  apply Array.toList_inj.mp
  rw [Array.toList_replicate]
  simp [Ix.Crypto.Blake2b512.Digest64.toBytes, Ix.Crypto.Blake2b512.Digest64.zero,
    Ix.Crypto.Blake2b512.pushWord64, ByteArray.push, ByteArray.emptyWithCapacity, List.replicate]
  rfl

private theorem p3ZeroDigest64_toBytes :
    (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Digest64).toBytes = ByteArray.mk (Array.replicate 64 0) := by
  apply ByteArray.ext
  change (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Digest64).toBytes.data = Array.replicate 64 0
  apply Array.toList_inj.mp
  rw [Array.toList_replicate]
  simp [Digest64.toBytes, Cryptix.CertiFRI.P3.LittleEndian.pushWord64,
    ByteArray.push, ByteArray.emptyWithCapacity, List.replicate]
  rfl

private theorem ep1TestHdr_encode : ep1TestHdr.encode = .ok ep1TestHbs := by
  have h13 : ((Ix.TagRegistry.encodeHeader .certifriV7_128 Ix.IxVersion.current
      |>.push ExtDegree.fp5.byte
      |>.push ep1Lb4Params.logBlowup.toUInt8
      |>.push ep1Lb4Params.numQueries.toUInt16.toUInt8
      |>.push (ep1Lb4Params.numQueries.toUInt16 >>> 8).toUInt8
      |>.push ep1Lb4Params.queryPowBits.toUInt8
      |>.push ep1Lb4Params.maxLogArity.toUInt8
      |>.push ep1Lb4Params.logFinalPolyLen.toUInt8
      |>.push Ix.Cert.V7.flagFixedOuterShape
      |>.push 0)) =
    ByteArray.mk #[0xF9, 0x00, 0x00, 0x06, 5, 4, 136, 0, 28, 3, 8, 1, 0] := by
    apply ByteArray.ext; apply Array.toList_inj.mp; decide
  have hfloor : meetsCdhz25Floor ep1Lb4Params = true := by decide
  unfold V7Header.encode
  dsimp only [ep1TestHdr]
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, bne_self_eq_false, hfloor,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ix.Cert.V7.pushU16LE]
  rw [h13, ixZeroDigest64_toBytes]
  apply congrArg Except.ok
  apply ByteArray.ext
  simp only [ByteArray.data_append, ep1TestHbs, ep1TestHbsData]

private theorem ep1TestHdr_decode : V7Header.decode ep1TestHbs = .ok ep1TestHdr := by
  have hhbsSz : ep1TestHbs.size = 141 := by
    show ep1TestHbsData.size = 141
    simp [ep1TestHbsData]
  have hb : ∀ i, i < 141 → Ix.Crypto.Blake2b512.byteOrZero ep1TestHbs i = ep1TestHbsData[i]! := by
    intro i hi
    have hlt : i < ep1TestHbs.size := by omega
    simp only [Ix.Crypto.Blake2b512.byteOrZero, hlt, ↓reduceDIte]
    have hdlt : i < ep1TestHbsData.size := by show i < ep1TestHbs.size; exact hlt
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hdlt, Option.getD_some]
    rfl
  have hzeroAt (off : Nat) (h13 : 13 ≤ off) (hle : off + 64 ≤ 141) :
      Ix.Crypto.Blake2b512.Digest64.ofBytesAt? ep1TestHbs off =
        some Ix.Crypto.Blake2b512.Digest64.zero := by
    have hw : ∀ k, k < 8 → Ix.Crypto.Blake2b512.word64 ep1TestHbs (off + 8 * k) = 0 := by
      intro k hk
      have hz : ∀ j, j < 8 → Ix.Crypto.Blake2b512.byteOrZero ep1TestHbs (off + 8 * k + j) = 0 := by
        intro j hj
        rw [hb (off + 8 * k + j) (by omega)]
        let pfx : Array UInt8 := #[0xF9, 0x00, 0x00, 0x06, 5, 4, 136, 0, 28, 3, 8, 1, 0]
        have hpfx : pfx.size = 13 := rfl
        have hmid : (pfx ++ Array.replicate 64 (0 : UInt8)).size = 77 := by
          simp [Array.size_append, hpfx]
        change (pfx ++ Array.replicate 64 (0 : UInt8) ++ Array.replicate 64 (0 : UInt8))[off + 8 * k + j]! = 0
        rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        by_cases h77 : off + 8 * k + j < 77
        · rw [Array.getElem?_append_left (by omega : off + 8 * k + j < (pfx ++ Array.replicate 64 (0 : UInt8)).size),
              Array.getElem?_append_right (by omega : pfx.size ≤ off + 8 * k + j), hpfx]
          simp [show off + 8 * k + j - 13 < 64 by omega]
        · rw [Array.getElem?_append_right (by omega : (pfx ++ Array.replicate 64 (0 : UInt8)).size ≤ off + 8 * k + j),
              hmid]
          simp [show off + 8 * k + j - 77 < 64 by omega]
      unfold Ix.Crypto.Blake2b512.word64
      have z0 := hz 0 (by decide)
      have z1 := hz 1 (by decide)
      have z2 := hz 2 (by decide)
      have z3 := hz 3 (by decide)
      have z4 := hz 4 (by decide)
      have z5 := hz 5 (by decide)
      have z6 := hz 6 (by decide)
      have z7 := hz 7 (by decide)
      simp only [Nat.add_zero] at z0
      rw [z0, z1, z2, z3, z4, z5, z6, z7]
      rfl
    have hsz : off + 64 ≤ ep1TestHbs.size := by omega
    simp only [Ix.Crypto.Blake2b512.Digest64.ofBytesAt?, hsz, ↓reduceIte]
    have w0 := hw 0 (by decide)
    have w1 := hw 1 (by decide)
    have w2 := hw 2 (by decide)
    have w3 := hw 3 (by decide)
    have w4 := hw 4 (by decide)
    have w5 := hw 5 (by decide)
    have w6 := hw 6 (by decide)
    have w7 := hw 7 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at w0
    rw [w0, w1, w2, w3, w4, w5, w6, w7]
    rfl
  have hnot : Ix.Cert.V7.isLegacyIxStark7 ep1TestHbs = false := by
    simp [Ix.Cert.V7.isLegacyIxStark7, hb 0 (by decide), ep1TestHbsData]
  unfold V7Header.decode
  simp only [hnot, hhbsSz, Ix.Cert.V7.v7HeaderLen, Nat.lt_irrefl, ↓reduceIte,
    hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
    hb 8 (by decide), hb 9 (by decide), hb 10 (by decide), hb 11 (by decide),
    hb 12 (by decide), hzeroAt 13 (by decide) (by decide), hzeroAt 77 (by decide) (by decide),
    Ix.Cert.V7.readU16LE, Ix.IxVersion.current, Ix.IxVersion.MAJOR_CURRENT,
    Ix.IxVersion.MINOR_CURRENT, ExtDegree.ofByte?, Ix.Cert.V7.flagFixedOuterShape,
    ep1Lb4Params, meetsCdhz25Floor, bind, Except.bind, pure, Except.pure, ep1TestHdr]
  simp [ep1TestHbsData]

private def ep1TestD0 : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def ep1TestG : V7ByteOracleFn := fun _ => ep1TestD0
private def ep1TestProof : V7BatchProof :=
  { zk := false, extDegree := .fp5, params := ep1Lb4Params,
    fixedOuterShape := true, saltBytes := 0, seed := ByteArray.empty,
    prepCommit := ep1TestD0, vkDigest := ep1TestD0, claimDigest := ep1TestD0,
    shards := [{ shardIndex := 0, logDegree := 8, activeMask := 1,
                 stage2Commit := ep1TestD0, quotientCommit := ep1TestD0,
                 stage1PinOpenings := [GoldilocksExt5.zero],
                 openedValues := [GoldilocksExt5.zero],
                 friProof := { rounds := [],
                               finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                               powWitness := Goldilocks.zero } }] }

private theorem ep1TestProof_policy_ok :
    v7BatchPolicyOkWith meetsCdhz25Floor validBatchShards ep1TestProof = true := by
  unfold v7BatchPolicyOkWith ep1TestProof
  have h1 : meetsCdhz25Floor ep1Lb4Params = true := by decide
  have h2 : validBatchShards .fp5 1 = true := by decide
  simp only [h1, h2, List.length_cons, List.length_nil, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem ep1TestRoot_ok :
    v7VerifyRootG ep1TestG ep1TestHbs ep1TestD0 ep1TestD0 ep1TestProof = true := by
  have hG : ∀ k, ep1TestG k = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := fun _ => rfl
  have hobsD64Z : ∀ (c : V7Challenger) (d : Digest64), zeroWordsV7 (c.observeDigest64 d) :=
    fun _ _ => Or.inl rfl
  have hpowZ : ∀ c, (v7CheckWitnessG ep1TestG c 28 Goldilocks.zero).2 = true := by
    intro c
    obtain ⟨c', hu, _⟩ := v7SampleU64G_zero ep1TestG hG (c.observeBase Goldilocks.zero) (Or.inl rfl)
    unfold v7CheckWitnessG v7SampleBitsG
    dsimp only
    rw [hu]
    simp
  have hfriZ : ∀ (c : V7Challenger) (fp : List GoldilocksExt5),
      fp.length = 2 ^ ep1Lb4Params.logFinalPolyLen →
      (v7VerifyFriMultiG ep1TestG false ep1Lb4Params c
        { rounds := [], finalPoly := fp, powWitness := Goldilocks.zero }).2 = true := by
    intro c fp hlen
    unfold v7VerifyFriMultiG v7FriRoundsG
    dsimp only
    have hpw := hpowZ (fp.foldl V7Challenger.observeExt5 c)
    simp only [hlen, beq_self_eq_true, decide_true, Bool.true_and, Bool.and_true]
    exact hpw
  have hshardZ : ∀ (c : V7Challenger), zeroWordsV7 c →
      (v7VerifyShardG ep1TestG false ep1Lb4Params c
        { shardIndex := 0, logDegree := 8, activeMask := 1,
          stage2Commit := ep1TestD0, quotientCommit := ep1TestD0,
          stage1PinOpenings := [GoldilocksExt5.zero],
          openedValues := [GoldilocksExt5.zero],
          friProof := { rounds := [],
                        finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                        powWitness := Goldilocks.zero } }).2 = true := by
    intro c _
    unfold v7VerifyShardG
    dsimp only
    obtain ⟨c5, hc5, _⟩ := v7SampleExt5G_zero ep1TestG hG _ (hobsD64Z c _)
    rw [hc5]; dsimp only
    obtain ⟨c6, hc6, _⟩ := v7SampleExt5G_zero ep1TestG hG _ (hobsD64Z c5 _)
    rw [hc6]; dsimp only
    have hf := hfriZ (List.foldl V7Challenger.observeExt5
      (List.foldl V7Challenger.observeExt5 c6 [GoldilocksExt5.zero]) [GoldilocksExt5.zero])
      (List.replicate (2 ^ 8) GoldilocksExt5.zero) (by rw [List.length_replicate]; rfl)
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, hf]
  have hshardsZ : ∀ (c : V7Challenger), zeroWordsV7 c →
      (v7VerifyShardsG ep1TestG false ep1Lb4Params c ep1TestProof.shards).2 = true := by
    intro c hz
    dsimp only [ep1TestProof]
    unfold v7VerifyShardsG
    have hs := hshardZ c hz
    generalize hres : v7VerifyShardG ep1TestG false ep1Lb4Params c
      { shardIndex := 0, logDegree := 8, activeMask := 1,
        stage2Commit := ep1TestD0, quotientCommit := ep1TestD0,
        stage1PinOpenings := [GoldilocksExt5.zero],
        openedValues := [GoldilocksExt5.zero],
        friProof := { rounds := [],
                      finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                      powWitness := Goldilocks.zero } } = res at hs ⊢
    rcases res with ⟨c', ok⟩
    dsimp only at hs
    rw [hs]
    rfl
  have hbatch : v7VerifyBatchGWith meetsCdhz25Floor validBatchShards ep1TestG ep1TestProof = true := by
    unfold v7VerifyBatchGWith
    rw [ep1TestProof_policy_ok]; dsimp only
    obtain ⟨c3, hc3, hz3⟩ := v7SampleExt5G_zero ep1TestG hG _ (hobsD64Z _ ep1TestProof.prepCommit)
    rw [hc3]; dsimp only
    obtain ⟨c4, hc4, hz4⟩ := v7SampleExt5G_zero ep1TestG hG c3 hz3
    rw [hc4]; dsimp only
    exact hshardsZ c4 hz4
  have hbytesRefl : (Ix.Crypto.Blake2b512.Digest64.zero.toBytes == ep1TestD0.toBytes) = true := by
    rw [ixZeroDigest64_toBytes]; dsimp only [ep1TestD0]; rw [p3ZeroDigest64_toBytes]
    exact beq_self_eq_true _
  have hextRefl : (ExtDegree.fp5 == ExtDegree.fp5) = true := by decide
  have hparRefl : (ep1Lb4Params == ep1Lb4Params) = true := by decide
  have hd0Refl : (ep1TestD0 == ep1TestD0) = true := by decide
  rw [v7VerifyRootG, v7VerifyRootGWith, ep1TestHdr_decode]
  change (ep1TestHdr.zk == ep1TestProof.zk &&
    ep1TestHdr.extDegree == ep1TestProof.extDegree &&
    ep1TestHdr.params == ep1TestProof.params &&
    ep1TestHdr.fixedOuterShape == ep1TestProof.fixedOuterShape &&
    ep1TestHdr.saltBytes == ep1TestProof.saltBytes &&
    ep1TestHdr.shrinkerVkDigest64.toBytes == ep1TestD0.toBytes &&
    ep1TestHdr.claimDigest64.toBytes == ep1TestD0.toBytes &&
    ep1TestProof.vkDigest == ep1TestD0 &&
    ep1TestProof.claimDigest == ep1TestD0 &&
    v7VerifyBatchGWith meetsCdhz25Floor validBatchShards ep1TestG ep1TestProof) = true
  rw [hbatch]
  simp only [ep1TestHdr, ep1TestProof, hbytesRefl, hextRefl, hparRefl, hd0Refl,
    beq_self_eq_true, Bool.and_true]

/-- Unconditional non-vacuity witness for `v7_shrink_refinesG` using the real `ep1Lb4Params`
CDHZ25 preset (`logBlowup = 4, numQueries = 136, queryPowBits = 28, maxLogArity = 3,
logFinalPolyLen = 8`), real `V7Header.decode`, and `fixedActiveOk = true`. -/
theorem v7_shrink_refinesG_nonvacuous :
    let G : V7ByteOracleFn := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let d0 : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let hdr : V7Header :=
      { zk := false, extDegree := .fp5, params := ep1Lb4Params,
        fixedOuterShape := true, saltBytes := 0,
        shrinkerVkDigest64 := Ix.Crypto.Blake2b512.Digest64.zero,
        claimDigest64 := Ix.Crypto.Blake2b512.Digest64.zero }
    ∃ headerBytes,
      hdr.encode = .ok headerBytes ∧
      let proof : V7BatchProof :=
        { zk := false, extDegree := .fp5, params := ep1Lb4Params,
          fixedOuterShape := true, saltBytes := 0, seed := ByteArray.empty,
          prepCommit := d0, vkDigest := d0, claimDigest := d0,
          shards := [{ shardIndex := 0, logDegree := 8, activeMask := 1,
                       stage2Commit := d0, quotientCommit := d0,
                       stage1PinOpenings := [GoldilocksExt5.zero],
                       openedValues := [GoldilocksExt5.zero],
                       friProof := { rounds := [],
                                     finalPoly := List.replicate (2 ^ 8) GoldilocksExt5.zero,
                                     powWitness := Goldilocks.zero } }] }
      fixedActiveOk 1 1 = true ∧
      v7VerifyRootG G headerBytes d0 d0 proof = true ∧
      V7TraceConsistent G (v7VerifyRootGWithLog G headerBytes d0 d0 proof).2 ∧
      V7LogAllDomains (v7VerifyRootGWithLog G headerBytes d0 d0 proof).2 :=
  ⟨ep1TestHbs, ep1TestHdr_encode, rfl, ep1TestRoot_ok,
    (v7VerifyRootGWithLog_tracksV7 ep1TestG ep1TestHbs ep1TestD0 ep1TestD0 ep1TestProof).consistent,
    (v7VerifyRootGWithLog_tracksV7 ep1TestG ep1TestHbs ep1TestD0 ep1TestD0 ep1TestProof).allBatch⟩

/-! ## Axiom audit fences -/

/-- info: 'Oracle.V7.StarkShrinkV7RefinesG.obsFnWithHints_v7OracleGateWorld_to_obsFnV7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms obsFnWithHints_v7OracleGateWorld_to_obsFnV7

/-- info: 'Oracle.V7.StarkShrinkV7RefinesG.v7_shrink_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_shrink_refinesG

/-- info: 'Oracle.V7.StarkShrinkV7RefinesG.v7_shrink_refinesG_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_shrink_refinesG_nonvacuous

end Oracle.V7.StarkShrinkV7RefinesG
