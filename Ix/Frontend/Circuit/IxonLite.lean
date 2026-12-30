/-
  Ix.Frontend.Circuit.IxonLite: Self-Contained First-Order `E12-lite` Compiler
  (`Ix.ConstantInfo → Ixon.Constant` v5 Wire Serializer + Canonical `AssumptionTree` Root).

  Compiles closed elaborated `IxElabEnv` modules produced by
  `Ix.Frontend.Elab.elabModuleSyntaxCorePure` directly into unshared canonical
  `Ixon` v5 `Constant` wire byte streams (`IxCK/Ixon/Codec.lean`, `sharing = []`,
  `binders = []`), accepted directly by `IxVM` / `IxCK` when checking
  `IxonLite`-emitted `.ixe` environments (note: distinct from `Ix.CompileM`'s
  K16 tiered subexpression sharing when repeated subterms exist), and computes
  the canonical `Ix.AssumptionTree` Merkle root
  (`Ix.Merkle.merkleRootCanonical` / `IxVM.ClaimHarness.envCanonicalTree`),
  excluding unsafe/partial declarations and inert axioms (`sorryAx`,
  `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`) along with
  their transitive users.

  ### Supported `E12-lite` Subset (Fail-Closed Outside Subset)
  - Flat `sharing = []`, `binders = []` (`binderData := false`), `asserts = 0`.
  - Standalone (non-mutual) definitions, theorems, opaques, axioms, quotients,
    non-mutual non-nested non-reflexive inductives (`.muts #[.indc ind]` + `.iPrj`/`.cPrj`),
    and non-mutual recursors.
  - Universe canonicalization matching `Ixon.canonUniv` on flat `max` of
    `succ^k zero` / `succ^k (var i)` terms and standard `imax` forms
    (unsupported nested polymorphic `max`/`imax` patterns fail closed).
  - `Ix.SemanticContract` `.letE` modes (`0..7`); ordinary `.lam`/`.all`/`.field`/`.defAsserts`
    contracts only (non-ordinary binder/field/asserts contracts and non-contract `.mdata`
    are rejected fail-closed rather than emitting mismatched wire bytes).
  - All `TagN` integer operands strictly `< 2^64` (values `≥ 2^64` fail closed rather than
    silently truncating to `UInt64`).

  100% pure, total, first-order, zero `Std.HashMap`, zero `partial`/`unsafe`,
  zero `IO`, parameterized over `hashWords : Wire.ByteList → DigestWords`.
-/
module

public import Ix.Frontend.Circuit.Wire
public import Ix.Frontend.Elab.CorePure

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend.Circuit.IxonLite

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire

/-! ## Section 1: Exact `Ixon` v5 `TagN` & Byte-Order Primitives -/

/-- Write the low `len` bytes of `x` in little-endian order. -/
def encodeTrimmedLEAcc (x : Nat) : Nat → Wire.ByteList → Wire.ByteList
  | 0, tail => tail
  | len + 1, tail => .cons (Nat.mod x 256) (encodeTrimmedLEAcc (Nat.div x 256) len tail)

/-- Strict upper bound `2^64` on `Ixon` v5 `TagN` operands (`UInt64`). -/
@[inline] def tagNMaxU64 : Nat := 18446744073709551616

/-- End of `TagN` rung 1 for an `f`-bit flag (`f ∈ {0, 2, 4}`). -/
@[inline] def tagNEnd1 (f : Nat) : Nat :=
  if Nat.beq f 0 then 128
  else if Nat.beq f 2 then 32
  else 8

/-- End of `TagN` rung 2 (1 trailing byte). -/
@[inline] def tagNEnd2 (f : Nat) : Nat :=
  if Nat.beq f 0 then 16512
  else if Nat.beq f 2 then 4128
  else 1032

/-- End of `TagN` rung 3 (2 trailing bytes). -/
@[inline] def tagNEnd3 (f : Nat) : Nat := tagNEnd2 f + 65536

/-- End of `TagN` rung 4 (3 trailing bytes). -/
@[inline] def tagNEnd4 (f : Nat) : Nat := tagNEnd3 f + 16777216

/-- End of `TagN` rung 5 (4 trailing bytes). -/
@[inline] def tagNEnd5 (f : Nat) : Nat := tagNEnd4 f + 4294967296

/-- Inner `TagN` wire encoder for 2/3/4/8-byte rungs (`v ≥ r2`). -/
def encodeTagNBodyLarge (hdrBase r2 r3 r4 r5 v : Nat) (tail : Wire.ByteList) :
    Option Wire.ByteList :=
  if Nat.blt v r3 then
    some (.cons (Nat.mod hdrBase 256) (encodeTrimmedLEAcc (Nat.sub v r2) 2 tail))
  else if Nat.blt v r4 then
    some (.cons (Nat.mod (Nat.add hdrBase 1) 256) (encodeTrimmedLEAcc (Nat.sub v r3) 3 tail))
  else if Nat.blt v r5 then
    some (.cons (Nat.mod (Nat.add hdrBase 2) 256) (encodeTrimmedLEAcc (Nat.sub v r4) 4 tail))
  else
    some (.cons (Nat.mod (Nat.add hdrBase 3) 256) (encodeTrimmedLEAcc (Nat.sub v r5) 8 tail))

/-- Inner `TagN` wire encoder taking pre-selected `(lead, mbit, r1..r5, base)` parameters
    so `IxCC.Translate` sees flat `Nat.blt` dispatch with zero nested `f`-branches or `Decidable` terms. -/
def encodeTagNBody (lead mbit r1 r2 r3 r4 r5 base v : Nat) (tail : Wire.ByteList) :
    Option Wire.ByteList :=
  if !(Nat.blt v tagNMaxU64) then none
  else if Nat.blt v r1 then
    some (.cons (Nat.mod (Nat.add base v) 256) tail)
  else if Nat.blt v r2 then
    let d := Nat.sub v r1
    some (.cons (Nat.mod (Nat.add base (Nat.add lead (Nat.div d 256))) 256)
                (.cons (Nat.mod d 256) tail))
  else
    encodeTagNBodyLarge (Nat.add base (Nat.add lead mbit)) r2 r3 r4 r5 v tail

/-- Fail-closed canonical `Ixon` v5 `TagN(f, flag, value)` encoder matching `Ixon.putTagN`.
    Returns `none` whenever `v ≥ 2^64` so values never silently truncate to `UInt64`. -/
def encodeTagNAcc? (f flag v : Nat) (tail : Wire.ByteList) : Option Wire.ByteList :=
  if Nat.beq f 0 then
    encodeTagNBody 128 64 128 16512 82048 16859264 4311826560 (Nat.mul flag 256) v tail
  else if Nat.beq f 2 then
    encodeTagNBody 32 16 32 4128 69664 16846880 4311814176 (Nat.mul flag 64) v tail
  else
    encodeTagNBody 8 4 8 1032 66568 16843784 4311811080 (Nat.mul flag 16) v tail

@[inline] def encodeTagN0Acc? (v : Nat) (tail : Wire.ByteList) : Option Wire.ByteList :=
  encodeTagNAcc? 0 0 v tail

@[inline] def encodeTagN2Acc? (flag v : Nat) (tail : Wire.ByteList) : Option Wire.ByteList :=
  encodeTagNAcc? 2 flag v tail

@[inline] def encodeTagN4Acc? (flag v : Nat) (tail : Wire.ByteList) : Option Wire.ByteList :=
  encodeTagNAcc? 4 flag v tail

/-- Host convenience wrapper for `encodeTagNAcc?` (returns `.nil` on overflow). -/
@[inline] def encodeTagNAcc (f flag v : Nat) (tail : Wire.ByteList) : Wire.ByteList :=
  match encodeTagNAcc? f flag v tail with
  | some bs => bs
  | none    => .nil

/-- Compare two 32-bit little-endian words by their 4 bytes in wire order (byte 0..3). -/
def u32WireCmp (a b : Nat) : Ordering :=
  let a0 := a % 256; let b0 := b % 256
  if a0 < b0 then .lt else if b0 < a0 then .gt else
  let a1 := (a / 256) % 256; let b1 := (b / 256) % 256
  if a1 < b1 then .lt else if b1 < a1 then .gt else
  let a2 := (a / 65536) % 256; let b2 := (b / 65536) % 256
  if a2 < b2 then .lt else if b2 < a2 then .gt else
  let a3 := (a / 16777216) % 256; let b3 := (b / 16777216) % 256
  if a3 < b3 then .lt else if b3 < a3 then .gt else .eq

/-- Lexicographic 64-byte wire comparison on `DigestWords`, matching `Address.cmpBytes`. -/
def digestWordsWireCmp (a b : DigestWords) : Ordering :=
  match u32WireCmp a.w0 b.w0 with
  | .eq => match u32WireCmp a.w1 b.w1 with
    | .eq => match u32WireCmp a.w2 b.w2 with
      | .eq => match u32WireCmp a.w3 b.w3 with
        | .eq => match u32WireCmp a.w4 b.w4 with
          | .eq => match u32WireCmp a.w5 b.w5 with
            | .eq => match u32WireCmp a.w6 b.w6 with
              | .eq => match u32WireCmp a.w7 b.w7 with
                | .eq => match u32WireCmp a.w8 b.w8 with
                  | .eq => match u32WireCmp a.w9 b.w9 with
                    | .eq => match u32WireCmp a.w10 b.w10 with
                      | .eq => match u32WireCmp a.w11 b.w11 with
                        | .eq => match u32WireCmp a.w12 b.w12 with
                          | .eq => match u32WireCmp a.w13 b.w13 with
                            | .eq => match u32WireCmp a.w14 b.w14 with
                              | .eq => u32WireCmp a.w15 b.w15
                              | o => o
                            | o => o
                          | o => o
                        | o => o
                      | o => o
                    | o => o
                  | o => o
                | o => o
              | o => o
            | o => o
          | o => o
        | o => o
      | o => o
    | o => o
  | o => o

def digestWordsWireLt (a b : DigestWords) : Bool :=
  match digestWordsWireCmp a b with
  | .lt => true
  | _   => false

/-- Lexicographic byte comparison on `Wire.ByteList`, matching `Ix.CompileM.byteArrayCmp`. -/
def byteListWireCmp : Wire.ByteList → Wire.ByteList → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ _ => .lt
  | .cons _ _, .nil => .gt
  | .cons a as, .cons b bs =>
    if a < b then .lt
    else if b < a then .gt
    else byteListWireCmp as bs

def byteListWireLt (a b : Wire.ByteList) : Bool :=
  match byteListWireCmp a b with
  | .lt => true
  | _   => false

/-- Encode a `Nat` as minimal little-endian bytes (`Nat.toBytesLE` matching `Ix.CompileM`:
    `0 ↦ [0x00]`, positive `n` ↦ minimal non-empty LE byte list). -/
def natToBytesLEFuel : Nat → Nat → Wire.ByteList
  | 0, _ => .nil
  | fuel + 1, n =>
    if n < 256 then .cons (Nat.mod n 256) .nil
    else .cons (Nat.mod n 256) (natToBytesLEFuel fuel (Nat.div n 256))

def natToBytesLE (n : Nat) : Wire.ByteList :=
  natToBytesLEFuel (n + 1) n

def symToWire : Sym → Wire.ByteList
  | .nil => .nil
  | .cons b rest => .cons (Nat.mod b 256) (symToWire rest)

/-- Convert 8 little-endian `u32` `DigestWords` back to a 32-byte `Address`. -/
def addressOfDigestWords (d : DigestWords) : Address :=
  ⟨byteListToByteArray (encodeDigestWordsAcc d .nil)⟩

/-! ## Section 2: First-Order `LiteUniv` & Canonical Serialization -/

/-- First-order `Ixon.Univ` IR (using `Nat` instead of `UInt64`). -/
inductive LiteUniv where
  | zero
  | succ (u : LiteUniv)
  | max  (a b : LiteUniv)
  | imax (a b : LiteUniv)
  | var  (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

def LiteUniv.succCount : LiteUniv → Nat
  | .succ u => 1 + u.succCount
  | _       => 0

def LiteUniv.succBase : LiteUniv → LiteUniv
  | .succ u => u.succBase
  | u       => u

def LiteUniv.addSuccs : Nat → LiteUniv → LiteUniv
  | 0, u     => u
  | k + 1, u => .succ (addSuccs k u)

/-- Fail-closed exact `Ixon` v5 `putUniv` wire encoder (matching `IxCK/Ixon/Codec.lean:441-454`). -/
def encodeLiteUnivFuel? : Nat → LiteUniv → Wire.ByteList → Option Wire.ByteList
  | 0, _, _ => none
  | _ + 1, .zero, tail => encodeTagN2Acc? 0 0 tail
  | fuel + 1, .succ inner, tail =>
    let u := LiteUniv.succ inner
    match encodeLiteUnivFuel? fuel u.succBase tail with
    | none => none
    | some t1 => encodeTagN2Acc? 0 u.succCount t1
  | fuel + 1, .max a b, tail =>
    match encodeLiteUnivFuel? fuel b tail with
    | none => none
    | some tb =>
      match encodeLiteUnivFuel? fuel a tb with
      | none => none
      | some tab => encodeTagN2Acc? 1 0 tab
  | fuel + 1, .imax a b, tail =>
    match encodeLiteUnivFuel? fuel b tail with
    | none => none
    | some tb =>
      match encodeLiteUnivFuel? fuel a tb with
      | none => none
      | some tab => encodeTagN2Acc? 2 0 tab
  | _ + 1, .var idx, tail => encodeTagN2Acc? 3 idx tail

def liteUnivDepth : LiteUniv → Nat
  | .zero     => 1
  | .var _    => 1
  | .succ u   => 1 + liteUnivDepth u
  | .max a b  => 1 + Nat.max (liteUnivDepth a) (liteUnivDepth b)
  | .imax a b => 1 + Nat.max (liteUnivDepth a) (liteUnivDepth b)

def encodeLiteUnivAcc? (u : LiteUniv) (tail : Wire.ByteList) : Option Wire.ByteList :=
  encodeLiteUnivFuel? (liteUnivDepth u + 1) u tail

/-- Insert `(idx, off)` into ascending-`idx` sorted variable offset list, max-merging offsets. -/
def insertVarOffset (idx off : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(idx, off)]
  | (i, k) :: rest =>
    if idx < i then (idx, off) :: (i, k) :: rest
    else if Nat.beq idx i then (i, Nat.max k off) :: rest
    else (i, k) :: insertVarOffset idx off rest

def mergeVarOffsets : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | (i, k) :: xs, ys => mergeVarOffsets xs (insertVarOffset i k ys)

def bumpVarOffsets : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, k) :: rest => (i, k + 1) :: bumpVarOffsets rest

/-- Right-nested `max` chain matching `Ixon.CanonUniv.maxChain`. -/
def rightMaxChain : List LiteUniv → LiteUniv
  | [] => .zero
  | [t] => t
  | t :: rest => .max t (rightMaxChain rest)

/-- Emit sorted `(i, k)` variable terms followed by `cRoot` LAST unless absorbed by some `k ≥ cRoot`
    (matching `Ixon.CanonUniv.linearize` in `Ix/IxonUniv.lean:358-385`). -/
def buildFlatMaxTerms (cRoot : Nat) (absorbed : Bool) : List (Nat × Nat) → List LiteUniv
  | [] => if cRoot > 0 && !absorbed then [LiteUniv.addSuccs cRoot .zero] else []
  | (i, k) :: rest =>
    LiteUniv.addSuccs k (.var i) :: buildFlatMaxTerms cRoot (absorbed || Nat.ble cRoot k) rest

/-- Decompose a flat-`max` `LiteUniv` (no `imax` nodes) into `(sortedVarOffsets, cRoot)`. -/
def decomposeFlatMax? : LiteUniv → Option (List (Nat × Nat) × Nat)
  | .zero => some ([], 0)
  | .var i => some ([(i, 0)], 0)
  | .succ u =>
    match decomposeFlatMax? u with
    | none => none
    | some ([], c) => some ([], c + 1)
    | some (vs, c) => some (bumpVarOffsets vs, if c == 0 then 0 else c + 1)
  | .max a b =>
    match decomposeFlatMax? a with
    | none => none
    | some (va, ca) =>
      match decomposeFlatMax? b with
      | none => none
      | some (vb, cb) => some (mergeVarOffsets va vb, Nat.max ca cb)
  | .imax _ _ => none

def rebuildFlatMax (vs : List (Nat × Nat)) (cRoot : Nat) : LiteUniv :=
  rightMaxChain (buildFlatMaxTerms cRoot false vs)

def isSimpleImaxLhsFor (j depth : Nat) : LiteUniv → Bool
  | .zero => true
  | .var i => Nat.ble depth 1 || Nat.beq i j
  | .succ u => isSimpleImaxLhsFor j (depth + 1) u
  | _ => false

/-- Exact fail-closed canonicalizer for `LiteUniv` matching `Ixon.canonUniv` (`Ix/IxonUniv.lean`):
    - Flat `max` of `succ^k zero` and `succ^m (var i)` terms: ascending `var` index order,
      `.succ` kept inside `max`, `cRoot` absorbed when dominated by `m ≥ cRoot`, else emitted LAST,
      right-nested `max` chain.
    - `imax a b`: handles `b = zero`, `b = succ _`, and `b = var j` with simple LHS
      (`imax 0 u = u`, `imax 1 u = u`, `imax u u = u`, `imax (succ^k 0) v`,
      `imax (succ u) v`, and `imax (succ^k u) u`).
    - Nested polymorphic `max`/`imax` patterns (and `imax (succ^k (var i)) (var j)` for `k ≥ 2, i ≠ j`,
      which require explicit `max` terms under Géran `CNorm`) return `none` (fail closed)
      rather than emitting non-canonical wire bytes. -/
def canonLiteUnivMax? (a b : LiteUniv) : Option LiteUniv :=
  match decomposeFlatMax? a with
  | none => none
  | some (va, ca) =>
    match decomposeFlatMax? b with
    | none => none
    | some (vb, cb) => some (rebuildFlatMax (mergeVarOffsets va vb) (Nat.max ca cb))

def canonLiteUniv? : LiteUniv → Option LiteUniv
  | .zero => some .zero
  | .var i => some (.var i)
  | .succ u =>
    match canonLiteUniv? u with
    | none => none
    | some u' =>
      match decomposeFlatMax? u' with
      | some ([], c) => some (LiteUniv.addSuccs (c + 1) .zero)
      | some (vs, c) => some (rebuildFlatMax (bumpVarOffsets vs) (if c == 0 then 0 else c + 1))
      | none => none
  | .max a b =>
    match canonLiteUniv? a with
    | none => none
    | some a' =>
      match canonLiteUniv? b with
      | none => none
      | some b' => canonLiteUnivMax? a' b'
  | .imax a b =>
    match canonLiteUniv? b with
    | none => none
    | some b' =>
      match b' with
      | .zero => some .zero
      | .succ _ =>
        match canonLiteUniv? a with
        | none => none
        | some a' => canonLiteUnivMax? a' b'
      | .var j =>
        match canonLiteUniv? a with
        | none => none
        | some a' =>
          match a' with
          | .zero => some (.var j)
          | .succ .zero => some (.var j)
          | .var i => if Nat.beq i j then some (.var j) else some (.imax (.var i) (.var j))
          | _ =>
            if isSimpleImaxLhsFor j 0 a' then some (.imax a' (.var j))
            else none
      | _ => none

/-- Convert an `Ix.Level` to a canonical `LiteUniv` relative to `lvlParams` (100% first-order). -/
def indexOfName (target : Ix.Name) (idx : Nat) : List Ix.Name → Option Nat
  | [] => none
  | nm :: rest => if nm == target then some idx else indexOfName target (idx + 1) rest

def levelToLiteUniv (lvlParams : List Ix.Name) : Ix.Level → Option LiteUniv
  | .zero _     => some .zero
  | .succ u _   =>
    match levelToLiteUniv lvlParams u with
    | some lu => canonLiteUniv? (.succ lu)
    | none    => none
  | .max a b _  =>
    match levelToLiteUniv lvlParams a with
    | none => none
    | some la =>
      match levelToLiteUniv lvlParams b with
      | none => none
      | some lb => canonLiteUniv? (.max la lb)
  | .imax a b _ =>
    match levelToLiteUniv lvlParams a with
    | none => none
    | some la =>
      match levelToLiteUniv lvlParams b with
      | none => none
      | some lb => canonLiteUniv? (.imax la lb)
  | .param nm _ =>
    match indexOfName nm 0 lvlParams with
    | some i => some (.var i)
    | none   => none
  | .mvar _ _   => none

/-! ## Section 3: First-Order `LiteExpr` & Exact `Ixon` v5 Spine Serialization -/

/-- First-order `Ixon.Expr` IR (zero `UInt64`, zero `Array`, zero sharing). -/
inductive LiteExpr where
  | sort  (uIdx : Nat)
  | var   (idx : Nat)
  | ref   (rIdx : Nat) (uIdxs : List Nat)
  | recur (recIdx : Nat) (uIdxs : List Nat)
  | prj   (tRefIdx fieldIdx : Nat) (val : LiteExpr)
  | str   (rIdx : Nat)
  | nat   (rIdx : Nat)
  | app   (fn arg : LiteExpr)
  | lam   (ty body : LiteExpr)
  | all   (ty body : LiteExpr)
  | letE  (nonDep : Bool) (modeCode : Nat) (ty val body : LiteExpr)
  deriving BEq, Repr, Inhabited

def collectLiteAppArgs : LiteExpr → List LiteExpr → LiteExpr × List LiteExpr
  | .app f a, acc => collectLiteAppArgs f (a :: acc)
  | head, acc     => (head, acc)

def collectLiteLamBinders : LiteExpr → List LiteExpr → List LiteExpr × LiteExpr
  | .lam ty body, revTys => collectLiteLamBinders body (ty :: revTys)
  | body, revTys         => (revTys.reverse, body)

def collectLiteAllBinders : LiteExpr → List LiteExpr → List LiteExpr × LiteExpr
  | .all ty body, revTys => collectLiteAllBinders body (ty :: revTys)
  | body, revTys         => (revTys.reverse, body)

def encodeTagN0ListAcc? : List Nat → Wire.ByteList → Option Wire.ByteList
  | [], tail      => some tail
  | x :: xs, tail =>
    match encodeTagN0ListAcc? xs tail with
    | none => none
    | some t1 => encodeTagN0Acc? x t1

def liteExprNodes : LiteExpr → Nat
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .str _ | .nat _ => 1
  | .prj _ _ v => 1 + liteExprNodes v
  | .app f a | .lam f a | .all f a => 1 + liteExprNodes f + liteExprNodes a
  | .letE _ _ t v b => 1 + liteExprNodes t + liteExprNodes v + liteExprNodes b

/-- Fail-closed exact `Ixon` v5 `putExpr` wire encoder (matching `IxCK/Ixon/Codec.lean:680-719`,
    100% first-order, single structural `Nat.rec`, zero `let rec` / `_mutual` / `WellFounded.fix`). -/
def encodeLiteExprListFuel? : Nat → List LiteExpr → Wire.ByteList → Option Wire.ByteList
  | 0, _, _ => none
  | _, [], tail => some tail
  | fuel + 1, e :: rest, tail =>
    match encodeLiteExprListFuel? fuel rest tail with
    | none => none
    | some tRest =>
      match e with
      | .sort idx => encodeTagN4Acc? 0x0 idx tRest
      | .var idx  => encodeTagN4Acc? 0x1 idx tRest
      | .ref rIdx uIdxs =>
        match encodeTagN0ListAcc? uIdxs tRest with
        | none => none
        | some t1 =>
          match encodeTagN0Acc? rIdx t1 with
          | none => none
          | some t2 => encodeTagN4Acc? 0x2 uIdxs.length t2
      | .recur recIdx uIdxs =>
        match encodeTagN0ListAcc? uIdxs tRest with
        | none => none
        | some t1 =>
          match encodeTagN0Acc? recIdx t1 with
          | none => none
          | some t2 => encodeTagN4Acc? 0x3 uIdxs.length t2
      | .prj tRefIdx fieldIdx val =>
        match encodeLiteExprListFuel? fuel [val] tRest with
        | none => none
        | some t1 =>
          match encodeTagN0Acc? tRefIdx t1 with
          | none => none
          | some t2 => encodeTagN4Acc? 0x4 fieldIdx t2
      | .str rIdx => encodeTagN4Acc? 0x5 rIdx tRest
      | .nat rIdx => encodeTagN4Acc? 0x6 rIdx tRest
      | .app f a =>
        let (head, args) := collectLiteAppArgs (.app f a) []
        match encodeLiteExprListFuel? fuel (head :: args) tRest with
        | none => none
        | some t1 => encodeTagN4Acc? 0x7 args.length t1
      | .lam ty body =>
        let (tys, inner) := collectLiteLamBinders (.lam ty body) []
        match encodeLiteExprListFuel? fuel (tys ++ [inner]) tRest with
        | none => none
        | some t1 => encodeTagN4Acc? 0x8 tys.length t1
      | .all ty body =>
        let (tys, inner) := collectLiteAllBinders (.all ty body) []
        match encodeLiteExprListFuel? fuel (tys ++ [inner]) tRest with
        | none => none
        | some t1 => encodeTagN4Acc? 0x9 tys.length t1
      | .letE nonDep modeCode ty val body =>
        let hdr := (if nonDep then 1 else 0) + 2 * modeCode
        match encodeLiteExprListFuel? fuel [ty, val, body] tRest with
        | none => none
        | some t1 => encodeTagN4Acc? 0xA hdr t1

def encodeLiteExprAcc? (e : LiteExpr) (tail : Wire.ByteList) : Option Wire.ByteList :=
  encodeLiteExprListFuel? (Nat.add (Nat.mul (liteExprNodes e) 4) 16) [e] tail

/-! ## Section 4: First-Order Table Preseeding & `Ix.Expr → LiteExpr` Lowering -/

def lookupNameAddr (target : Ix.Name) : List (Ix.Name × DigestWords) → Option DigestWords
  | [] => none
  | (nm, a) :: rest => if nm == target then some a else lookupNameAddr target rest

def lookupMutIdx (target : Ix.Name) : List (Ix.Name × Nat) → Option Nat
  | [] => none
  | (nm, i) :: rest => if nm == target then some i else lookupMutIdx target rest

/-- Insert a `DigestWords` into a canonically wire-sorted, deduplicated list. -/
def insertSortedDigest (a : DigestWords) : List DigestWords → List DigestWords
  | [] => [a]
  | x :: xs =>
    match digestWordsWireCmp a x with
    | .lt => a :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedDigest a xs

/-- Insert a `(wireBytes, LiteUniv)` pair into a wire-sorted, deduplicated table. -/
def insertSortedUniv (key : Wire.ByteList) (u : LiteUniv) :
    List (Wire.ByteList × LiteUniv) → List (Wire.ByteList × LiteUniv)
  | [] => [(key, u)]
  | (kx, ux) :: xs =>
    match byteListWireCmp key kx with
    | .lt => (key, u) :: (kx, ux) :: xs
    | .eq => (kx, ux) :: xs
    | .gt => (kx, ux) :: insertSortedUniv key u xs

def lookupDigestIdx (target : DigestWords) (idx : Nat) : List DigestWords → Option Nat
  | [] => none
  | x :: xs => if digestWordsEq target x then some idx else lookupDigestIdx target (idx + 1) xs

def lookupUnivIdx (target : LiteUniv) (idx : Nat) : List (Wire.ByteList × LiteUniv) → Option Nat
  | [] => none
  | (_, u) :: xs => if u == target then some idx else lookupUnivIdx target (idx + 1) xs

structure LiteTables where
  refs  : List DigestWords
  univs : List (Wire.ByteList × LiteUniv)
  blobs : List (DigestWords × Wire.ByteList)

def LiteTables.empty : LiteTables := { refs := [], univs := [], blobs := [] }

def insertBlobUnique (addr : DigestWords) (bs : Wire.ByteList) :
    List (DigestWords × Wire.ByteList) → List (DigestWords × Wire.ByteList)
  | [] => [(addr, bs)]
  | (a, b) :: rest =>
    if digestWordsEq addr a then (a, b) :: rest
    else (a, b) :: insertBlobUnique addr bs rest

def addLevelListToTables (lvlParams : List Ix.Name) :
    List Ix.Level → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | l :: ls, tbl =>
    match levelToLiteUniv lvlParams l with
    | none => .error (str% "IxonLite: unsupported or unresolved universe level")
    | some cu =>
      match encodeLiteUnivAcc? cu .nil with
      | none => .error (str% "IxonLite: universe TagN exceeds UInt64 range")
      | some key =>
        addLevelListToTables lvlParams ls { tbl with univs := insertSortedUniv key cu tbl.univs }

/-! ### First-Order `ix.contract` Metadata Decoder (Zero `Lean.Name` / `Array.forIn'`) -/

def ixContractKey : Ix.Name := Name.mkStr2 (str% "ix") (str% "contract")
def ixContractKindKey : Ix.Name := Name.mkStr ixContractKey (str% "kind")
def ixContractCodeKey : Ix.Name := Name.mkStr ixContractKey (str% "code")

def nameHasContractPrefix : Ix.Name → Bool
  | .anonymous _ => false
  | n@(.str pre _ _) => if n == ixContractKey then true else nameHasContractPrefix pre
  | .num pre _ _ => nameHasContractPrefix pre

def kvHasContractMeta : List (Ix.Name × Ix.DataValue) → Bool
  | [] => false
  | (nm, _) :: rest => if nameHasContractPrefix nm then true else kvHasContractMeta rest

def readContractFieldsLoop :
    List (Ix.Name × Ix.DataValue) → Option Nat → Option Nat → Option Nat →
    Except String (Nat × Nat)
  | [], ver?, kind?, code? =>
    match ver?, kind?, code? with
    | some v, some k, some c =>
      if Nat.beq v 4 then
        if Nat.blt c 256 then .ok (k, c)
        else .error (str% "IxonLite: reserved semantic contract bits")
      else .error (str% "IxonLite: unsupported semantic contract version")
    | some _, _, _ => .error (str% "IxonLite: unsupported semantic contract version")
    | _, _, _ => .error (str% "IxonLite: missing semantic contract field")
  | (nm, val) :: rest, ver?, kind?, code? =>
    match val with
    | .ofNat n =>
      if nm == ixContractKey && ver?.isNone then
        readContractFieldsLoop rest (some n) kind? code?
      else if nm == ixContractKindKey && kind?.isNone then
        readContractFieldsLoop rest ver? (some n) code?
      else if nm == ixContractCodeKey && code?.isNone then
        readContractFieldsLoop rest ver? kind? (some n)
      else
        .error (str% "IxonLite: unknown or duplicate semantic contract field")
    | _ => .error (str% "IxonLite: semantic contract fields must be natural numbers")

def readContractLite (data : Array (Ix.Name × Ix.DataValue)) : Except String (Nat × Nat) :=
  if !Nat.beq data.size 3 then .error (str% "IxonLite: malformed semantic contract frame")
  else readContractFieldsLoop data.toList none none none

/-- Pass 1: collect canonically sorted `refs` and `univs` tables across an `Ix.Expr`. -/
def collectExprTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : Ix.Expr → LiteTables → Except String LiteTables
  | .bvar _ _, tbl => .ok tbl
  | .sort lvl _, tbl => addLevelListToTables lvlParams [lvl] tbl
  | .const nm lvls _, tbl =>
    match addLevelListToTables lvlParams lvls.toList tbl with
    | .error e => .error e
    | .ok tbl1 =>
      match lookupMutIdx nm mutCtx with
      | some _ => .ok tbl1
      | none =>
        match lookupNameAddr nm addrEnv with
        | some a => .ok { tbl1 with refs := insertSortedDigest a tbl1.refs }
        | none   => .error (str% "IxonLite: unresolved constant reference")
  | .app fn arg _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams fn tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams arg tbl1
  | .lam _ ty body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl1
  | .forallE _ ty body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl1
  | .letE _ ty val body _ _, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams ty tbl with
    | .error e => .error e
    | .ok tbl1 =>
      match collectExprTablesLite hashWords addrEnv mutCtx lvlParams val tbl1 with
      | .error e => .error e
      | .ok tbl2 => collectExprTablesLite hashWords addrEnv mutCtx lvlParams body tbl2
  | .lit (.natVal n) _, tbl =>
    let bs := natToBytesLE n
    let a := hashWords bs
    .ok { tbl with refs := insertSortedDigest a tbl.refs, blobs := insertBlobUnique a bs tbl.blobs }
  | .lit (.strVal s) _, tbl =>
    let bs := symToWire (Sym.ofString s)
    let a := hashWords bs
    .ok { tbl with refs := insertSortedDigest a tbl.refs, blobs := insertBlobUnique a bs tbl.blobs }
  | .proj typeName _ struct _, tbl =>
    match lookupNameAddr typeName addrEnv with
    | none => .error (str% "IxonLite: unresolved projection type")
    | some a =>
      let tbl1 := { tbl with refs := insertSortedDigest a tbl.refs }
      collectExprTablesLite hashWords addrEnv mutCtx lvlParams struct tbl1
  | .mdata kvData inner _, tbl =>
    if kvHasContractMeta kvData.toList then
      collectExprTablesLite hashWords addrEnv mutCtx lvlParams inner tbl
    else
      .error (str% "IxonLite: non-contract metadata is outside E12-lite")
  | .fvar _ _, _ => .error (str% "IxonLite: free variable in constant")
  | .mvar _ _, _ => .error (str% "IxonLite: metavariable in constant")

/-- Lower a list of `Ix.Level`s into `univs` table indices. -/
def lowerLevelsLite (lvlParams : List Ix.Name) (univs : List (Wire.ByteList × LiteUniv)) :
    List Ix.Level → Except String (List Nat)
  | [] => .ok []
  | l :: ls =>
    match levelToLiteUniv lvlParams l with
    | none => .error (str% "IxonLite: unsupported or unresolved universe level")
    | some cu =>
      match lookupUnivIdx cu 0 univs with
      | none => .error (str% "IxonLite: missing universe table entry")
      | some i =>
        match lowerLevelsLite lvlParams univs ls with
        | .error e => .error e
        | .ok rest => .ok (i :: rest)

def applyContractLiteToExpr (cKind cCode : Nat) (lowered : LiteExpr) : Except String LiteExpr :=
  if Nat.beq cKind 2 then
    if !Nat.ble cCode 7 then
      .error (str% "IxonLite: reserved letE semantic contract bits")
    else
      match lowered with
      | .letE nonDep _ lt lv lb => .ok (.letE nonDep cCode lt lv lb)
      | _ => .error (str% "IxonLite: letE semantic contract on non-let expression")
  else if Nat.beq cKind 0 then
    match lowered with
    | .lam _ _ =>
      if Nat.beq cCode 0 then .ok lowered
      else .error (str% "IxonLite: non-ordinary lam contract is outside E12-lite")
    | _ => .error (str% "IxonLite: lam semantic contract on non-lam expression")
  else if Nat.beq cKind 1 then
    match lowered with
    | .all _ _ =>
      if Nat.beq cCode 0 then .ok lowered
      else .error (str% "IxonLite: non-ordinary all contract is outside E12-lite")
    | _ => .error (str% "IxonLite: all semantic contract on non-forall expression")
  else if Nat.beq cKind 3 then
    match lowered with
    | .all _ _ =>
      if Nat.beq cCode 0 then .ok lowered
      else .error (str% "IxonLite: non-ordinary field contract is outside E12-lite")
    | _ => .error (str% "IxonLite: field semantic contract on non-forall expression")
  else if Nat.beq cKind 4 then
    if Nat.beq cCode 0 then .ok lowered
    else .error (str% "IxonLite: non-zero defAsserts contract is outside E12-lite")
  else
    .error (str% "IxonLite: invalid semantic contract kind")

/-- Pass 2: lower `Ix.Expr` into `LiteExpr` against preseeded `(refs, univs)`. -/
def lowerExprLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) : Ix.Expr → Except String LiteExpr
  | .bvar idx _ => .ok (.var idx)
  | .sort lvl _ =>
    match lowerLevelsLite lvlParams tbl.univs [lvl] with
    | .ok [uIdx] => .ok (.sort uIdx)
    | .error e   => .error e
    | _          => .error (str% "IxonLite: unexpected sort level list")
  | .const nm lvls _ =>
    match lowerLevelsLite lvlParams tbl.univs lvls.toList with
    | .error e => .error e
    | .ok uIdxs =>
      match lookupMutIdx nm mutCtx with
      | some recIdx => .ok (.recur recIdx uIdxs)
      | none =>
        match lookupNameAddr nm addrEnv with
        | none => .error (str% "IxonLite: unresolved constant reference")
        | some a =>
          match lookupDigestIdx a 0 tbl.refs with
          | none => .error (str% "IxonLite: missing ref table entry")
          | some rIdx => .ok (.ref rIdx uIdxs)
  | .app fn arg _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl fn with
    | .error e => .error e
    | .ok lf =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl arg with
      | .error e => .error e
      | .ok la => .ok (.app lf la)
  | .lam _ ty body _ _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
      | .error e => .error e
      | .ok lb => .ok (.lam lt lb)
  | .forallE _ ty body _ _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
      | .error e => .error e
      | .ok lb => .ok (.all lt lb)
  | .letE _ ty val body nonDep _ =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl ty with
    | .error e => .error e
    | .ok lt =>
      match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl val with
      | .error e => .error e
      | .ok lv =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl body with
        | .error e => .error e
        | .ok lb => .ok (.letE nonDep 0 lt lv lb)
  | .lit (.natVal n) _ =>
    let a := hashWords (natToBytesLE n)
    match lookupDigestIdx a 0 tbl.refs with
    | none => .error (str% "IxonLite: missing nat literal ref")
    | some rIdx => .ok (.nat rIdx)
  | .lit (.strVal s) _ =>
    let a := hashWords (symToWire (Sym.ofString s))
    match lookupDigestIdx a 0 tbl.refs with
    | none => .error (str% "IxonLite: missing string literal ref")
    | some rIdx => .ok (.str rIdx)
  | .proj typeName fieldIdx struct _ =>
    match lookupNameAddr typeName addrEnv with
    | none => .error (str% "IxonLite: unresolved projection type")
    | some a =>
      match lookupDigestIdx a 0 tbl.refs with
      | none => .error (str% "IxonLite: missing projection type ref")
      | some rIdx =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl struct with
        | .error e => .error e
        | .ok ls => .ok (.prj rIdx fieldIdx ls)
  | .mdata kvData inner _ =>
    if kvHasContractMeta kvData.toList then
      match readContractLite kvData with
      | .error msg => .error msg
      | .ok (cKind, cCode) =>
        match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl inner with
        | .error e => .error e
        | .ok lowered => applyContractLiteToExpr cKind cCode lowered
    else
      .error (str% "IxonLite: non-contract metadata is outside E12-lite")
  | .fvar _ _ => .error (str% "IxonLite: free variable in constant")
  | .mvar _ _ => .error (str% "IxonLite: metavariable in constant")

/-! ## Section 5: Canonical `Ixon.Constant` Wire Assembly -/

def encodeDigestListAcc : List DigestWords → Wire.ByteList → Wire.ByteList
  | [], tail      => tail
  | d :: ds, tail => encodeDigestWordsAcc d (encodeDigestListAcc ds tail)

def encodeUnivTableAcc? : List (Wire.ByteList × LiteUniv) → Wire.ByteList → Option Wire.ByteList
  | [], tail           => some tail
  | (_, u) :: us, tail =>
    match encodeUnivTableAcc? us tail with
    | none => none
    | some t1 => encodeLiteUnivAcc? u t1

/-- Fail-closed trailer with canonical `sharing = []`, `refs`, `univs`, and `binders = []`
    (matching `Ixon.putConstant` with `binderData := false`, `sharing := #[]`). -/
def encodeConstantTrailer? (tbl : LiteTables) : Option Wire.ByteList :=
  match encodeTagN0Acc? 0 .nil with
  | none => none
  | some t0 =>
    match encodeUnivTableAcc? tbl.univs t0 with
    | none => none
    | some t1 =>
      match encodeTagN0Acc? tbl.univs.length t1 with
      | none => none
      | some t2 =>
        let t3 := encodeDigestListAcc tbl.refs t2
        match encodeTagN0Acc? tbl.refs.length t3 with
        | none => none
        | some t4 => encodeTagN0Acc? 0 t4

/-- Append `b` onto `a` (small helper for constant trailers). -/
def byteListAppend : Wire.ByteList → Wire.ByteList → Wire.ByteList
  | .nil, b      => b
  | .cons x a, b => .cons x (byteListAppend a b)

/-- Pack `DefKind` + `DefinitionSafety` + `asserts = 0` into the definition flags byte
    (matching `IxCK/Ixon/Codec.lean:916-929`). -/
def packDefFlagsLite (kindCode : Nat) (safety : Lean.DefinitionSafety) : Nat :=
  let s : Nat := match safety with | .unsafe => 0 | .safe => 1 | .partial => 2
  kindCode * 4 + s

def encodeDefInfoAcc? (flags lvls : Nat) (typ val : LiteExpr) (tail : Wire.ByteList) :
    Option Wire.ByteList :=
  match encodeLiteExprAcc? val tail with
  | none => none
  | some t1 =>
    match encodeLiteExprAcc? typ t1 with
    | none => none
    | some t2 =>
      match encodeTagN0Acc? lvls t2 with
      | none => none
      | some t3 => encodeTagN4Acc? 0xD 0 (.cons (Nat.mod flags 256) t3)

def encodeAxiomInfoAcc? (isUnsafe : Bool) (lvls : Nat) (typ : LiteExpr) (tail : Wire.ByteList) :
    Option Wire.ByteList :=
  match encodeLiteExprAcc? typ tail with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? lvls t1 with
    | none => none
    | some t2 => encodeTagN4Acc? 0xD 2 (.cons (if isUnsafe then 1 else 0) t2)

def encodeQuotInfoAcc? (kind : Lean.QuotKind) (lvls : Nat) (typ : LiteExpr) (tail : Wire.ByteList) :
    Option Wire.ByteList :=
  let k : Nat := match kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
  match encodeLiteExprAcc? typ tail with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? lvls t1 with
    | none => none
    | some t2 => encodeTagN4Acc? 0xD 3 (.cons (Nat.mod k 256) t2)

structure LiteCtor where
  isUnsafe : Bool
  lvls     : Nat
  cidx     : Nat
  params   : Nat
  fields   : Nat
  typ      : LiteExpr

def encodeLiteCtorAcc? (c : LiteCtor) (tail : Wire.ByteList) : Option Wire.ByteList :=
  let flags : Nat := if c.isUnsafe then 1 else 0
  match encodeLiteExprAcc? c.typ tail with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? c.fields t1 with
    | none => none
    | some t2 =>
      match encodeTagN0Acc? c.params t2 with
      | none => none
      | some t3 =>
        match encodeTagN0Acc? c.cidx t3 with
        | none => none
        | some t4 =>
          match encodeTagN0Acc? c.lvls t4 with
          | none => none
          | some t5 => some (.cons (Nat.mod flags 256) t5)

def encodeLiteCtorListAcc? : List LiteCtor → Wire.ByteList → Option Wire.ByteList
  | [], tail      => some tail
  | c :: cs, tail =>
    match encodeLiteCtorListAcc? cs tail with
    | none => none
    | some t1 => encodeLiteCtorAcc? c t1

/-- Encode a standalone non-mutual inductive block `.muts #[.indc ind]` matching `Ix.CompileM`. -/
def encodeMutInductiveInfoAcc? (isUnsafe : Bool) (lvls params indices : Nat)
    (typ : LiteExpr) (ctors : List LiteCtor) (tail : Wire.ByteList) : Option Wire.ByteList :=
  match encodeLiteCtorListAcc? ctors tail with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? ctors.length t1 with
    | none => none
    | some t2 =>
      match encodeLiteExprAcc? typ t2 with
      | none => none
      | some t3 =>
        match encodeTagN0Acc? indices t3 with
        | none => none
        | some t4 =>
          match encodeTagN0Acc? params t4 with
          | none => none
          | some t5 =>
            match encodeTagN0Acc? lvls t5 with
            | none => none
            | some t6 =>
              encodeTagN4Acc? 0xC 1 (.cons 1 (.cons (if isUnsafe then 1 else 0) t6))

/-- Empty-table trailer for projection constants (`.iPrj` / `.cPrj` / `.rPrj` / `.dPrj`). -/
def emptyConstTrailer : Wire.ByteList :=
  .cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))

/-- Encode `.iPrj ⟨idx, block⟩` full `Ixon.Constant`. -/
def encodeIndProjConst? (idx : Nat) (block : DigestWords) : Option Wire.ByteList :=
  match encodeTagN0Acc? idx (encodeDigestWordsAcc block emptyConstTrailer) with
  | none => none
  | some t1 => encodeTagN4Acc? 0xD 6 t1

/-- Encode `.cPrj ⟨idx, cidx, block⟩` full `Ixon.Constant`. -/
def encodeCtorProjConst? (idx cidx : Nat) (block : DigestWords) : Option Wire.ByteList :=
  match encodeTagN0Acc? cidx (encodeDigestWordsAcc block emptyConstTrailer) with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? idx t1 with
    | none => none
    | some t2 => encodeTagN4Acc? 0xD 4 t2

structure LiteRecRule where
  fields : Nat
  rhs    : LiteExpr

def encodeLiteRecRulesAcc? : List LiteRecRule → Wire.ByteList → Option Wire.ByteList
  | [], tail      => some tail
  | r :: rs, tail =>
    match encodeLiteRecRulesAcc? rs tail with
    | none => none
    | some t1 =>
      match encodeLiteExprAcc? r.rhs t1 with
      | none => none
      | some t2 => encodeTagN0Acc? r.fields t2

def encodeRecursorInfoAcc? (k isUnsafe : Bool) (lvls params indices motives minors : Nat)
    (typ : LiteExpr) (rules : List LiteRecRule) (tail : Wire.ByteList) : Option Wire.ByteList :=
  let flags : Nat := (if k then 1 else 0) + (if isUnsafe then 2 else 0)
  match encodeLiteRecRulesAcc? rules tail with
  | none => none
  | some t1 =>
    match encodeTagN0Acc? rules.length t1 with
    | none => none
    | some t2 =>
      match encodeLiteExprAcc? typ t2 with
      | none => none
      | some t3 =>
        match encodeTagN0Acc? minors t3 with
        | none => none
        | some t4 =>
          match encodeTagN0Acc? motives t4 with
          | none => none
          | some t5 =>
            match encodeTagN0Acc? indices t5 with
            | none => none
            | some t6 =>
              match encodeTagN0Acc? params t6 with
              | none => none
              | some t7 =>
                match encodeTagN0Acc? lvls t7 with
                | none => none
                | some t8 => encodeTagN4Acc? 0xD 1 (.cons (Nat.mod flags 256) t8)

/-! ## Section 6: Closed Module Compiler (`IxElabEnv → IxonLiteEnv`) -/

/-- Inert Lean axiom names (`Ix.Kernel.Role.inert`: `sorryAx`, `Lean.trustCompiler`,
    `Lean.ofReduceBool`, `Lean.ofReduceNat`). Excluded along with all transitive users from
    `IxonLiteEnv.claimable`, matching `IxVM.ClaimHarness.claimableConsts`. -/
def isInertAxiomName (nm : Ix.Name) : Bool :=
  nm == Name.simple (str% "sorryAx") ||
  nm == Name.mkStr2 (str% "Lean") (str% "trustCompiler") ||
  nm == Name.mkStr2 (str% "Lean") (str% "ofReduceBool") ||
  nm == Name.mkStr2 (str% "Lean") (str% "ofReduceNat")

def digestInList (target : DigestWords) : List DigestWords → Bool
  | [] => false
  | d :: rest => digestWordsEq d target || digestInList target rest

def anyDigestInLoop (inert : List DigestWords) : List DigestWords → Bool
  | [] => false
  | r :: rest => digestInList r inert || anyDigestInLoop inert rest

def anyDigestIn (refs inert : List DigestWords) : Bool :=
  match inert with
  | [] => false
  | _ => anyDigestInLoop inert refs

/-- Output of `E12-lite` compilation: canonical `Ixon` v5 constant bytes, name bindings,
    inert-axiom taint set, and literal blobs — ready to decode via `Ixon.deConstantExact`
    or check in `IxVM`. -/
structure IxonLiteEnv where
  /-- Emitted `(addr, rawIxonConstantBytes)` pairs in compilation order. -/
  consts   : List (DigestWords × Wire.ByteList)
  /-- Safe/non-partial/non-inert constant addresses eligible for `Ix.Claim.checkEnv` (`AssumptionTree`). -/
  claimable : List DigestWords
  /-- Inert axioms (`sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`)
      and all constants that transitively reference them. -/
  inert    : List DigestWords
  /-- Named declaration bindings `(name, addr)` in elaboration order. -/
  named    : List (Ix.Name × DigestWords)
  /-- Literal blobs `(addr, rawBytes)` referenced by `.nat` / `.str` expressions. -/
  blobs    : List (DigestWords × Wire.ByteList)

def IxonLiteEnv.empty : IxonLiteEnv :=
  { consts := [], claimable := [], inert := [], named := [], blobs := [] }

def mergeBlobs (src dst : List (DigestWords × Wire.ByteList)) :
    List (DigestWords × Wire.ByteList) :=
  match src with
  | [] => dst
  | (a, b) :: rest => mergeBlobs rest (insertBlobUnique a b dst)

def collectIndCtors (env : IxElabEnv) : List Ix.Name → Except String (List Ix.ConstructorVal)
  | [] => .ok []
  | nm :: rest =>
    match env.find? nm with
    | some (.ctorInfo cval) =>
      match collectIndCtors env rest with
      | .error e => .error e
      | .ok cs   => .ok (cval :: cs)
    | _ => .error (str% "IxonLite: missing constructor for inductive")

def buildIndMutCtx (indName : Ix.Name) (ctors : List Ix.ConstructorVal) : List (Ix.Name × Nat) :=
  let rec go (idx : Nat) : List Ix.ConstructorVal → List (Ix.Name × Nat)
    | [] => []
    | c :: rest => (c.cnst.name, idx) :: go (idx + 1) rest
  (indName, 0) :: go 1 ctors

def collectCtorTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : List Ix.ConstructorVal → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | c :: rest, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams c.cnst.type tbl with
    | .error e => .error e
    | .ok tbl1 => collectCtorTablesLite hashWords addrEnv mutCtx lvlParams rest tbl1

def lowerCtorsLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) :
    List Ix.ConstructorVal → Except String (List LiteCtor)
  | [] => .ok []
  | c :: rest =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl c.cnst.type with
    | .error e => .error e
    | .ok lt =>
      match lowerCtorsLite hashWords addrEnv mutCtx lvlParams tbl rest with
      | .error e => .error e
      | .ok ls =>
        .ok ({ isUnsafe := c.isUnsafe
               lvls := c.cnst.levelParams.size
               cidx := c.cidx
               params := c.numParams
               fields := c.numFields
               typ := lt } :: ls)

def addCtorProjsLite (hashWords : Wire.ByteList → DigestWords) (blockAddr : DigestWords)
    (isSafe usesInert : Bool) (cidx : Nat) :
    List Ix.ConstructorVal → IxonLiteEnv → Except String IxonLiteEnv
  | [], acc => .ok acc
  | c :: rest, acc =>
    match encodeCtorProjConst? 0 cidx blockAddr with
    | none => .error (str% "IxonLite: constructor projection TagN exceeds UInt64 range")
    | some pBytes =>
      let pAddr := hashWords pBytes
      let acc1 : IxonLiteEnv := {
        consts := (pAddr, pBytes) :: acc.consts
        claimable := if isSafe && !usesInert then pAddr :: acc.claimable else acc.claimable
        inert := if usesInert then pAddr :: acc.inert else acc.inert
        named := (c.cnst.name, pAddr) :: acc.named
        blobs := acc.blobs
      }
      addCtorProjsLite hashWords blockAddr isSafe usesInert (cidx + 1) rest acc1

def collectRecRuleTablesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) : List Ix.RecursorRule → LiteTables → Except String LiteTables
  | [], tbl => .ok tbl
  | r :: rest, tbl =>
    match collectExprTablesLite hashWords addrEnv mutCtx lvlParams r.rhs tbl with
    | .error e => .error e
    | .ok tbl1 => collectRecRuleTablesLite hashWords addrEnv mutCtx lvlParams rest tbl1

def lowerRecRulesLite (hashWords : Wire.ByteList → DigestWords)
    (addrEnv : List (Ix.Name × DigestWords)) (mutCtx : List (Ix.Name × Nat))
    (lvlParams : List Ix.Name) (tbl : LiteTables) :
    List Ix.RecursorRule → Except String (List LiteRecRule)
  | [] => .ok []
  | r :: rest =>
    match lowerExprLite hashWords addrEnv mutCtx lvlParams tbl r.rhs with
    | .error e => .error e
    | .ok lr =>
      match lowerRecRulesLite hashWords addrEnv mutCtx lvlParams tbl rest with
      | .error e => .error e
      | .ok ls   => .ok ({ fields := r.nfields, rhs := lr } :: ls)

/-- Shared helper for `.defnInfo`, `.thmInfo`, and `.opaqueInfo` in `E12-lite`. -/
def compileDefLikeLiteWith (hashWords : Wire.ByteList → DigestWords)
    (acc : IxonLiteEnv) (nm : Ix.Name) (lvls : List Ix.Name) (ty val : Ix.Expr)
    (kindTag : Nat) (safety : Lean.DefinitionSafety) (isSafe : Bool) :
    Except String IxonLiteEnv :=
  let mutCtx := [(nm, 0)]
  match collectExprTablesLite hashWords acc.named mutCtx lvls ty LiteTables.empty with
  | .error e => .error e
  | .ok tbl0 =>
    match collectExprTablesLite hashWords acc.named mutCtx lvls val tbl0 with
    | .error e => .error e
    | .ok tbl =>
      match lowerExprLite hashWords acc.named mutCtx lvls tbl ty with
      | .error e => .error e
      | .ok lt =>
        match lowerExprLite hashWords acc.named mutCtx lvls tbl val with
        | .error e => .error e
        | .ok lv =>
          let flags := packDefFlagsLite kindTag safety
          match encodeConstantTrailer? tbl with
          | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
          | some tr =>
            match encodeDefInfoAcc? flags lvls.length lt lv tr with
            | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
            | some bytes =>
              let addr := hashWords bytes
              let usesInert := anyDigestIn tbl.refs acc.inert
              .ok {
                consts := (addr, bytes) :: acc.consts
                claimable := if isSafe && !usesInert then addr :: acc.claimable else acc.claimable
                inert := if usesInert then addr :: acc.inert else acc.inert
                named := (nm, addr) :: acc.named
                blobs := mergeBlobs tbl.blobs acc.blobs
              }

def compileAxiomLiteWith (hashWords : Wire.ByteList → DigestWords)
    (acc : IxonLiteEnv) (nm : Ix.Name) (a : Ix.AxiomVal) : Except String IxonLiteEnv :=
  let lvls := a.cnst.levelParams.toList
  let mutCtx := [(nm, 0)]
  match collectExprTablesLite hashWords acc.named mutCtx lvls a.cnst.type LiteTables.empty with
  | .error e => .error e
  | .ok tbl =>
    match lowerExprLite hashWords acc.named mutCtx lvls tbl a.cnst.type with
    | .error e => .error e
    | .ok lt =>
      match encodeConstantTrailer? tbl with
      | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
      | some tr =>
        match encodeAxiomInfoAcc? a.isUnsafe lvls.length lt tr with
        | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
        | some bytes =>
          let addr := hashWords bytes
          let usesInert := isInertAxiomName nm || anyDigestIn tbl.refs acc.inert
          .ok {
            consts := (addr, bytes) :: acc.consts
            claimable := if !a.isUnsafe && !usesInert then addr :: acc.claimable else acc.claimable
            inert := if usesInert then addr :: acc.inert else acc.inert
            named := (nm, addr) :: acc.named
            blobs := mergeBlobs tbl.blobs acc.blobs
          }

def compileQuotLiteWith (hashWords : Wire.ByteList → DigestWords)
    (acc : IxonLiteEnv) (nm : Ix.Name) (q : Ix.QuotVal) : Except String IxonLiteEnv :=
  let lvls := q.cnst.levelParams.toList
  let mutCtx := [(nm, 0)]
  match collectExprTablesLite hashWords acc.named mutCtx lvls q.cnst.type LiteTables.empty with
  | .error e => .error e
  | .ok tbl =>
    match lowerExprLite hashWords acc.named mutCtx lvls tbl q.cnst.type with
    | .error e => .error e
    | .ok lt =>
      match encodeConstantTrailer? tbl with
      | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
      | some tr =>
        match encodeQuotInfoAcc? q.kind lvls.length lt tr with
        | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
        | some bytes =>
          let addr := hashWords bytes
          let usesInert := anyDigestIn tbl.refs acc.inert
          .ok {
            consts := (addr, bytes) :: acc.consts
            claimable := if !usesInert then addr :: acc.claimable else acc.claimable
            inert := if usesInert then addr :: acc.inert else acc.inert
            named := (nm, addr) :: acc.named
            blobs := mergeBlobs tbl.blobs acc.blobs
          }

def compileInductLiteWith (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) (acc : IxonLiteEnv) (nm : Ix.Name) (ind : Ix.InductiveVal) :
    Except String IxonLiteEnv :=
  if ind.all.size > 1 || ind.numNested > 0 || ind.isReflexive then
    .error (str% "IxonLite: mutual, nested, or reflexive inductive blocks are outside E12-lite")
  else
    match collectIndCtors env ind.ctors.toList with
    | .error e => .error e
    | .ok ctorVals =>
      let lvls := ind.cnst.levelParams.toList
      let mutCtx := buildIndMutCtx nm ctorVals
      match collectExprTablesLite hashWords acc.named mutCtx lvls ind.cnst.type LiteTables.empty with
      | .error e => .error e
      | .ok tbl0 =>
        match collectCtorTablesLite hashWords acc.named mutCtx lvls ctorVals tbl0 with
        | .error e => .error e
        | .ok tbl =>
          match lowerExprLite hashWords acc.named mutCtx lvls tbl ind.cnst.type with
          | .error e => .error e
          | .ok lIndTy =>
            match lowerCtorsLite hashWords acc.named mutCtx lvls tbl ctorVals with
            | .error e => .error e
            | .ok lCtors =>
              match encodeConstantTrailer? tbl with
              | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
              | some tr =>
                match encodeMutInductiveInfoAcc? ind.isUnsafe lvls.length ind.numParams ind.numIndices
                        lIndTy lCtors tr with
                | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
                | some blockBytes =>
                  let blockAddr := hashWords blockBytes
                  match encodeIndProjConst? 0 blockAddr with
                  | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
                  | some indProjBytes =>
                    let indProjAddr := hashWords indProjBytes
                    let isSafe := !ind.isUnsafe
                    let usesInert := anyDigestIn tbl.refs acc.inert
                    let acc1 : IxonLiteEnv := {
                      consts := (indProjAddr, indProjBytes) :: (blockAddr, blockBytes) :: acc.consts
                      claimable :=
                        if isSafe && !usesInert then indProjAddr :: blockAddr :: acc.claimable else acc.claimable
                      inert :=
                        if usesInert then indProjAddr :: blockAddr :: acc.inert else acc.inert
                      named := (nm, indProjAddr) :: acc.named
                      blobs := mergeBlobs tbl.blobs acc.blobs
                    }
                    addCtorProjsLite hashWords blockAddr isSafe usesInert 0 ctorVals acc1

def compileRecLiteWith (hashWords : Wire.ByteList → DigestWords)
    (acc : IxonLiteEnv) (nm : Ix.Name) (r : Ix.RecursorVal) : Except String IxonLiteEnv :=
  if r.all.size > 1 then
    .error (str% "IxonLite: mutual recursors are outside E12-lite")
  else
    let lvls := r.cnst.levelParams.toList
    let mutCtx := [(nm, 0)]
    match collectExprTablesLite hashWords acc.named mutCtx lvls r.cnst.type LiteTables.empty with
    | .error e => .error e
    | .ok tbl0 =>
      match collectRecRuleTablesLite hashWords acc.named mutCtx lvls r.rules.toList tbl0 with
      | .error e => .error e
      | .ok tbl =>
        match lowerExprLite hashWords acc.named mutCtx lvls tbl r.cnst.type with
        | .error e => .error e
        | .ok lt =>
          match lowerRecRulesLite hashWords acc.named mutCtx lvls tbl r.rules.toList with
          | .error e => .error e
          | .ok lRules =>
            match encodeConstantTrailer? tbl with
            | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
            | some tr =>
              match encodeRecursorInfoAcc? r.k r.isUnsafe lvls.length r.numParams r.numIndices
                      r.numMotives r.numMinors lt lRules tr with
              | none => .error (str% "IxonLite: TagN value exceeds UInt64 range")
              | some bytes =>
                let addr := hashWords bytes
                let usesInert := anyDigestIn tbl.refs acc.inert
                .ok {
                  consts := (addr, bytes) :: acc.consts
                  claimable := if !r.isUnsafe && !usesInert then addr :: acc.claimable else acc.claimable
                  inert := if usesInert then addr :: acc.inert else acc.inert
                  named := (nm, addr) :: acc.named
                  blobs := mergeBlobs tbl.blobs acc.blobs
                }

/-- Compile one `Ix.ConstantInfo` in topological order into canonical `Ixon` v5 constant bytes. -/
def compileOneConstLiteWith (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) (acc : IxonLiteEnv) (ci : Ix.ConstantInfo) : Except String IxonLiteEnv :=
  let nm := (Expr.ConstantInfo.getCnstPure ci).name
  match lookupNameAddr nm acc.named with
  | some _ => .ok acc   -- already emitted (e.g. constructor projection of an inductive)
  | none =>
    match ci with
    | .axiomInfo a => compileAxiomLiteWith hashWords acc nm a
    | .defnInfo d =>
      if d.all.size > 1 then
        .error (str% "IxonLite: mutual definition blocks are outside E12-lite")
      else
        let isSafe := match d.safety with | .safe => true | _ => false
        compileDefLikeLiteWith hashWords acc nm d.cnst.levelParams.toList d.cnst.type d.value 0 d.safety isSafe
    | .thmInfo t =>
      if t.all.size > 1 then
        .error (str% "IxonLite: mutual theorem blocks are outside E12-lite")
      else
        compileDefLikeLiteWith hashWords acc nm t.cnst.levelParams.toList t.cnst.type t.value 2 .safe true
    | .opaqueInfo o =>
      if o.all.size > 1 then
        .error (str% "IxonLite: mutual opaque blocks are outside E12-lite")
      else
        let safety : Lean.DefinitionSafety := if o.isUnsafe then .unsafe else .safe
        compileDefLikeLiteWith hashWords acc nm o.cnst.levelParams.toList o.cnst.type o.value 1 safety (!o.isUnsafe)
    | .quotInfo q => compileQuotLiteWith hashWords acc nm q
    | .inductInfo ind => compileInductLiteWith hashWords env acc nm ind
    | .ctorInfo _ =>
      .error (str% "IxonLite: orphaned constructor without parent inductive")
    | .recInfo r => compileRecLiteWith hashWords acc nm r

def compileConstOrderLiteLoop (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) : List Ix.Name → IxonLiteEnv → Except String IxonLiteEnv
  | [], acc => .ok acc
  | nm :: rest, acc =>
    match env.find? nm with
    | none => .error (str% "IxonLite: missing constant in constOrder")
    | some ci =>
      match compileOneConstLiteWith hashWords env acc ci with
      | .error e => .error e
      | .ok acc1 => compileConstOrderLiteLoop hashWords env rest acc1

def filterNotInert (inert : List DigestWords) : List DigestWords → List DigestWords
  | [] => []
  | a :: rest =>
    if digestInList a inert then filterNotInert inert rest
    else a :: filterNotInert inert rest

/-- Compile a closed, non-mutual `IxElabEnv` into canonical `Ixon` v5 constants (`E12-lite`).
    `env.constOrder` is prepended on `addConst`, so `env.constOrder.reverse` is topological order. -/
def compileClosedEnvLiteWith (hashWords : Wire.ByteList → DigestWords)
    (env : IxElabEnv) : Except String IxonLiteEnv :=
  match compileConstOrderLiteLoop hashWords env env.constOrder.reverse IxonLiteEnv.empty with
  | .error e => .error e
  | .ok res =>
    let finalClaimable :=
      match res.inert with
      | [] => res.claimable.reverse
      | _  => filterNotInert res.inert res.claimable.reverse
    .ok { consts := res.consts.reverse
          claimable := finalClaimable
          inert := res.inert.reverse
          named := res.named.reverse
          blobs := res.blobs.reverse }

/-- Host-convenience `E12-lite` compiler using real pure BLAKE3 (`blake3HashWords`). -/
def compileClosedEnvLite (env : IxElabEnv) : Except String IxonLiteEnv :=
  compileClosedEnvLiteWith blake3HashWords env

/-! ## Section 7: Canonical `AssumptionTree` Merkle Root (`Ix.Merkle.merkleRootCanonical`) -/

def sortDedupDigests : List DigestWords → List DigestWords
  | [] => []
  | a :: rest => insertSortedDigest a (sortDedupDigests rest)

def hashMerkleLeaf (hashWords : Wire.ByteList → DigestWords) (a : DigestWords) : DigestWords :=
  hashWords (.cons 0x00 (encodeDigestWordsAcc a .nil))

def hashMerkleNode (hashWords : Wire.ByteList → DigestWords) (l r : DigestWords) : DigestWords :=
  hashWords (.cons 0x01 (encodeDigestWordsAcc l (encodeDigestWordsAcc r .nil)))

def mapMerkleLeaves (hashWords : Wire.ByteList → DigestWords) :
    List DigestWords → List DigestWords
  | [] => []
  | a :: rest => hashMerkleLeaf hashWords a :: mapMerkleLeaves hashWords rest

def reduceMerklePairLevel (hashWords : Wire.ByteList → DigestWords) :
    List DigestWords → List DigestWords
  | [] => []
  | [l] => [hashMerkleNode hashWords l zeroDigestWords]
  | l :: r :: rest => hashMerkleNode hashWords l r :: reduceMerklePairLevel hashWords rest

def reduceMerkleFuel (hashWords : Wire.ByteList → DigestWords) :
    Nat → List DigestWords → Option DigestWords
  | _, [] => none
  | _, [root] => some root
  | 0, _ => none
  | fuel + 1, level => reduceMerkleFuel hashWords fuel (reduceMerklePairLevel hashWords level)

/-- Canonical `Ix.AssumptionTree` Merkle root over `addrs`, matching
    `Ix.Merkle.merkleRootCanonical` and `IxVM.ClaimHarness.envCanonicalTree`. -/
def canonicalMerkleRootWith (hashWords : Wire.ByteList → DigestWords)
    (addrs : List DigestWords) : Option DigestWords :=
  let sorted := sortDedupDigests addrs
  match sorted with
  | [] => none
  | _  =>
    let leaves := mapMerkleLeaves hashWords sorted
    reduceMerkleFuel hashWords (leaves.length + 1) leaves

def canonicalMerkleRoot (addrs : List DigestWords) : Option DigestWords :=
  canonicalMerkleRootWith blake3HashWords addrs

/-! ## Section 8: First-Order `E12-lite` `ElabClaim` Verifiers (`kind = 2` & `kind = 3`) -/

/-- Find the last element of a list. -/
def lastElem? {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: rest => lastElem? rest

/-- Check membership of a `DigestWords` in a list (100% first-order). -/
def digestWordsInList (target : DigestWords) : List DigestWords → Bool
  | [] => false
  | x :: xs => if digestWordsEq target x then true else digestWordsInList target xs

/-- Explicitly resolve the final user-declared top-level constant of `stx` in `liteEnv`
    (never selecting seeded prelude declarations or auto-generated auxiliary `.casesOn`/`.rec`
    entries when a user declares an inductive/structure), requiring that the target is
    claimable (safe/non-partial). -/
def resolveSingleConstTarget (stx : Stx) (liteEnv : IxonLiteEnv) :
    Option (Ix.Name × DigestWords) :=
  match buildModuleIndex stx with
  | .error _ => none
  | .ok modIdx =>
    match lastElem? modIdx.decls.toList with
    | none => none
    | some lastDecl =>
      match lookupNameAddr lastDecl.fullName liteEnv.named with
      | none => none
      | some targetAddr =>
        if digestWordsInList targetAddr liteEnv.claimable then
          some (lastDecl.fullName, targetAddr)
        else none

/-- **Named single-constant (`kind = 3`, `.singleConst`) verifier (`E12-lite`):**
    Checks that the explicitly requested `targetName` exists in the compiled closed
    `IxonLiteEnv`, is claimable (safe/non-partial), and matches `claim.outputAddr`. -/
def verifyElabNamedConstLiteWith (hashWords : Wire.ByteList → DigestWords)
    (targetName : Ix.Name) (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 3 || claim.hasImports || claim.hasExports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        let stxOk :=
          if claim.hasSyntax then
            digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
          else true
        if !stxOk then 0
        else
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            match compileClosedEnvLiteWith hashWords elabEnv with
            | .error _ => 0
            | .ok liteEnv =>
              match lookupNameAddr targetName liteEnv.named with
              | none => 0
              | some targetAddr =>
                if digestWordsInList targetAddr liteEnv.claimable &&
                   digestWordsEq targetAddr claim.outputAddr then 1 else 0

/-- **Closed-module `Ixon.Env` (`kind = 2`, `.ixonEnv`) verifier (`E12-lite`):**
    Parses UTF-8 source bytes, elaborates via `elabModuleSyntaxCorePure`, compiles all
    declarations via `compileClosedEnvLiteWith` into canonical `Ixon` v5 constants,
    computes the canonical `AssumptionTree` Merkle root matching `Ix.Claim.checkEnv`,
    and checks `outputAddr` (plus optional `syntaxAddr` and `exportsAddr`). -/
def verifyElabIxonLiteWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 2 || claim.hasImports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        let stxOk :=
          if claim.hasSyntax then
            digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
          else true
        if !stxOk then 0
        else
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            match compileClosedEnvLiteWith hashWords elabEnv with
            | .error _ => 0
            | .ok liteEnv =>
              match canonicalMerkleRootWith hashWords liteEnv.claimable with
              | none => 0
              | some rootDig =>
                if !digestWordsEq rootDig claim.outputAddr then 0
                else if claim.hasExports then
                  match encodeExportsWith? hashWords elabEnv with
                  | none => 0
                  | some expBytes =>
                    if digestWordsEq (hashWords expBytes) claim.exportsAddr then 1 else 0
                else 1

/-- **Single-constant (`kind = 3`, `.singleConst`) verifier (`E12-lite`):**
    Parses UTF-8 source bytes, elaborates via `elabModuleSyntaxCorePure`, compiles via
    `compileClosedEnvLiteWith`, explicitly resolves the final user-declared top-level
    declaration via `resolveSingleConstTarget`, and checks that its canonical `Ixon.Constant`
    content address equals `claim.outputAddr` (directly composable with `Ix.Claim.check`).
    Fails closed on empty modules, non-claimable targets, `hasImports`, `hasExports`, or unknown flags. -/
def verifyElabSingleConstLiteWith (hashWords : Wire.ByteList → DigestWords)
    (claimBytes srcBytes : Wire.ByteList) : Nat :=
  let claim := parseElabClaim claimBytes
  if !claim.ok || !Nat.beq claim.kind 3 || claim.hasImports || claim.hasExports then 0
  else if !digestWordsEq (hashWords srcBytes) claim.sourceAddr then 0
  else
    let srcSym := wireToSym srcBytes
    if !Sym.validateUtf8 srcSym then 0
    else
      match parseModuleBytesRaw srcSym defaultParserEnv with
      | none => 0
      | some (stx, _) =>
        let stxOk :=
          if claim.hasSyntax then
            digestWordsEq (hashWords (encodeSyntaxAcc stx .nil)) claim.syntaxAddr
          else true
        if !stxOk then 0
        else
          match elabModuleSyntaxCorePure stx IxElabEnv.empty claim.seedPrelude with
          | .error _ => 0
          | .ok elabEnv =>
            match compileClosedEnvLiteWith hashWords elabEnv with
            | .error _ => 0
            | .ok liteEnv =>
              match resolveSingleConstTarget stx liteEnv with
              | none => 0
              | some (_, targetAddr) =>
                if digestWordsEq targetAddr claim.outputAddr then 1 else 0

def verifyElabIxonLite (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabIxonLiteWith blake3HashWords claimBytes srcBytes

def verifyElabSingleConstLite (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabSingleConstLiteWith blake3HashWords claimBytes srcBytes

def verifyElabNamedConstLite (targetName : Ix.Name) (claimBytes srcBytes : Wire.ByteList) : Nat :=
  verifyElabNamedConstLiteWith blake3HashWords targetName claimBytes srcBytes

end Ix.Frontend.Circuit.IxonLite

end
