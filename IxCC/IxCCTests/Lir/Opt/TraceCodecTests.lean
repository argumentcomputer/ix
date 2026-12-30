import IxCC.Lir.Opt.TraceCodec
import IxCC.Lir.Opt.Producer
import IxCCTests.Lir.Gen
import IxCCTests.Lir.Kernels

/-! Round trip and malformed-input tests for the binary trace codec (`Lir.Opt.TraceCodec`). -/

namespace IxCCTests.Lir.Opt.TraceCodecTests

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCC.Lir.Opt.TraceCodec (encode decode formatTag maxSymExprDepth)

private def need (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"trace codec: {msg}")

private def roundTrips (what : String) (t : Trace) : IO Unit :=
  need (decode (encode t) == some t) s!"{what} does not round-trip"

private def refused (what : String) (bs : ByteArray) : IO Unit :=
  need (decode bs).isNone s!"accepted {what}"

private def e0 : SymExpr := .bin .add .w64 (.reg 3) (.imm 0xffffffffffffffff)

/-- Every `SymExpr` constructor. -/
private def exprs : List SymExpr :=
  [.reg 0, .reg 300, .imm 0, .imm 0x8000000000000000, .ctx, e0,
   .select .sgt .w32 (.reg 1) .ctx (.imm 7) e0, .test .tnz .w8 (.reg 2) (.reg 2), .bsr64 e0,
   .mulHi e0 (.reg 1), .divQ (.reg 1) (.reg 2) (.reg 3), .divR (.reg 1) (.reg 2) (.imm 9),
   .addCLo e0 e0 e0, .addCHi .ctx .ctx .ctx, .subBLo (.reg 4) (.reg 5) (.imm 0),
   .subBHi (.reg 4) (.reg 5) (.imm 1), .load 2 .w16 .sign (.bin .shl .w64 (.reg 1) (.imm 3))]

private def addrs : List Addr :=
  [{}, { base := some (.v 4) }, { base := some .ctx, disp := -8 },
   { base := some (.v 1), index := some (2, .eight), disp := 2147483647 },
   { index := some (9, .one), disp := -2147483648 }]

/-- Every `Rhs`, `Stmt` and `LimbOp` constructor. -/
private def stmts : Array Stmt :=
  #[.assign 1 (.arg (.v 0)), .assign 2 (.arg (.imm 300)), .assign 3 (.bin .urem .w32 (.v 1) (.imm 5)),
    .assign 4 (.load .w8 .zero addrs[3]!), .assign 5 (.addr addrs[4]!),
    .assign 6 (.select .uge .w64 (.v 1) (.v 2) (.imm 0) (.v 3)), .assign 7 (.test .eq .w16 (.v 1) (.imm 0)),
    .assign 8 (.bsr64 (.v 7)), .limb 9 10 (.mulWide64 (.v 1) (.v 2)),
    .limb 9 10 (.divWide64 (.v 1) (.v 2) (.imm 3)), .limb 9 10 (.addCarry64 (.v 1) (.v 2) (.v 3)),
    .limb 9 10 (.subBorrow64 (.v 1) (.v 2) (.v 3)), .limb 9 10 (.mulAddCarry64 (.v 1) (.v 2) (.v 3) (.v 4)),
    .store .w64 addrs[1]! (.v 2), .call [11, 12] 3 [.v 1, .imm 2], .call [] 0 []]

/-- Every `Term` and `Sem.Resource` constructor. -/
private def blocks : List (Label × Block) :=
  [(0, { params := [0, 1], body := stmts, term := .jump { target := 1, args := [.v 1, .imm 2] } }),
   (1, { term := .br .slt .w64 (.v 0) (.imm 4) { target := 2 } { target := 3, args := [.v 0] } }),
   (2, { term := .brOvf .mulOvf 5 (.v 0) (.v 1) { target := 4 } { target := 5 }, cold := true }),
   (3, { term := .ret [.v 0, .imm 1] }), (4, { term := .tail 2 [.v 3] }),
   (5, { term := .fail .heap }), (6, { term := .fail .stack }), (7, { term := .fail .natOverflow }),
   (8, { term := .trap }), (9, { term := .brOvf .addC 1 (.v 0) (.v 0) { target := 1 } { target := 1 } }),
   (10, { term := .brOvf .subB 1 (.v 0) (.v 0) { target := 1 } { target := 1 } })]

private def facts : List PFact :=
  exprs.zip (exprs.drop 1) |>.map fun (a, b) => { cond := .ule, width := .w64, lhs := a, rhs := b, result := a == b }

private def inv0 : InvCode :=
  { srcDef := [.lit 1, .copy 0 3], tgtOf := [.lit (4, .reg 4), .lit (5, e0), .copy 1 2],
    srcEq := [.lit (6, .reg 7), .lit (0, .reg 0)], facts := (facts.map .lit) ++ [.copy 0 0],
    memEq := [.lit { width := .w32, addr := .reg 1, val := .imm 5 }, .copy 2 1] }

private def plan : PlanCode :=
  { blocks := #[some { target := 0, invs := [inv0, { parent := some 0 }] }, none,
                some { target := 7, invs := [{ parent := some 1, srcDef := [.copy 0 1] }] }],
    extra := [(11, { target := 3, invs := [{}] })] }

private def bits (n : Nat) : Array Bool := (Array.range n).map fun i => i % 3 == 0

/-- Every `Step` constructor. -/
private def handTrace : Trace :=
  [.inlineCall 0 1 2, .inlineTail 3 4, .versionOddFunc 1 [2, 3], .versionOddLoop 1 2 [0, 5] [7],
   .ifConv 0 3 [{}, { runs := [.lit 1, .lit 2, .lit 3] },
     { parent := some 1, runs := [.copy 1 2, .lit 16384] }],
   .ifConv 1 2 (AvailRow.literal #[[128], []]), .unroll 0 1 4, .stripMine 0 1 2 3 4 5,
   .mergeJump 2 3 4, .relabel 2 [0, 2, 1], .splitEdges 9,
   .sinkLoad 0 1 2 3 .w32 .sign addrs[2]! 4 (bits 0) none (bits 8),
   .sinkLoad 0 1 2 3 .w64 .zero addrs[3]! 4 (bits 9) (some (5, 6)) (bits 17),
   .check 2 { size := 12, blocks } plan,
   .check 0 { size := 0, blocks := [] } { blocks := #[] }]

private def nestedSym : Nat → SymExpr
  | 0 => .reg 0
  | n + 1 => .bsr64 (nestedSym n)

private def withByte (bs : ByteArray) (i : Nat) (b : UInt8) : ByteArray := bs.set! i b

/-- The bytes of `t` with the format tag and step count replaced by those of a one-step trace,
followed by `body`. -/
private def oneStep (body : List UInt8) : ByteArray :=
  let tag := formatTag.toUTF8
  ⟨#[tag.size.toUInt8]⟩ ++ tag ++ ⟨#[1]⟩ ++ ⟨body.toArray⟩

def run : IO Unit := do
  roundTrips "the empty trace" []
  roundTrips "the hand trace" handTrace
  for t in handTrace do roundTrips s!"step {t.kind}" [t]
  for e in exprs do
    roundTrips "a symbolic expression" [.check 0 { size := 0, blocks := [] }
      { blocks := #[some { target := 0, invs := [{ tgtOf := [.lit (1, e)] }] }] }]
  let deepOk := nestedSym (maxSymExprDepth - 1)
  let deepBad := nestedSym maxSymExprDepth
  let deep (e : SymExpr) : Trace := [.check 0 { size := 0, blocks := [] }
    { blocks := #[some { target := 0, invs := [{ facts := [.lit { cond := .eq, width := .w8, lhs := e, rhs := e, result := true }] }] }] }]
  roundTrips "a SymExpr at the depth bound" (deep deepOk)
  refused "a SymExpr past the depth bound" (encode (deep deepBad))
  -- Corpus: traces the producer emits for the kernels and for generated programs.
  let mut steps := 0
  for f in [IxCCTests.Lir.Kernels.fib, IxCCTests.Lir.Kernels.sumLoop, IxCCTests.Lir.Kernels.gcd,
      IxCCTests.Lir.Kernels.natDiv] do
    let (_, t) := runTraced (IxCCTests.Lir.Kernels.program f).splitCriticalEdges .leaf
    roundTrips "a kernel trace" t
    steps := steps + t.length
  for i in [:60] do
    let seed : UInt64 := UInt64.ofNat (0x9e3779b97f4a7c15 * (i + 1) + 42)
    let p := (IxCCTests.Lir.Gen.program {} seed).1.splitCriticalEdges
    if p.wellFormed then
      let (_, t) := runTraced p .leaf
      roundTrips s!"the trace of generated program {i}" t
      steps := steps + t.length
  -- Malformed input.
  let good := encode handTrace
  refused "empty input" ByteArray.empty
  for n in [:good.size] do
    refused s!"a prefix of {n} bytes" (good.extract 0 n)
  refused "a trailing byte" (good.push 0)
  refused "a wrong format tag" (withByte good 1 (good.get! 1 + 1))
  refused "a retired JSON certificate" "[\"ixcc/opt-cert/3\",[]]".toUTF8
  refused "an unknown step tag" (oneStep [12])
  refused "a non-canonical natural" (oneStep [8, 0x80, 0x00])
  need (decode (oneStep [8, 0x80, 0x01]) == some [.splitEdges 128]) "a two-byte natural"
  refused "a step count past the input" (let tag := formatTag.toUTF8; ⟨#[tag.size.toUInt8]⟩ ++ tag ++ ⟨#[0x80, 0x01]⟩)
  refused "an unknown width tag" (oneStep ([9, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]))
  need (decode (oneStep [9, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0x01, 0, 0]) ==
      some [.sinkLoad 0 0 0 0 .w64 .zero {} 0 #[true] none #[]]) "a one-bit packed array"
  refused "nonzero padding bits" (oneStep [9, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0x03, 0, 0])
  refused "a bit count past the input" (oneStep [9, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 40, 0x01, 0, 0])
  -- Availability rows rebuild against earlier rows only, within the copy range and the bound.
  need (expandAvailRows 4 #[]
      [{ runs := [.lit 5, .lit 6] }, { parent := some 0, runs := [.copy 1 1, .lit 7] }] ==
      some #[[5, 6], [6, 7]]) "availability rows rebuild"
  need (expandAvailRows 4 #[] [{ parent := some 0 }] == none) "a row stated against itself"
  need (expandAvailRows 4 #[] [{ runs := [.lit 5] }, { parent := some 0, runs := [.copy 0 2] }] ==
      none) "a copy past the parent row"
  need (expandAvailRows 1 #[] [{ runs := [.lit 5, .lit 6] }] == none) "a row past the bound"
  -- `.imm` at the top of a fact's left-hand side with the value 2^64.
  let big := [10, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 3, 1, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x02, 2, 1, 0, 0]
  refused "a word of 2^64" (oneStep big)
  need (decode (oneStep (big.set 26 0x01)) |>.isSome) "a word of 2^63"
  IO.println s!"  [ok] trace codec: hand trace ({good.size} bytes) and {steps} corpus steps round-trip; malformed input refused"

end IxCCTests.Lir.Opt.TraceCodecTests
