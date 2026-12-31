import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.Producer
import IxCC.Lir.Print
import IxCC.Backend
import IxCCTests.Lir.Gen
import IxCCTests.Lir.Props
import IxCCTests.Lir.Kernels
import IxCCTests.Pipeline.Support
import IxCCTests.Rt.Cases

/-!
# Comprehensive test, negative-control, fuzz, and K1/K2/K3 benchmark suite for `Lir.Opt`

Exercises:
1. **Unit tests** for every pass: algebraic simplification (w8–w64), GVN/CSE,
   copy & constant propagation, DCE, dominating branch/interval/brOvf folding,
   natural-loop LICM (invariant param sub, single-entry & multi-entry preheaders,
   pure hoisting, invariant `.fail`-guard hoisting), constant unsigned division/modulo
   strength reduction (power-of-2 + 64-bit & 32-bit Granlund–Montgomery Case 1 & Case 2,
   including `10` and `10^19`), store-to-load forwarding, load CSE across disjoint stores,
   and intra-block DSE.
2. **Negative-control mutant tests** verifying `Lir.Opt.check` rejects 15 unsound mutants.
3. **`Lir.Gen` property-based fuzz tests** verifying `check`, `wellFormed`, and full
   `Lir.eval` (values + heap + ctx memory) parity across generated SSA programs.
4. **K1 (`fib`, `sum-loop`, `gcd`, `collatz`, `prime-count`, `sfib`, `ackermann`, `tak`,
   `even-odd`) & K2/K3 (heap-allocating list/tree & `BigNat`/div-10) before-vs-after
   measurements** on typed x86 and `ByteEval` machines via `Backend.compileOpt`.
-/

namespace IxCCTests.Lir.Opt

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCCTests.Lir.Props (digest Digest)

/-! ## Test helpers -/

private def mkProg (f : Func) : Program := { funcs := #[f], main := 0 }

private def mkFunc (params : List VReg) (results : Nat) (blocks : Array Block)
    (name : String := "f") : Func :=
  { name, params, results, blocks }

private def countStmts (p : Program) : Nat :=
  p.funcs.foldl (fun acc f => f.blocks.foldl (fun a b => a + b.body.size) acc) 0

private def countBlocks (p : Program) : Nat :=
  p.funcs.foldl (fun acc f => acc + f.blocks.size) 0

private def hasDivRem (p : Program) : Bool :=
  p.funcs.any fun f => f.blocks.any fun b => b.body.any fun
    | .assign _ (.bin .udiv ..) | .assign _ (.bin .urem ..) => true
    | _ => false

private def flatMem : X86.Memory := IxCCTests.Lir.Region.initial 0

private def testCtx : Word := IxCCTests.Lir.Region.ctx

private def evalEqual (p q : Program) (argss : List (List Word)) (clock : Nat := 2000) :
    Except String Unit := do
  for args in argss do
    let d1 := digest (Lir.eval p clock args flatMem testCtx)
    let d2 := digest (Lir.eval q clock args flatMem testCtx)
    unless d1 == d2 do
      throw s!"eval mismatch on args {args.map (·.toNat)}: orig={repr d1}, opt={repr d2}"

private def expectOk (label : String) (p : Program) (argss : List (List Word))
    (extraCheck : Program → Except String Unit := fun _ => .ok ())
    (localCheck : Program → Except String Unit := fun _ => .ok ()) : IO Unit := do
  match p.check with
  | .error e => throw (IO.userError s!"[{label}] source not wellFormed: {e}")
  | .ok () => pure ()
  let qLocal := Lir.Opt.runLocal p
  unless qLocal.wellFormed do
    throw (IO.userError s!"[{label}] runLocal failed wellFormed: {qLocal.check}")
  unless Lir.Opt.check p qLocal do
    throw (IO.userError s!"[{label}] Lir.Opt.check rejected Lir.Opt.runLocal output")
  match Lir.Opt.validateCert p qLocal with
  | .error e => throw (IO.userError s!"[{label}] validateCert failed: {e}")
  | .ok _ => pure ()
  match evalEqual p qLocal argss with
  | .error e => throw (IO.userError s!"[{label}] runLocal {e}")
  | .ok () => pure ()
  match localCheck qLocal with
  | .error e => throw (IO.userError s!"[{label}] local property check failed: {e}")
  | .ok () => pure ()
  let q := Lir.Opt.run p
  unless q.wellFormed do
    throw (IO.userError s!"[{label}] Lir.Opt.run failed wellFormed: {q.check}")
  match evalEqual p q argss (clock := 20000) with
  | .error e => throw (IO.userError s!"[{label}] run {e}")
  | .ok () => pure ()
  match extraCheck q with
  | .error e => throw (IO.userError s!"[{label}] property check failed: {e}")
  | .ok () => pure ()

private def expectRejected (label : String) (p mutant : Program) : IO Unit := do
  if Lir.Opt.check p mutant then
    throw (IO.userError s!"[NEGATIVE CONTROL FAILED: {label}] Lir.Opt.check ACCEPTED unsound mutant!")

/-! ## 1. Unit tests covering every optimization -/

/-- Algebraic simplification + GVN/CSE + copy prop + DCE + narrow-width safety. -/
def unitAlgGvn : IO Unit := do
  -- 1a. w64 algebraic identities + commutative GVN + copy prop + DCE
  let p1 := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.bin .add .w64 (.v 0) (.imm 0)),        -- v2 = v0
        .assign 3 (.bin .mul .w64 (.v 2) (.imm 1)),        -- v3 = v0
        .assign 4 (.bin .mul .w64 (.v 3) (.imm 8)),        -- v4 = v0 << 3
        .assign 5 (.bin .sub .w64 (.v 1) (.v 1)),          -- v5 = 0
        .assign 6 (.bin .and .w64 (.v 4) (.v 4)),          -- v6 = v4
        .assign 7 (.bin .add .w64 (.v 6) (.v 1)),          -- v7 = v4 + v1
        .assign 8 (.bin .add .w64 (.v 1) (.v 4)),          -- duplicate (commuted) -> CSE to v7!
        .assign 9 (.bin .xor .w64 (.v 7) (.v 8)),          -- v7 ^ v7 = 0
        .assign 10 (.bin .or .w64 (.v 7) (.v 5)),          -- v7 | 0 = v7
        .assign 11 (.bin .add .w64 (.v 10) (.v 9))         -- v7 + 0 = v7
      ]
      term := .ret [.v 11] }
  ]
  expectOk "alg+gvn+dce" p1
    [[0, 0], [1, 2], [7, 19], [0x123456789abcdef, 0xfedcba9876543210], [0xffffffffffffffff, 1]]
    fun q => do
      let n := countStmts q
      -- Should shrink from 10 stmts down to 2 (`shl` + `add`)!
      unless n ≤ 3 do throw s!"expected ≤ 3 stmts after alg+gvn+dce, got {n}"

  -- 1b. Narrow-width truncation safety: `add.32 v0, 0` MUST keep zero-extension of low 32 bits!
  let pNarrow := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[.assign 1 (.bin .add .w32 (.v 0) (.imm 0))]
      term := .ret [.v 1] }
  ]
  expectOk "narrow-w32-preserve" pNarrow
    [[0], [1], [0xffffffff], [0x100000000], [0xdeadbeef12345678]]

  -- 1c. Dominating branch folding (`gcd` duplicate check + `sfib` unsigned interval)
  let pBranch := mkProg <| mkFunc [0] 1 #[
    -- b0: if 100 <= v0 then b3 else b1  (so on b1: v0 < 100)
    { params := [], body := #[], term := .br .ule .w64 (.imm 100) (.v 0) ⟨3, []⟩ ⟨1, []⟩ },
    -- b1: if v0 > 200 then b4 else b2  (redundant! interval proves false -> jump b2)
    { params := [], body := #[], term := .br .ugt .w64 (.v 0) (.imm 200) ⟨4, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 0] },
    { params := [], body := #[], term := .ret [.imm 100] },
    { params := [], body := #[], term := .ret [.imm 999] }
  ]
  expectOk "interval-branch-fold" pBranch [[0], [50], [99], [100], [201], [0xffffffffffffffff]]
    fun q => do
      unless countBlocks q ≤ 4 do
        throw s!"expected b4 pruned and ≤ 4 blocks left, got {countBlocks q}"

  -- 1d. Non-overflowing `brOvf` folding (`collatz`-style `addr [v0 + v0*2 - 2]` + `addC 2`)
  let pCollatz := mkProg <| mkFunc [0] 1 #[
    -- b0: if v0 < 4 then b3 else b1
    { params := [], body := #[], term := .br .ult .w64 (.v 0) (.imm 4) ⟨3, []⟩ ⟨1, []⟩ },
    -- b1: if v0 > 0x5555555555555555 then b4 else b2
    { params := [], body := #[], term := .br .ugt .w64 (.v 0) (.imm 0x5555555555555555) ⟨4, []⟩ ⟨2, []⟩ },
    -- b2: v1 = addr [v0 + v0*2 - 2]; brOvf addC v2 = v1, 2 -> b5, b6
    { params := []
      body := #[.assign 1 (.addr { base := some (.v 0), index := some (0, .two), disp := -2 })]
      term := .brOvf .addC 2 (.v 1) (.imm 2) ⟨5, []⟩ ⟨6, []⟩ },
    { params := [], body := #[], term := .ret [.imm 0] },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  expectOk "collatz-brovf-fold" pCollatz
    [[0], [3], [4], [27], [1000], [0x5555555555555555], [0x5555555555555556]]
    fun q => do
      let hasBrOvf := q.funcs[0]!.blocks.any fun b => match b.term with | .brOvf .. => true | _ => false
      if hasBrOvf then throw "expected brOvf to be folded away!"

/-- LICM: invariant block-param substitution, pure hoisting, multi-entry preheader, fail-guard hoisting. -/
def unitLicm : IO Unit := do
  -- 2a. Single-entry loop with invariant block param & hoistable `shr` (`prime-count` pattern)
  let pLicm1 := mkProg <| mkFunc [0, 1] 1 #[
    -- b0 (preheader): jump b1(v0, v1, 0)
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .v 1, .imm 0]⟩ },
    -- b1 (header): params (v2=inv v0, v3=counter, v4=acc)
    { params := [2, 3, 4], body := #[], term := .br .eq .w64 (.v 3) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    -- b2 (body): v5 = shr v2 1 (LOOP INVARIANT after v2 -> v0!); acc += v5; counter -= 1; jump b1(v2, counter, acc)
    { params := []
      body := #[
        .assign 5 (.bin .shr .w64 (.v 2) (.imm 1)),
        .assign 6 (.bin .add .w64 (.v 4) (.v 5)),
        .assign 7 (.bin .sub .w64 (.v 3) (.imm 1))
      ]
      term := .jump ⟨1, [.v 2, .v 7, .v 6]⟩ },
    -- b3 (exit): ret v4
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  expectOk "licm-inv-param-hoist" pLicm1 [[100, 0], [100, 5], [777, 20]]
    (localCheck := fun q => do
      -- `shr` should be hoisted into block 0 (`b0.body.size ≥ 1`)!
      let b0sz := q.funcs[0]!.blocks[0]!.body.size
      unless b0sz ≥ 1 do throw s!"expected hoisted stmt in preheader b0, got size {b0sz}")

  -- 2b. Multi-entry loop requiring inserted preheader
  let pMulti := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 1, .imm 0]⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 1, .imm 10]⟩ },
    -- b3 (loop header with 2 outside entries b1, b2 + back-edge b4)
    { params := [2, 3], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨5, []⟩ ⟨4, []⟩ },
    { params := []
      body := #[
        .assign 4 (.bin .mul .w64 (.v 0) (.imm 3)), -- loop-invariant (v0 dominates both entries!)
        .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 6 (.bin .sub .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨3, [.v 6, .v 5]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  expectOk "licm-multi-entry-preheader" pMulti [[0, 4], [5, 0], [5, 7]]
    (localCheck := fun q => do
      -- Preheader inserted before header so loop body shrunk!
      unless q.funcs[0]!.blocks.size ≥ 7 do
        throw s!"expected inserted preheader (≥ 7 blocks), got {q.funcs[0]!.blocks.size}")

  -- 2c. Invariant `.fail` guard hoisting (with trampoline hop, zero critical edges!)
  let pGuard := mkProg <| mkFunc [0, 1] 1 #[
    -- b0 (preheader): jump b1(v1, 0)
    { params := [], body := #[], term := .jump ⟨1, [.v 1, .imm 0]⟩ },
    -- b1 (header): unconditional invariant guard `v0 > 1000 -> fail natOverflow`
    { params := [2, 3], body := #[], term := .br .ugt .w64 (.v 0) (.imm 1000) ⟨4, []⟩ ⟨2, []⟩ },
    -- b2: loop exit check
    { params := [], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨5, []⟩ ⟨3, []⟩ },
    -- b3: body
    { params := []
      body := #[
        .assign 4 (.bin .add .w64 (.v 3) (.v 0)),
        .assign 5 (.bin .sub .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨1, [.v 5, .v 4]⟩ },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  expectOk "licm-fail-guard-hoist" pGuard [[10, 0], [10, 5], [1000, 3], [1001, 0], [1001, 5]]
    (localCheck := fun q => do
      -- Block 0 should now carry the hoisted `.br` guard!
      match q.funcs[0]!.blocks[0]!.term with
      | .br .. => pure ()
      | t => throw s!"expected hoisted .br guard in preheader b0, got {repr t}")

/-- Constant unsigned division & modulo strength reduction (pow2 + 64-bit & 32-bit magic). -/
def unitDivMagic : IO Unit := do
  let edgeWords (d : Word) : List (List Word) :=
    [[0], [1], [2], [d - 1], [d], [d + 1], [100], [0xffffffff], [0x100000000],
     [0x7fffffffffffffff], [0x8000000000000000], [0xfffffffffffffffe], [0xffffffffffffffff]]
  -- 3a. 64-bit powers of 2
  for d in ([2, 8, 64, 0x8000000000000000] : List Word) do
    let p := mkProg <| mkFunc [0] 2 #[
      { params := []
        body := #[
          .assign 1 (.bin .udiv .w64 (.v 0) (.imm d)),
          .assign 2 (.bin .urem .w64 (.v 0) (.imm d))
        ]
        term := .ret [.v 1, .v 2] }
    ]
    expectOk s!"div-pow2-w64-{d.toNat}" p (edgeWords d) fun q => do
      if hasDivRem q then throw s!"udiv/urem by {d.toNat} was not reduced!"

  -- 3b. 64-bit Granlund–Montgomery Case 1 (`3`, `5`, `10`, `10^19`) & Case 2 (`7`, `13`, `2^64-1`)
  for d in ([3, 5, 7, 10, 13, 100, 1000000007, 10000000000000000000, 0xffffffffffffffff] : List Word) do
    let p := mkProg <| mkFunc [0] 2 #[
      { params := []
        body := #[
          .assign 1 (.bin .udiv .w64 (.v 0) (.imm d)),
          .assign 2 (.bin .urem .w64 (.v 0) (.imm d))
        ]
        term := .ret [.v 1, .v 2] }
    ]
    expectOk s!"div-magic-w64-{d.toNat}" p (edgeWords d) fun q => do
      if hasDivRem q then throw s!"w64 udiv/urem by {d.toNat} was not strength-reduced!"

  -- 3c. 32-bit Granlund–Montgomery (`3`, `7`, `10`, `1000000007`) with dirty upper 32 bits!
  for d in ([3, 7, 10, 1000000007] : List Word) do
    let p := mkProg <| mkFunc [0] 2 #[
      { params := []
        body := #[
          .assign 1 (.bin .udiv .w32 (.v 0) (.imm d)),
          .assign 2 (.bin .urem .w32 (.v 0) (.imm d))
        ]
        term := .ret [.v 1, .v 2] }
    ]
    expectOk s!"div-magic-w32-{d.toNat}" p
      [[0], [1], [d - 1], [d], [d + 1], [0xffffffff], [0xdeadbeef00000000 + d], [0xffffffffffffffff]]
      fun q => do
        if hasDivRem q then throw s!"w32 udiv/urem by {d.toNat} was not strength-reduced!"

  -- 3d. Narrow widths (w8, w16) power-of-2 reduction
  let pSmall := mkProg <| mkFunc [0] 2 #[
    { params := []
      body := #[
        .assign 1 (.bin .udiv .w8 (.v 0) (.imm 8)),
        .assign 2 (.bin .urem .w16 (.v 0) (.imm 16))
      ]
      term := .ret [.v 1, .v 2] }
  ]
  expectOk "div-pow2-w8-w16" pSmall [[0], [7], [8], [255], [0xdeadbeef]] fun q => do
    if hasDivRem q then throw "w8/w16 pow2 udiv/urem was not reduced!"

  -- 3e. Nested div/mod inside retag & arithmetic expressions (`NatLib.toDecimal` / `Rt.lower` pattern)
  let pNested := mkProg <| mkFunc [0] 2 #[
    { params := []
      body := #[
        .assign 1 (.bin .shr .w64 (.v 0) (.imm 1)),
        .assign 2 (.bin .udiv .w64 (.v 1) (.imm 10)),
        .assign 3 (.bin .urem .w64 (.v 1) (.imm 10)),
        .assign 4 (.addr { base := some (.v 2), index := some (2, .one), disp := 1 }),
        .assign 5 (.addr { base := some (.v 3), index := some (3, .one), disp := 1 })
      ]
      term := .ret [.v 4, .v 5] }
  ]
  expectOk "div-magic-nested-retag-10" pNested
    [[1], [3], [21], [201], [246913579], [0xffffffffffffffff]] fun q => do
      if hasDivRem q then throw "nested retag(udiv/urem 10) was not reduced!"

/-- Memory optimizations: store-to-load forwarding, load CSE across disjoint stores, intra-block DSE. -/
def unitMemory : IO Unit := do
  -- Base pointer `v0` points to heap start (`IxCCTests.Lir.Region.heap`)
  let hbase : Word := IxCCTests.Lir.Region.heap
  let pMem := mkProg <| mkFunc [0, 1, 2] 2 #[
    { params := []
      body := #[
        -- Store v1 at [v0 + 0], then dead-store overwritten later after disjoint accesses!
        .store .w64 { base := some (.v 0), disp := 0 } (.v 1),
        -- Store v2 at disjoint [v0 + 8]
        .store .w64 { base := some (.v 0), disp := 8 } (.v 2),
        -- Load [v0 + 0] -> store-to-load forward v1!
        .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
        -- Load [v0 + 16] twice across disjoint store [v0 + 24] -> Load CSE!
        .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
        .store .w64 { base := some (.v 0), disp := 24 } (.v 3),
        .assign 5 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
        -- Overwrite [v0 + 0] with v2 -> makes the FIRST store [v0 + 0] DEAD (after forwarding v3 -> v1)!
        .store .w64 { base := some (.v 0), disp := 0 } (.v 2),
        .assign 6 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 7 (.bin .add .w64 (.v 6) (.v 5))
      ]
      term := .ret [.v 7, .v 3] }
  ]
  expectOk "mem-fwd-cse-dse" pMem [[hbase, 11, 22], [hbase, 0x1234, 0x5678]]
    fun q => do
      let b0 := q.funcs[0]!.blocks[0]!.body
      let stores := b0.foldl (fun n s => match s with | .store .. => n + 1 | _ => n) 0
      let loads := b0.foldl (fun n s => match s with | .assign _ (.load ..) => n + 1 | _ => n) 0
      -- Originally 4 stores & 3 loads; after forwarding + load CSE + DSE: 3 stores & 1 load!
      unless stores == 3 && loads == 1 do
        throw s!"expected 3 stores & 1 load after fwd+cse+dse, got {stores} stores & {loads} loads"

/-- Rotate peephole (`ror32`/`ror64`), 3-address `lea` folding, and parity/`brOvf` tag cancellation. -/
def unitRotateLeaParity : IO Unit := do
  let hasRor (p : Program) : Bool :=
    p.funcs.any fun f => f.blocks.any fun b => b.body.any fun
      | .assign _ (.bin .ror ..) => true | _ => false
  let hasAddr (p : Program) : Bool :=
    p.funcs.any fun f => f.blocks.any fun b => b.body.any fun
      | .assign _ (.addr ..) => true | _ => false
  -- 4a. Blake3 masked 32-bit rotate patterns (`16, 12, 8, 7`) + dirty upper 32 bits!
  for r in ([16, 12, 8, 7] : List Nat) do
    let pRot := mkProg <| mkFunc [0] 1 #[
      { params := []
        body := #[
          .assign 1 (.bin .and .w64 (.v 0) (.imm 0xffffffff)),
          .assign 2 (.bin .shr .w64 (.v 1) (.imm (UInt64.ofNat r))),
          .assign 3 (.bin .shl .w64 (.v 1) (.imm (UInt64.ofNat (32 - r)))),
          .assign 4 (.bin .and .w64 (.v 3) (.imm 0xffffffff)),
          .assign 5 (.bin .or .w64 (.v 2) (.v 4))
        ]
        term := .ret [.v 5] }
    ]
    expectOk s!"blake3-ror32-{r}" pRot
      [[0], [1], [0x12345678], [0xdeadbeef87654321], [0xffffffffffffffff]]
      fun q => do
        unless hasRor q do throw s!"expected ror.32 to be emitted for rotate by {r}"
        unless countStmts q ≤ 2 do throw s!"expected ≤ 2 stmts after ror32 peephole, got {countStmts q}"

  -- 4b. Direct w32 and w64 rotate peepholes
  let pRot64 := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.bin .shr .w64 (.v 0) (.imm 13)),
        .assign 2 (.bin .shl .w64 (.v 0) (.imm 51)),
        .assign 3 (.bin .or .w64 (.v 1) (.v 2))
      ]
      term := .ret [.v 3] }
  ]
  expectOk "ror64-13" pRot64 [[0], [1], [0x0123456789abcdef], [0xffffffffffffffff]]
    fun q => do
      unless hasRor q do throw "expected ror.64 to be emitted"

  -- 4c. 3-address `lea` `.addr` folding: `*3`, `*5`, `*9`, `(x << 1) | 1 -> lea [x+x+1]`
  let pLea := mkProg <| mkFunc [0, 1] 4 #[
    { params := []
      body := #[
        .assign 2 (.bin .mul .w64 (.v 0) (.imm 3)),
        .assign 3 (.bin .mul .w64 (.v 0) (.imm 5)),
        .assign 4 (.bin .mul .w64 (.v 0) (.imm 9)),
        .assign 5 (.bin .shl .w64 (.v 1) (.imm 1)),
        .assign 6 (.bin .or .w64 (.v 5) (.imm 1))
      ]
      term := .ret [.v 2, .v 3, .v 4, .v 6] }
  ]
  expectOk "lea-scale-and-retag" pLea [[0, 0], [7, 13], [0x12345678, 0x7fffffffffffffff]]
    fun q => do
      unless hasAddr q do throw "expected .addr (lea) to be emitted"
      let hasMul := q.funcs[0]!.blocks[0]!.body.any fun
        | .assign _ (.bin .mul ..) => true | _ => false
      if hasMul then throw "expected *3/*5/*9 multiplies to fold into lea .addr"

  -- 4d. Parity propagation (`(v0 & v1) & 1 != 0 -> v0, v1 odd`) + even-`addC` tag cancellation
  let pPar := mkProg <| mkFunc [0, 1] 1 #[
    -- b0: check `(v0 & v1) & 1 != 0`
    { params := []
      body := #[.assign 2 (.bin .and .w64 (.v 0) (.v 1))]
      term := .br .tnz .w64 (.v 2) (.imm 1) ⟨1, []⟩ ⟨4, []⟩ },
    -- b1: redundant check `v0 & 1 != 0` (must fold away using parity fact!)
    { params := [], body := #[], term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨5, []⟩ },
    -- b2: `v3 = v0 - 1` (even); `v4 = v1 - 1` (even); `brOvf addC v5 = v3 + v4 -> b3, b6`
    { params := []
      body := #[
        .assign 3 (.bin .sub .w64 (.v 0) (.imm 1)),
        .assign 4 (.bin .sub .w64 (.v 1) (.imm 1))
      ]
      term := .brOvf .addC 5 (.v 3) (.v 4) ⟨3, []⟩ ⟨6, []⟩ },
    { params := []
      body := #[.assign 6 (.bin .or .w64 (.v 5) (.imm 1))]
      term := .ret [.v 6] },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  expectOk "parity-and-tag-cancel" pPar
    [[1, 1], [3, 5], [2, 3], [5, 4], [0xffffffffffffffff, 3], [0x7fffffffffffffff, 0x7fffffffffffffff]]
    fun q => do
      -- Redundant tag check in b1 should be folded away!
      let brCount := q.funcs[0]!.blocks.foldl (fun n b => match b.term with | .br .. => n + 1 | _ => n) 0
      unless brCount == 1 do throw s!"expected redundant tag branch to fold (1 .br left), got {brCount}"

/-- Build `2 * nSteps + 1` cold blocks with unique predecessors (no critical edges). -/
private def mkColdLadder (base nSteps tagBase : Nat) : List Block :=
  let steps := (List.range nSteps).foldr (init := []) fun k acc =>
    let lbl := base + 2 * k
    let tag := UInt64.ofNat (tagBase + k)
    { params := [], body := #[], cold := true
      term := .br .eq .w64 (.v 0) (.imm tag) ⟨lbl + 2, []⟩ ⟨lbl + 1, []⟩ } ::
    { params := [], body := #[], cold := true, term := .ret [.imm tag] } :: acc
  steps ++ [{ params := [], body := #[], cold := true, term := .ret [.v 0] }]

/-- Hot loop caller `f0(n, flag)` with `2 * nSteps + 1` reachable cold blocks. -/
private def mkColdLoopCaller (nSteps : Nat) : Func :=
  let hot : List Block := [
    { params := [], body := #[], term := .br .ne .w64 (.v 1) (.imm 0) ⟨5, []⟩ ⟨1, []⟩ },
    { params := [], body := #[], term := .jump ⟨2, [.imm 0, .imm 0]⟩ },
    { params := [2, 3], body := #[], term := .br .ult .w64 (.v 2) (.v 0) ⟨3, []⟩ ⟨4, []⟩ },
    { params := []
      body := #[
        .call [4] 1 [.v 2, .v 1],
        .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 6 (.bin .add .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨2, [.v 6, .v 5]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  mkFunc [0, 1] 1 (hot ++ mkColdLadder 5 nSteps 1000).toArray "cold_caller"

/-- Two-hot-block helper `f1(a, flag)` with `2 * mSteps + 1` reachable cold blocks. -/
private def mkColdHelperCallee (mSteps : Nat) : Func :=
  let hot : List Block := [
    { params := [], body := #[], term := .br .ne .w64 (.v 1) (.imm 0) ⟨2, []⟩ ⟨1, []⟩ },
    { params := []
      body := #[.assign 2 (.bin .add .w64 (.v 0) (.imm 1))]
      term := .ret [.v 2] }
  ]
  mkFunc [0, 1] 1 (hot ++ mkColdLadder 2 mSteps 2000).toArray "cold_helper"

private def coldWeightedHelperProg : Program :=
  { main := 0, funcs := #[mkColdLoopCaller 60, mkColdHelperCallee 45] }

private def coldWeightedTailProg : Program :=
  let wrap := mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .tail 1 [.v 0, .v 1] }
  ] "cold_tail_wrap"
  { main := 0, funcs := #[wrap, mkColdHelperCallee 100] }

private def hotOverCapHelperProg : Program :=
  let pad := 596
  let chain : List Block := (List.range pad).map fun k =>
    { params := [], body := #[], term := .jump ⟨k + 1, []⟩ }
  let loop : List Block := [
    { params := [], body := #[], term := .jump ⟨pad + 1, [.imm 0, .imm 0]⟩ },
    { params := [2, 3], body := #[]
      term := .br .ult .w64 (.v 2) (.v 0) ⟨pad + 2, []⟩ ⟨pad + 3, []⟩ },
    { params := []
      body := #[
        .call [4] 1 [.v 2, .v 1],
        .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 6 (.bin .add .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨pad + 1, [.v 6, .v 5]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  let callee := mkFunc [0, 1] 1 #[
    { params := [], body := #[.assign 2 (.bin .add .w64 (.v 0) (.imm 1))], term := .ret [.v 2] }
  ] "hot_helper"
  { main := 0, funcs := #[mkFunc [0, 1] 1 (chain ++ loop).toArray "hot_caller", callee] }

private def coldOverWeightedCapProg : Program :=
  { main := 0, funcs := #[mkColdLoopCaller 900, mkColdHelperCallee 300] }

private def countFunCalls (F : Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    acc + b.body.foldl (init := 0) fun n s =>
      match s with | .call .. => n + 1 | _ => n

private def countFunTails (F : Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    match b.term with | .tail .. => acc + 1 | _ => acc

-- Cold-heavy helper whose raw caller+callee block count exceeds 200 is admitted by the
-- weighted block cap, inlined cleanly, and replayed through `Lir.Opt.replayTrace`.
#guard
  let p := coldWeightedHelperProg
  let f0 := p.funcs[0]!
  let f1 := p.funcs[1]!
  let inlOk := match inlineCallSite p 0 3 0 with
    | none => false
    | some q => q.wellFormed && Lir.Opt.check q (Lir.Opt.runLocal q)
  let (qOpt, tr) := Lir.Opt.runTraced p .leaf
  let replayOk := match Lir.Opt.replayTrace .leaf p tr with
    | .ok q' => q' == qOpt
    | .error _ => false
  p.wellFormed &&
  f0.blocks.size + f1.blocks.size + 1 > 200 &&
  funcWeightedBlockCount f0 + funcWeightedBlockCount f1 + 1 ≤ 200 &&
  findHelperCallSite p 0 == some (3, 0) &&
  inlOk &&
  replayOk &&
  qOpt.wellFormed &&
  countFunCalls qOpt.funcs[0]! == 0

-- Cold-heavy tail helper whose raw block count exceeds 200 is admitted by the weighted cap.
#guard
  let p := coldWeightedTailProg
  let f0 := p.funcs[0]!
  let f1 := p.funcs[1]!
  let inlOk := match inlineTailSite p 0 0 with
    | none => false
    | some q => q.wellFormed && Lir.Opt.check q (Lir.Opt.runLocal q)
  let (qOpt, tr) := Lir.Opt.runTraced p .leaf
  let replayOk := match Lir.Opt.replayTrace .leaf p tr with
    | .ok q' => q' == qOpt
    | .error _ => false
  p.wellFormed &&
  f0.blocks.size + f1.blocks.size > 200 &&
  funcWeightedBlockCount f0 + funcWeightedBlockCount f1 ≤ 200 &&
  findTailHelperSite p 0 == some 0 &&
  inlOk &&
  replayOk &&
  qOpt.wellFormed &&
  countFunTails qOpt.funcs[0]! == 0

-- Zero-cold callers past 600 hot blocks and cold-heavy callers past the weighted cap are rejected.
#guard
  hotOverCapHelperProg.wellFormed &&
  (findHelperCallSite hotOverCapHelperProg 0).isNone &&
  coldOverWeightedCapProg.wellFormed &&
  (findHelperCallSite coldOverWeightedCapProg 0).isNone

/-- Structural passes: helper/self inlining (with `.tail` in callee), odd versioning, unrolling, if-conversion. -/
def unitStructural : IO Unit := do
  -- 5a. Helper inlining where callee ends in `.tail`!
  let pInlineTail : Program :=
    { main := 0
      funcs := #[
        -- f0(x): y = f1(x); ret y + 1
        mkFunc [0] 1 #[
          { params := []
            body := #[
              .call [1] 1 [.v 0],
              .assign 2 (.bin .add .w64 (.v 1) (.imm 1))
            ]
            term := .ret [.v 2] }
        ] "main",
        -- f1(a): if a == 0 then ret 10 else tail f2(a + 2)
        mkFunc [0] 1 #[
          { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
          { params := [], body := #[], term := .ret [.imm 10] },
          { params := [], body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 2))], term := .tail 2 [.v 1] }
        ] "helper",
        -- f2(b): ret b * 3
        mkFunc [0] 1 #[
          { params := [], body := #[.assign 1 (.bin .mul .w64 (.v 0) (.imm 3))], term := .ret [.v 1] }
        ] "leaf"
      ] }
  match inlineCallSite pInlineTail 0 0 0 with
  | none => throw (IO.userError "[inline-tail-callee] inlineCallSite returned none!")
  | some q =>
      unless q.wellFormed do throw (IO.userError s!"[inline-tail-callee] ill-formed: {q.check}")
      match evalEqual pInlineTail q [[0], [1], [5], [42]] with
      | .error e => throw (IO.userError s!"[inline-tail-callee] {e}")
      | .ok () => pure ()
  expectOk "inline-tail-callee-full" pInlineTail [[0], [1], [5], [42]]
  expectOk "inline-cold-weighted-helper" coldWeightedHelperProg [[0, 0], [5, 0], [10, 0], [1005, 1]]
    fun q => do
      unless countFunCalls q.funcs[0]! == 0 do
        throw s!"expected cold-weighted helper to inline, got {countFunCalls q.funcs[0]!} calls"
  expectOk "inline-cold-weighted-tail" coldWeightedTailProg [[0, 0], [5, 0], [2003, 1]]
    fun q => do
      unless countFunTails q.funcs[0]! == 0 do
        throw s!"expected cold-weighted tail to inline, got {countFunTails q.funcs[0]!} tails"

  -- 5b. Self-recursive peeling (`fib`-shaped function)
  let pSelfFib := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .br .ult .w64 (.v 0) (.imm 2) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 0] },
    { params := []
      body := #[
        .assign 1 (.bin .sub .w64 (.v 0) (.imm 1)),
        .call [2] 0 [.v 1],
        .assign 3 (.bin .sub .w64 (.v 0) (.imm 2)),
        .call [4] 0 [.v 3],
        .assign 5 (.bin .add .w64 (.v 2) (.v 4))
      ]
      term := .ret [.v 5] }
  ] "fib"
  expectOk "self-inline-fib" pSelfFib [[0], [1], [2], [5], [10]]
    fun q => do
      -- Self-inlining should expand `fib` beyond its original 3 blocks!
      unless q.funcs[0]!.blocks.size > 3 do
        throw s!"expected self-inlining to expand fib, got {q.funcs[0]!.blocks.size} blocks"

  -- 5c. Odd-fixnum loop versioning (`versionOddLoopSite` + `runLocal`)
  let pOddLoop := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 1]⟩ },
    -- b1: loop(n, acc); if n == 1 then exit else check tag(n)
    { params := [1, 2], body := #[], term := .br .eq .w64 (.v 1) (.imm 1) ⟨5, []⟩ ⟨2, []⟩ },
    -- b2: if (n & 1) != 0 then fast step else slow step
    { params := [], body := #[], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    -- b3: n' = n - 2; acc' = acc + 2; jump b1(n', acc')
    { params := []
      body := #[
        .assign 3 (.bin .sub .w64 (.v 1) (.imm 2)),
        .assign 4 (.bin .add .w64 (.v 2) (.imm 2))
      ]
      term := .jump ⟨1, [.v 3, .v 4]⟩ },
    -- b4 (even fallback): ret 999
    { params := [], body := #[], term := .ret [.imm 999] },
    -- b5: ret acc
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  match versionOddLoopSite pOddLoop 0 1 [0] [] with
  | none => throw (IO.userError "[version-odd-loop] versionOddLoopSite returned none!")
  | some q =>
      unless q.wellFormed do throw (IO.userError s!"[version-odd-loop] ill-formed: {q.check}")
      -- Fast back-edge from `b3` (`n' = n - 2`, odd) bypasses `dispLbl` (4) and targets
      -- `fastNodeBase` (7) directly, leaving zero per-iteration tag dispatch.
      let qF := q.funcs[0]!
      let fastLatchTargets := (qF.blocks[9]!.term.edges).map (·.target)
      unless fastLatchTargets == [7] do
        throw (IO.userError
          s!"[version-odd-loop] expected fast latch -> [7], got {fastLatchTargets}")
      match evalEqual pOddLoop q [[1], [3], [11], [21], [2], [8]] with
      | .error e => throw (IO.userError s!"[version-odd-loop] {e}")
      | .ok () => pure ()
  expectOk "version-odd-loop-full" pOddLoop [[1], [3], [11], [21], [2], [8]]

  -- 5c1. Mixed odd/unknown back-edges: odd fast latch jumps directly to `fastNodeBase`,
  -- while unknown-parity call latch still re-dispatches via `dispLbl` to reach slow loop.
  let pMixedOddLoop : Program :=
    { funcs := #[
        mkFunc [0] 1 #[
          { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 1]⟩ },
          -- b1: loop(n, acc); if n == 1 then exit else tag check
          { params := [1, 2], body := #[], term := .br .eq .w64 (.v 1) (.imm 1) ⟨7, []⟩ ⟨2, []⟩ },
          -- b2: if (n & 1) != 0 then branch on n == 5 else slow fallback
          { params := [], body := #[], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨6, []⟩ },
          -- b3: if n == 5 then call helper (may return even) else fast n' = n - 2
          { params := [], body := #[], term := .br .eq .w64 (.v 1) (.imm 5) ⟨5, []⟩ ⟨4, []⟩ },
          -- b4 (hot odd back-edge): n' = n - 2; acc' = acc + 2; jump b1(n', acc')
          { params := []
            body := #[
              .assign 3 (.bin .sub .w64 (.v 1) (.imm 2)),
              .assign 4 (.bin .add .w64 (.v 2) (.imm 2))
            ]
            term := .jump ⟨1, [.v 3, .v 4]⟩ },
          -- b5 (unknown-parity call back-edge): n2 = call f1(n); jump b1(n2, acc)
          { params := []
            body := #[.call [5] 1 [.v 1]]
            term := .jump ⟨1, [.v 5, .v 2]⟩ },
          -- b6 (even fallback): ret acc + 1000
          { params := []
            body := #[.assign 6 (.bin .add .w64 (.v 2) (.imm 1000))]
            term := .ret [.v 6] },
          -- b7: ret acc
          { params := [], body := #[], term := .ret [.v 2] }
        ],
        -- f1(x): returns x - 1 (even when x is odd, forcing slow fallback!)
        mkFunc [0] 1 #[
          { params := []
            body := #[.assign 1 (.bin .sub .w64 (.v 0) (.imm 1))]
            term := .ret [.v 1] }
        ]
      ]
      main := 0 }
  match versionOddLoopSite pMixedOddLoop 0 1 [0] [] with
  | none => throw (IO.userError "[version-odd-loop-mixed] versionOddLoopSite returned none!")
  | some q =>
      unless q.wellFormed do
        throw (IO.userError s!"[version-odd-loop-mixed] ill-formed: {q.check}")
      let qF := q.funcs[0]!
      -- nodes = [1,2,3,4,5], cut = dispLbl = 6, fastNodeBase = 9;
      -- fast b4 (blk 12) stays fast (-> 9); fast b5 (blk 13) re-dispatches (-> 6).
      let fastOddTargets := (qF.blocks[12]!.term.edges).map (·.target)
      let fastUnkTargets := (qF.blocks[13]!.term.edges).map (·.target)
      unless fastOddTargets == [9] && fastUnkTargets == [6] do
        throw (IO.userError
          s!"[version-odd-loop-mixed] bad targets odd={fastOddTargets} unk={fastUnkTargets}")
      match evalEqual pMixedOddLoop q [[1], [3], [5], [9], [2], [8]] with
      | .error e => throw (IO.userError s!"[version-odd-loop-mixed] {e}")
      | .ok () => pure ()
  expectOk "version-odd-loop-mixed-full" pMixedOddLoop [[1], [3], [5], [9], [2], [8]]

  -- 5c2. Entry tail-call inlining (`inlineTailSite`) exposing odd constants to a loop
  let pTailWrap : Program :=
    { funcs := #[
        mkFunc [0] 1 #[
          { params := [], body := #[], term := .tail 1 [.v 0, .imm 1, .imm 1] }
        ],
        mkFunc [0, 1, 2] 1 #[
          { params := [], body := #[], term := .jump ⟨1, [.v 1, .v 2]⟩ },
          { params := [3, 4], body := #[], term := .br .uge .w64 (.v 3) (.v 0) ⟨3, []⟩ ⟨2, []⟩ },
          { params := []
            body := #[
              .assign 5 (.bin .add .w64 (.v 4) (.v 3)),
              .assign 6 (.bin .add .w64 (.v 3) (.imm 2))
            ]
            term := .jump ⟨1, [.v 6, .v 5]⟩ },
          { params := [], body := #[], term := .ret [.v 4] }
        ]
      ]
      main := 0 }
  match inlineTailSite pTailWrap 0 0 with
  | none => throw (IO.userError "[inline-tail-wrap] inlineTailSite returned none!")
  | some q =>
      unless q.wellFormed do throw (IO.userError s!"[inline-tail-wrap] ill-formed: {q.check}")
      match evalEqual pTailWrap q [[1], [5], [11], [21]] (clock := 2000) with
      | .error e => throw (IO.userError s!"[inline-tail-wrap] {e}")
      | .ok () => pure ()
  expectOk "inline-tail-wrap-full" pTailWrap [[1], [5], [11], [21]]

  -- 5d. 4x loop unrolling (`unrollLoopSite`)
  let pUnroll := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 0]⟩ },
    { params := [1, 2], body := #[], term := .br .eq .w64 (.v 1) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 3 (.bin .add .w64 (.v 2) (.v 1)),
        .assign 4 (.bin .sub .w64 (.v 1) (.imm 1))
      ]
      term := .jump ⟨1, [.v 4, .v 3]⟩ },
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  match unrollLoopSite pUnroll 0 1 4 with
  | none => throw (IO.userError "[unroll-4x] unrollLoopSite returned none!")
  | some q =>
      unless q.wellFormed do throw (IO.userError s!"[unroll-4x] ill-formed: {q.check}")
      match evalEqual pUnroll q [[0], [1], [2], [3], [4], [5], [17], [100]] (clock := 5000) with
      | .error e => throw (IO.userError s!"[unroll-4x] {e}")
      | .ok () => pure ()
  expectOk "unroll-4x-full" pUnroll [[0], [1], [2], [3], [4], [5], [17], [100]]
    fun q => do
      unless q.funcs[0]!.blocks.size > 4 do
        throw s!"expected loop unrolling to expand blocks, got {q.funcs[0]!.blocks.size}"

  -- 5e. Branchless diamond if-conversion: Shape 1 (pure) & Shape 2 (`brOvf`-guarded Collatz step!)
  let pIfPure := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 0]⟩ },
    { params := [1, 2], body := #[], term := .br .ule .w64 (.v 1) (.imm 1) ⟨6, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .br .tz .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 3 (.bin .shr .w64 (.v 1) (.imm 1))], term := .jump ⟨5, [.v 3]⟩ },
    { params := []
      body := #[
        .assign 4 (.bin .mul .w64 (.v 1) (.imm 3)),
        .assign 5 (.bin .add .w64 (.v 4) (.imm 1))
      ]
      term := .jump ⟨5, [.v 5]⟩ },
    { params := [6], body := #[.assign 7 (.bin .add .w64 (.v 2) (.imm 1))], term := .jump ⟨1, [.v 6, .v 7]⟩ },
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  match ifConvDiamondStep pIfPure 0 2 with
  | (_, false) => throw (IO.userError "[ifconv-pure] ifConvDiamondStep failed!")
  | (q, true) =>
      unless q.wellFormed do throw (IO.userError s!"[ifconv-pure] ill-formed: {q.check}")
      match evalEqual pIfPure q [[1], [2], [6], [27]] (clock := 5000) with
      | .error e => throw (IO.userError s!"[ifconv-pure] {e}")
      | .ok () => pure ()
  expectOk "ifconv-pure-full" pIfPure [[1], [2], [6], [27]]

  -- Strictly ascending forward arms with zero critical edges (`b4 -> b5 -> b6 -> b7`)
  let pIfOvfAsc := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 0]⟩ },
    { params := [1, 2], body := #[], term := .br .ule .w64 (.v 1) (.imm 1) ⟨8, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .br .tz .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 3 (.bin .shr .w64 (.v 1) (.imm 1))], term := .jump ⟨7, [.v 3]⟩ },
    { params := [], body := #[], term := .brOvf .mulOvf 4 (.v 1) (.imm 3) ⟨5, []⟩ ⟨9, []⟩ },
    { params := [], body := #[], term := .brOvf .addC 5 (.v 4) (.imm 1) ⟨6, []⟩ ⟨10, []⟩ },
    { params := [], body := #[], term := .jump ⟨7, [.v 5]⟩ },
    { params := [6], body := #[.assign 7 (.bin .add .w64 (.v 2) (.imm 1))], term := .jump ⟨1, [.v 6, .v 7]⟩ },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  match ifConvDiamondStep pIfOvfAsc 0 2 with
  | (_, false) => throw (IO.userError "[ifconv-ovf] ifConvDiamondStep failed!")
  | (q, true) =>
      unless q.wellFormed do throw (IO.userError s!"[ifconv-ovf] ill-formed: {q.check}")
      match evalEqual pIfOvfAsc q [[1], [2], [6], [27], [0x7fffffffffffffff]] (clock := 5000) with
      | .error e => throw (IO.userError s!"[ifconv-ovf] {e}")
      | .ok () => pure ()
  expectOk "ifconv-ovf-full" pIfOvfAsc [[1], [2], [6], [27], [0x7fffffffffffffff]]

  -- 5f. Odd-fixnum entry function versioning (`versionOddFuncSite`) on an RC-tagged scalar recursion
  let pOddFn := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .br .ule .w64 (.v 0) (.imm 3) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 0] },
    { params := [], body := #[.assign 1 (.bin .sub .w64 (.v 0) (.imm 2))],
      term := .br .tnz .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    { params := [], body := #[], term := .jump ⟨5, []⟩ },
    { params := [], body := #[.assign 2 (.load .w32 .zero { base := some (.v 1), disp := 4 })],
      term := .jump ⟨5, []⟩ },
    { params := [], body := #[.call [3] 0 [.v 1]], term := .ret [.v 3] }
  ]
  match versionOddFuncSite pOddFn 0 [0] with
  | none => throw (IO.userError "[version-odd-func] versionOddFuncSite returned none!")
  | some q =>
      unless q.wellFormed do throw (IO.userError s!"[version-odd-func] ill-formed: {q.check}")
      match evalEqual pOddFn q [[1], [3], [5], [11], [21]] (clock := 2000) with
      | .error e => throw (IO.userError s!"[version-odd-func] {e}")
      | .ok () => pure ()
  expectOk "version-odd-func-full" pOddFn [[1], [3], [5], [11], [21]]
    fun q => do
      -- Hot path should have zero RC header loads (`load.32 [_ + 4]`) after odd-entry versioning + GVN!
      let hotLoads := q.funcs[0]!.blocks.foldl (init := 0) fun acc blk =>
        if blk.cold then acc
        else acc + blk.body.foldl (init := 0) fun c s =>
          match s with | .assign _ (.load .w32 _ _) => c + 1 | _ => c
      unless hotLoads == 0 do
        throw s!"expected 0 hot RC loads after versionOddFunc + GVN, got {hotLoads}"
  unless findVersionOddFuncSite pOddFn.funcs[0]! == some [0] do
    throw (IO.userError "[version-odd-func] the tagged recursion is no longer a versioning site")
  -- A raw counter (`sub _, 1`, compared against `0`) and a raw value halved by `shr _, 1` with its
  -- parity read by `and _, 1` are not tagged scalars: no odd-entry version.
  let rawStep : Func := mkFunc [0, 1, 2] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[.assign 3 (.bin .sub .w64 (.v 0) (.imm 1)),
        .assign 4 (.bin .and .w64 (.v 1) (.imm 1))],
      term := .br .eq .w64 (.v 4) (.imm 0) ⟨3, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 5 (.bin .shr .w64 (.v 1) (.imm 1)),
        .assign 6 (.bin .add .w64 (.v 2) (.imm 1))], term := .tail 0 [.v 3, .v 5, .v 6] },
    { params := [], body := #[.assign 7 (.bin .mul .w64 (.v 1) (.imm 3)),
        .assign 8 (.bin .add .w64 (.v 7) (.imm 1)), .assign 9 (.bin .add .w64 (.v 2) (.imm 1))],
      term := .tail 0 [.v 3, .v 8, .v 9] }
  ]
  unless findVersionOddFuncSite rawStep == none do
    throw (IO.userError s!"[version-odd-func] raw counters versioned: {findVersionOddFuncSite rawStep}")
  -- A call site passing an even immediate drops that parameter from the version.
  let pEvenCall : Program := { funcs := #[pOddFn.funcs[0]!,
    mkFunc [0] 1 #[{ params := [], body := #[.call [1] 0 [.imm 4]], term := .ret [.v 1] }]], main := 1 }
  unless findVersionOddFuncSiteIn pEvenCall 0 pOddFn.funcs[0]! == none do
    throw (IO.userError "[version-odd-func] versioned on a parameter passed an even constant")

  -- 5g. Forward parameterless jump-block coalescing (`mergeJumpSite` + `mergeJumpAt`)
  let pMergeJmp := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 2))], term := .jump ⟨1, []⟩ },
    { params := [], body := #[], term := .jump ⟨2, []⟩ },
    { params := [], body := #[.assign 2 (.bin .add .w64 (.v 1) (.imm 4))], term := .ret [.v 2] }
  ]
  match mergeJumpSite pMergeJmp 0 0 1 with
  | none => throw (IO.userError "[merge-jump] mergeJumpSite returned none!")
  | some q =>
      match evalEqual pMergeJmp q [[1], [7], [41]] (clock := 200) with
      | .error e => throw (IO.userError s!"[merge-jump] {e}")
      | .ok () => pure ()
  let qMerged := mergeJumpAt pMergeJmp 0
  unless qMerged.wellFormed do
    throw (IO.userError s!"[merge-jump-at] ill-formed: {qMerged.check}")
  unless qMerged.funcs[0]!.blocks.size == 1 do
    throw (IO.userError s!"[merge-jump-at] expected 1 collapsed block, got {qMerged.funcs[0]!.blocks.size}")
  match evalEqual pMergeJmp qMerged [[1], [7], [41]] (clock := 200) with
  | .error e => throw (IO.userError s!"[merge-jump-at] {e}")
  | .ok () => pure ()

  -- 5h. Branchless `IfConv` with `.br` fail-guard & dominating-register uses (`collatz`-shaped diamond)
  let pCollatzDiamond := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .imm 1]⟩ },
    { params := [1, 2], body := #[], term := .br .ule .w64 (.v 1) (.imm 3) ⟨9, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .br .tz .w64 (.v 1) (.imm 2) ⟨3, []⟩ ⟨5, []⟩ },
    { params := [], body := #[.assign 3 (.bin .shr .w64 (.v 1) (.imm 1)),
                              .assign 4 (.bin .or .w64 (.v 3) (.imm 1))],
      term := .brOvf .addC 5 (.v 2) (.imm 2) ⟨4, []⟩ ⟨10, []⟩ },
    { params := [], body := #[], term := .jump ⟨8, [.v 4, .v 5]⟩ },
    { params := [], body := #[], term := .br .ugt .w64 (.v 1) (.imm 0x5555555555555555) ⟨11, []⟩ ⟨6, []⟩ },
    { params := [], body := #[.assign 6 (.bin .mul .w64 (.v 1) (.imm 3)),
                              .assign 7 (.bin .sub .w64 (.v 6) (.imm 2))],
      term := .brOvf .addC 8 (.v 2) (.imm 2) ⟨7, []⟩ ⟨12, []⟩ },
    { params := [], body := #[], term := .jump ⟨8, [.v 7, .v 8]⟩ },
    { params := [9, 10], body := #[], term := .jump ⟨1, [.v 9, .v 10]⟩ },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  match ifConvDiamondStep pCollatzDiamond 0 2 with
  | (_, false) => throw (IO.userError "[ifconv-br-fail] ifConvDiamondStep failed on collatz diamond!")
  | (q, true) =>
      unless q.wellFormed do throw (IO.userError s!"[ifconv-br-fail] ill-formed: {q.check}")
      match evalEqual pCollatzDiamond q [[3], [5], [13], [55], [0x7fffffffffffffff]] (clock := 5000) with
      | .error e => throw (IO.userError s!"[ifconv-br-fail] {e}")
      | .ok () => pure ()
  expectOk "ifconv-br-fail-full" pCollatzDiamond [[3], [5], [13], [55], [0x7fffffffffffffff]]

  -- 5h2. Multi-param `.w8` pure ALU diamonds in a >100-block loop (40 diamonds = 123 blocks, depth-bounded)
  let nDiamonds := 40
  let pByteDiamonds :=
    let initBlk : Block := { params := [], body := #[], term := .jump ⟨1, [.v 0, .v 1]⟩ }
    let hdrBlk : Block :=
      { params := [2, 3], body := #[], term := .br .eq .w64 (.v 3) (.imm 0) ⟨2 + 3 * nDiamonds + 1, []⟩ ⟨2, [.v 2, .v 3]⟩ }
    let chainBlks : Array Block := Id.run do
      let mut bs : Array Block := #[initBlk, hdrBlk]
      for i in [:nDiamonds] do
        let baseLbl := 2 + 3 * i
        let baseReg := 10 + 8 * i
        let accIn := baseReg
        let stateReg := baseReg + 1
        let srcVal := baseReg + 2
        let shlReg := baseReg + 3
        let hiReg := baseReg + 4
        let xorReg := baseReg + 5
        let accT := baseReg + 6
        let accF := baseReg + 7
        -- Vary the input byte independently (`v2 ^ i`) and accumulate linearly (`accIn ^ res`)
        -- so all 40 multi-param `.w8` diamonds stay live without exponential SymExpr blowup.
        bs := bs.push {
          params := [accIn, stateReg]
          body := #[
            .assign srcVal (.bin .xor .w8 (.v 2) (.imm (UInt64.ofNat i))),
            .assign shlReg (.bin .shl .w8 (.v srcVal) (.imm 1)),
            .assign hiReg (.bin .and .w8 (.v srcVal) (.imm 128))
          ]
          term := .br .eq .w64 (.v hiReg) (.imm 0) ⟨baseLbl + 2, []⟩ ⟨baseLbl + 1, []⟩
        }
        bs := bs.push {
          params := []
          body := #[
            .assign xorReg (.bin .xor .w8 (.v shlReg) (.imm 27)),
            .assign accF (.bin .xor .w8 (.v accIn) (.v xorReg))
          ]
          term := .jump ⟨baseLbl + 3, [.v accF, .v stateReg]⟩
        }
        bs := bs.push {
          params := []
          body := #[.assign accT (.bin .xor .w8 (.v accIn) (.v shlReg))]
          term := .jump ⟨baseLbl + 3, [.v accT, .v stateReg]⟩
        }
      let endBase := 10 + 8 * nDiamonds
      bs := bs.push {
        params := [endBase, endBase + 1]
        body := #[.assign (endBase + 2) (.bin .sub .w64 (.v (endBase + 1)) (.imm 1))]
        term := .jump ⟨1, [.v endBase, .v (endBase + 2)]⟩
      }
      bs := bs.push { params := [], body := #[], term := .ret [.v 2] }
      return bs
    mkProg <| mkFunc [0, 1] 1 chainBlks
  expectOk "ifconv-byte-chain-large-loop" pByteDiamonds
    [[0, 0], [0, 2], [1, 1], [0x57, 1], [0x57, 3], [0x80, 2], [0xff, 2]]
    fun q => do
      let hasSelect := q.funcs[0]!.blocks.any fun b => b.body.any fun
        | .assign _ (.select ..) => true | _ => false
      unless hasSelect do
        throw "expected branchless select after if-converting 40 .w8 diamonds!"
      let blks := q.funcs[0]!.blocks.size
      unless blks ≤ 12 do
        throw s!"expected all 40 diamonds collapsed (≤ 12 blocks), got {blks}"

  -- 5i. Param-substituting def-free `MergeJump` + cross-block `memEq` self-store elimination (`rbmap_fbip` pattern)
  let pSelfStoreReuse := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[
        .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 16 })
      ]
      term := .br .eq .w64 (.v 2) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 0]⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 1]⟩, cold := true },
    { params := [5]
      body := #[
        .store .w64 { base := some (.v 5), disp := 0 } (.imm 1541),
        .store .w64 { base := some (.v 5), disp := 8 } (.v 3),
        .store .w64 { base := some (.v 5), disp := 16 } (.v 4),
        .store .w64 { base := some (.v 5), disp := 24 } (.imm 99)
      ]
      term := .ret [.v 5] }
  ]
  let qReuse := mergeJumpAt pSelfStoreReuse 0
  unless qReuse.wellFormed do
    throw (IO.userError s!"[self-store-reuse] ill-formed: {qReuse.check}")
  let hotStores := qReuse.funcs[0]!.blocks[1]!.body.foldl (init := 0) fun acc s =>
    match s with | .store .. => acc + 1 | _ => acc
  unless hotStores == 2 do
    throw (IO.userError s!"[self-store-reuse] expected 2 hot stores after memEq self-store elim (dropped [v0+8] & [v0+16]), got {hotStores}")
  match evalEqual pSelfStoreReuse qReuse [[0x100, 0x200, 0], [0x100, 0x200, 1]] (clock := 200) with
  | .error e => throw (IO.userError s!"[self-store-reuse] {e}")
  | .ok () => pure ()

  -- 5j. Dead-load sinking (`sinkLoadAt`): single-target sinking (`zip` pattern) + 2-target cascading sinking (`ins` pattern)
  let pSinkSingle := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 16 })
      ]
      term := .br .eq .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[.assign 4 (.bin .add .w64 (.v 2) (.v 3))], term := .ret [.v 4] }
  ]
  let qSinkSingle := sinkLoadAt pSinkSingle 0
  unless qSinkSingle.wellFormed do
    throw (IO.userError s!"[sink-load-single] ill-formed: {qSinkSingle.check}")
  unless qSinkSingle.funcs[0]!.blocks[0]!.body.size == 1 do
    throw (IO.userError s!"[sink-load-single] expected 1 load left in entry block, got {qSinkSingle.funcs[0]!.blocks[0]!.body.size}")
  match evalEqual pSinkSingle qSinkSingle [[0x100, 0], [0x100, 1]] (clock := 200) with
  | .error e => throw (IO.userError s!"[sink-load-single] {e}")
  | .ok () => pure ()

  let pSinkCascade := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 16 })
      ]
      term := .br .ult .w64 (.v 1) (.v 2) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.assign 4 (.bin .add .w64 (.v 3) (.imm 1))], term := .ret [.v 4] },
    { params := [], body := #[], term := .br .ult .w64 (.v 2) (.v 1) ⟨3, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 5 (.bin .add .w64 (.v 3) (.imm 2))], term := .ret [.v 5] },
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  let qSinkCascade := sinkLoadAt pSinkCascade 0
  unless qSinkCascade.wellFormed do
    throw (IO.userError s!"[sink-load-cascade] ill-formed: {qSinkCascade.check}")
  unless qSinkCascade.funcs[0]!.blocks[0]!.body.size == 1 && qSinkCascade.funcs[0]!.blocks[2]!.body.size == 0 do
    throw (IO.userError s!"[sink-load-cascade] expected [v0+16] sunk out of both b0 and b2, got b0={qSinkCascade.funcs[0]!.blocks[0]!.body.size}, b2={qSinkCascade.funcs[0]!.blocks[2]!.body.size}")
  match evalEqual pSinkCascade qSinkCascade [[0x100, 0], [0x100, 50], [0x100, 999999]] (clock := 200) with
  | .error e => throw (IO.userError s!"[sink-load-cascade] {e}")
  | .ok () => pure ()

  -- T_w3_1: Sole-predecessor `mergeJump` coalesces dead unused block params
  let pDeadParam := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 1))], term := .jump ⟨1, [.v 0]⟩ },
    { params := [2], body := #[.assign 3 (.bin .add .w64 (.v 1) (.imm 2))], term := .ret [.v 3] }
  ]
  let qDeadParam := mergeJumpAt pDeadParam 0
  unless qDeadParam.wellFormed && qDeadParam.funcs[0]!.blocks.size == 1 do
    throw (IO.userError s!"[merge-jump-dead-params] expected 1 merged block, got {qDeadParam.funcs[0]!.blocks.size}")
  match evalEqual pDeadParam qDeadParam [[0], [7], [42]] (clock := 100) with
  | .error e => throw (IO.userError s!"[merge-jump-dead-params] {e}")
  | .ok () => pure ()

  -- T_w3_2: Shifted-equality interval refinement folds `(v0 - 4) + 2` overflow check (`fib` pattern)
  let pShiftOvf := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .and .w64 (.v 0) (.imm 1))],
      term := .br .eq .w64 (.v 1) (.imm 1) ⟨1, []⟩ ⟨5, []⟩ },
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 1) ⟨6, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.assign 2 (.bin .sub .w64 (.v 0) (.imm 2))],
      term := .br .eq .w64 (.v 2) (.imm 1) ⟨7, []⟩ ⟨3, []⟩ },
    { params := [], body := #[.assign 3 (.bin .sub .w64 (.v 2) (.imm 2))],
      term := .brOvf .addC 4 (.v 3) (.imm 2) ⟨4, []⟩ ⟨8, []⟩ },
    { params := [], body := #[], term := .ret [.v 4] },
    { params := [], body := #[], term := .ret [.imm 0] },
    { params := [], body := #[], term := .ret [.imm 1] },
    { params := [], body := #[], term := .ret [.imm 3] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  let qShiftOvf := runLocal pShiftOvf
  unless qShiftOvf.wellFormed && Lir.Opt.check pShiftOvf qShiftOvf do
    throw (IO.userError s!"[shifted-eq-ovf-fold] validator rejected! wf={qShiftOvf.check}")
  let hasBrOvf := qShiftOvf.funcs[0]!.blocks.any fun blk =>
    match blk.term with | .brOvf .. => true | _ => false
  unless !hasBrOvf do
    throw (IO.userError s!"[shifted-eq-ovf-fold] expected brOvf to fold away!")
  match evalEqual pShiftOvf qShiftOvf [[0], [1], [3], [5], [99], [0xffffffffffffffff]] (clock := 100) with
  | .error e => throw (IO.userError s!"[shifted-eq-ovf-fold] {e}")
  | .ok () => pure ()

  -- T_w3_3: LICM invariant-param substitution when back-edge passes outer `a0` directly (`knuth-bendix` pattern)
  let pInvA0 := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .v 1]⟩ },
    { params := [2, 3], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[.assign 4 (.bin .sub .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 4, .v 1]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  let qInvA0 := runLocal pInvA0
  unless qInvA0.wellFormed && Lir.Opt.check pInvA0 qInvA0 do
    throw (IO.userError s!"[licm-inv-param-a0] validator rejected!")

  -- T_w4_1: Modular low-bit mask elimination (`binarytrees` `checkTree` / `UInt32` mask pattern)
  let pLowMask := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.bin .add .w64 (.v 0) (.imm 2)),
        .assign 3 (.bin .and .w64 (.v 2) (.imm 0x1ffffffff)),
        .assign 4 (.bin .add .w64 (.v 3) (.v 1)),
        .assign 5 (.bin .sub .w64 (.v 4) (.imm 1)),
        .assign 6 (.bin .and .w64 (.v 5) (.imm 0x1ffffffff))
      ]
      term := .ret [.v 6] }
  ]
  let qLowMask := runLocal pLowMask
  unless qLowMask.wellFormed && Lir.Opt.check pLowMask qLowMask do
    throw (IO.userError s!"[strip-low-mask] validator rejected! wf={qLowMask.check}")
  let andCount := qLowMask.funcs[0]!.blocks.foldl (init := 0) fun acc blk =>
    acc + blk.body.foldl (init := 0) fun c s =>
      match s with | .assign _ (.bin .and .w64 _ (.imm 0x1ffffffff)) => c + 1 | _ => c
  unless andCount == 1 do
    throw (IO.userError s!"[strip-low-mask] expected 1 outer mask left after stripping redundant inner mask, got {andCount}")
  match evalEqual pLowMask qLowMask [[0, 0], [1, 7], [0x1ffffffff, 0x1ffffffff], [0xffffffffffffffff, 0x123456789abcdef]] (clock := 100) with
  | .error e => throw (IO.userError s!"[strip-low-mask] {e}")
  | .ok () => pure ()

  -- T_w4_2: Inductive counter-sum invariant folds `brOvf .addC` (`collatz` loop counter pattern)
  let pCounterSum := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.imm 2001, .imm 1]⟩ },
    { params := [1, 2], body := #[], term := .br .ule .w64 (.v 1) (.imm 1) ⟨4, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.assign 3 (.bin .sub .w64 (.v 1) (.imm 2))],
      term := .brOvf .addC 4 (.v 2) (.imm 2) ⟨3, []⟩ ⟨5, []⟩ },
    { params := [], body := #[], term := .jump ⟨1, [.v 3, .v 4]⟩ },
    { params := [], body := #[], term := .ret [.v 2] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  let qCounterSum := runLocal pCounterSum
  unless qCounterSum.wellFormed && Lir.Opt.check pCounterSum qCounterSum do
    throw (IO.userError s!"[counter-sum-ovf-fold] validator rejected! wf={qCounterSum.check}")
  let sumHasOvf := qCounterSum.funcs[0]!.blocks.any fun blk =>
    match blk.term with | .brOvf .. => true | _ => false
  unless !sumHasOvf do
    throw (IO.userError s!"[counter-sum-ovf-fold] expected brOvf .addC to fold away via v1 + v2 == 2002!")
  match evalEqual pCounterSum qCounterSum [[0]] (clock := 20000) with
  | .error e => throw (IO.userError s!"[counter-sum-ovf-fold] {e}")
  | .ok () => pure ()

  -- T_w4_3: LICM-hoisted expression over loop-invariant param passes `Lir.Opt.check` (`nsieve f3` pattern)
  let pLicmInv := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .v 1, .imm 0]⟩ },
    { params := [2, 3, 4], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 5 (.bin .sub .w64 (.v 3) (.imm 1)),
        .assign 6 (.bin .add .w64 (.v 4) (.v 5)),
        .assign 7 (.bin .sub .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨1, [.v 7, .v 3, .v 6]⟩ },
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  let qLicmInv := runLocal pLicmInv
  unless qLicmInv.wellFormed && Lir.Opt.check pLicmInv qLicmInv do
    throw (IO.userError s!"[licm-inv-param-check] validator rejected! wf={qLicmInv.check}")
  let hoistedSubs := qLicmInv.funcs[0]!.blocks[0]!.body.foldl (init := 0) fun acc s =>
    match s with | .assign _ (.bin .sub .w64 (.v 1) (.imm 1)) => acc + 1 | _ => acc
  unless hoistedSubs == 1 do
    throw (IO.userError s!"[licm-inv-param-check] expected invariant (v1 - 1) hoisted into preheader block 0, got {hoistedSubs}")
  match evalEqual pLicmInv qLicmInv [[0, 10], [5, 10], [12, 99]] (clock := 500) with
  | .error e => throw (IO.userError s!"[licm-inv-param-check] {e}")
  | .ok () => pure ()

  -- T_w4_4: Eliminated `select` unwrapped across two branches passes `Lir.Opt.check` (`blake3 f15` pattern)
  let pElimSel := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[.assign 2 (.select .ult .w64 (.v 0) (.v 1) (.imm 3) (.imm 1))]
      term := .br .eq .w64 (.v 2) (.imm 3) ⟨1, []⟩ ⟨3, []⟩ },
    { params := [], body := #[], term := .br .eq .w64 (.v 2) (.imm 3) ⟨2, []⟩ ⟨4, []⟩ },
    { params := [], body := #[], term := .ret [.imm 42] },
    { params := [], body := #[], term := .ret [.imm 7] },
    { params := [], body := #[], term := .ret [.imm 99] }
  ]
  let qElimSel := runLocal pElimSel
  unless qElimSel.wellFormed && Lir.Opt.check pElimSel qElimSel do
    throw (IO.userError s!"[elim-select-check] validator rejected! wf={qElimSel.check}")
  let blk1IsJump := match qElimSel.funcs[0]!.blocks[1]!.term with | .jump .. => true | _ => false
  let blk0HasSel := qElimSel.funcs[0]!.blocks[0]!.body.any fun s =>
    match s with | .assign _ (.select ..) => true | _ => false
  unless !blk0HasSel && (blk1IsJump || qElimSel.funcs[0]!.blocks.size < 5) do
    throw (IO.userError s!"[elim-select-check] expected redundant select & second branch eliminated, got {repr qElimSel.funcs[0]!.blocks}")
  match evalEqual pElimSel qElimSel [[0, 1], [5, 5], [10, 3]] (clock := 100) with
  | .error e => throw (IO.userError s!"[elim-select-check] {e}")
  | .ok () => pure ()
  unless qInvA0.funcs[0]!.blocks[3]!.term == .ret [.v 1] do
    throw (IO.userError s!"[licm-inv-param-a0] expected ret [v1], got {repr qInvA0.funcs[0]!.blocks[3]!.term}")
  match evalEqual pInvA0 qInvA0 [[0, 77], [5, 99]] (clock := 200) with
  | .error e => throw (IO.userError s!"[licm-inv-param-a0] {e}")
  | .ok () => pure ()

  -- T_w3_4: Large 64-bit constant hoisted into preheader of call-free loop (`collatz` pattern)
  let bigK : Word := 0x5555555555555555
  let pBigConst := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0]⟩ },
    { params := [1], body := #[], term := .br .ule .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 2 (.test .ugt .w64 (.v 1) (.imm bigK)),
        .assign 3 (.bin .sub .w64 (.v 1) (.imm 1)),
        .assign 4 (.bin .add .w64 (.v 3) (.v 2))
      ]
      term := .jump ⟨1, [.v 4]⟩ },
    { params := [], body := #[], term := .ret [.v 1] }
  ]
  let qBigConst := runLocal pBigConst
  unless qBigConst.wellFormed && Lir.Opt.check pBigConst qBigConst do
    throw (IO.userError s!"[hoist-large-imm64] validator rejected!")
  let phHasBigK := qBigConst.funcs[0]!.blocks[0]!.body.any fun s =>
    match s with | .assign _ (.arg (.imm k)) => k == bigK | _ => false
  unless phHasBigK do
    throw (IO.userError s!"[hoist-large-imm64] expected bigK hoisted into preheader b0!")
  match evalEqual pBigConst qBigConst [[1], [5], [20]] (clock := 200) with
  | .error e => throw (IO.userError s!"[hoist-large-imm64] {e}")
  | .ok () => pure ()

  -- T_w5_1: Raw 32-bit rotate peephole (`blake3` / `stark-key-validate` pattern) -> native `ror.32`
  let pRawRor := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.load .w32 .zero { base := some (.v 0), disp := 0 }),
        .assign 2 (.bin .shr .w32 (.v 1) (.imm 16)),
        .assign 3 (.bin .shl .w32 (.v 1) (.imm 16)),
        .assign 4 (.bin .or .w32 (.v 2) (.v 3))
      ]
      term := .ret [.v 4] }
  ]
  expectOk "w5-raw-ror32" pRawRor [[0x100], [0x108], [0x110]] (localCheck := fun q => do
    let hasRor32 := q.funcs[0]!.blocks.any fun b => b.body.any fun
      | .assign _ (.bin .ror .w32 _ (.imm 16)) => true | _ => false
    unless hasRor32 do
      throw s!"expected native ror.32 in optimized program, got {repr q.funcs[0]!.blocks}")

  -- T_w5_2: Associative bitmask folding (`(v & 0x1ffffffff) & 0xfffffffe00000001 -> v & 1`) + low-bit OR shr cancel
  let pMaskOr := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.bin .or .w64 (.v 0) (.imm 1)),
        .assign 2 (.bin .and .w64 (.v 1) (.imm 0x1ffffffff)),
        .assign 3 (.bin .and .w64 (.v 2) (.imm 0xfffffffe00000001)), -- folds to 1 via parity + assoc mask!
        .assign 4 (.bin .shr .w64 (.v 1) (.imm 1)),                   -- (v0 | 1) >>> 1 -> v0 >>> 1
        .assign 5 (.bin .add .w64 (.v 3) (.v 4))
      ]
      term := .ret [.v 5] }
  ]
  expectOk "w5-assoc-mask-and-or-shr" pMaskOr [[0], [1], [42], [0x123456789abcdef]] (localCheck := fun q => do
    let hasGuardMask := q.funcs[0]!.blocks.any fun b => b.body.any fun
      | .assign _ (.bin .and .w64 _ (.imm 0xfffffffe00000001)) => true | _ => false
    let hasOr1 := q.funcs[0]!.blocks.any fun b => b.body.any fun
      | .assign _ (.bin .or .w64 _ (.imm 1)) => true | _ => false
    unless !hasGuardMask && !hasOr1 do
      throw s!"expected guard mask and dead (v0 | 1) eliminated, got {repr q.funcs[0]!.blocks}")

  -- T_w5_3: Unconditional tagged bounds-check elimination (`odd i ∧ i < (len << 1) + 1 -> (i >>> 1) < len`)
  let pTaggedBce := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
        .assign 3 (.bin .add .w64 (.v 2) (.imm 1))
      ]
      term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨6, []⟩ },
    { params := [], body := #[], term := .br .ult .w64 (.v 0) (.v 3) ⟨2, []⟩ ⟨4, []⟩ },
    { params := []
      body := #[.assign 4 (.bin .shr .w64 (.v 0) (.imm 1))]
      term := .br .ult .w64 (.v 4) (.v 1) ⟨3, []⟩ ⟨5, []⟩ },
    { params := [], body := #[], term := .ret [.v 4] },
    { params := [], body := #[], term := .ret [.imm 0] },
    { params := [], body := #[], term := .fail .natOverflow },
    { params := [], body := #[], term := .ret [.imm 0] }
  ]
  expectOk "w5-tagged-bce" pTaggedBce [[1, 5], [9, 5], [11, 5], [0, 5], [1, 0]] (localCheck := fun q => do
    let hasFail := q.funcs[0]!.blocks.any fun b => match b.term with | .fail _ => true | _ => false
    unless !hasFail do
      throw s!"expected dominated bounds check to fold away, got {repr q.funcs[0]!.blocks}")

  -- T_w5_4: Cross-block Load CSE + header `memEq` survival across disjoint bounded element store
  let pHdrCse := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[.assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
      term := .br .ult .w64 (.v 1) (.imm 100) ⟨1, []⟩ ⟨4, []⟩ },
    { params := [], body := #[], term := .br .ult .w64 (.v 1) (.v 3) ⟨2, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .assign 4 (.bin .shl .w64 (.v 1) (.imm 2)),
        .store .w32 { base := some (.v 0), index := some (4, .one), disp := 24 } (.v 2),
        .assign 5 (.load .w64 .zero { base := some (.v 0), disp := 8 }) -- CSEs to v3 across disjoint store!
      ]
      term := .ret [.v 5] },
    { params := [], body := #[], term := .ret [.imm 0] },
    { params := [], body := #[], term := .ret [.imm 0] }
  ]
  expectOk "w5-header-memeq-disjoint-cse" pHdrCse [[0x100, 0, 77], [0x100, 5, 99]] (localCheck := fun q => do
    let loadCount := q.funcs[0]!.blocks.foldl (init := 0) fun acc b =>
      acc + b.body.foldl (init := 0) fun c s => match s with | .assign _ (.load ..) => c + 1 | _ => c
    unless loadCount == 1 do
      throw s!"expected 1 header load after disjoint-store CSE, got {loadCount}")

  -- T_w5_5: Intra-block repeated large 64-bit constant hoisting (`blake3 f15` `0x1ffffffff` pattern)
  let pIntraBig := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.bin .and .w64 (.v 0) (.imm 0x1ffffffff)),
        .assign 3 (.bin .shr .w64 (.v 2) (.imm 3)),
        .assign 4 (.bin .and .w64 (.v 1) (.imm 0x1ffffffff)),
        .assign 5 (.bin .shr .w64 (.v 4) (.imm 5)),
        .assign 6 (.bin .xor .w64 (.v 3) (.v 5))
      ]
      term := .ret [.v 6] }
  ]
  expectOk "w5-intra-block-large-const-hoist" pIntraBig [[0x123456789, 7], [0xffffffffffffffff, 1]] (localCheck := fun q => do
    let matCount := q.funcs[0]!.blocks[0]!.body.foldl (init := 0) fun c s =>
      match s with | .assign _ (.arg (.imm 0x1ffffffff)) => c + 1 | _ => c
    unless matCount == 1 do
      throw s!"expected 1 hoisted 0x1ffffffff materialization, got {matCount}")

  -- T_w5_6: Jump-threading constant arg into empty forward `.br` + critical-edge splitting
  let pThreadBr := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.imm 1]⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 1]⟩ },
    { params := [2], body := #[], term := .br .ult .w64 (.v 0) (.v 2) ⟨4, []⟩ ⟨5, []⟩ },
    { params := [], body := #[], term := .ret [.imm 11] },
    { params := [], body := #[], term := .ret [.imm 22] }
  ]
  let qThreadBr := mergeJumpAt pThreadBr 0
  unless qThreadBr.wellFormed do
    throw (IO.userError s!"[w5-thread-const-br] ill-formed: {qThreadBr.check}")
  match evalEqual pThreadBr qThreadBr [[0, 0], [1, 0], [0, 5], [10, 5]] (clock := 200) with
  | .error e => throw (IO.userError s!"[w5-thread-const-br] {e}")
  | .ok () => pure ()

  -- T_p3_1: Cross-block `.w32` & `.w8` constant-offset store-to-load forwarding (mask elided on narrow ALU)
  let pNarrowFwd := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[
        .assign 3 (.bin .add .w32 (.v 1) (.v 2)),
        .assign 4 (.bin .xor .w8 (.v 1) (.v 2)),
        .store .w32 { base := some (.v 0), disp := 24 } (.v 3),
        .store .w8 { base := some (.v 0), disp := 28 } (.v 4)
      ]
      term := .jump ⟨1, []⟩ },
    { params := []
      body := #[
        .assign 5 (.load .w32 .zero { base := some (.v 0), disp := 24 }),
        .assign 6 (.load .w8 .zero { base := some (.v 0), disp := 28 }),
        .assign 7 (.bin .add .w64 (.v 5) (.v 6))
      ]
      term := .ret [.v 7] }
  ]
  expectOk "p3-w32-w8-cross-block-fwd" pNarrowFwd [[0x100, 0x123456789, 0x99], [0x100, 0xffffffff, 1]] (localCheck := fun q => do
    let loads := q.funcs[0]!.blocks.foldl (init := 0) fun acc b =>
      acc + b.body.foldl (init := 0) fun c s => match s with | .assign _ (.load ..) => c + 1 | _ => c
    let masks := q.funcs[0]!.blocks.foldl (init := 0) fun acc b =>
      acc + b.body.foldl (init := 0) fun c s =>
        match s with
        | .assign _ (.bin .and .w64 _ (.imm 0xffffffff)) => c + 1
        | .assign _ (.bin .and .w64 _ (.imm 0xff)) => c + 1
        | _ => c
    unless loads == 0 && masks == 0 do
      throw s!"expected 0 loads and 0 redundant masks after w32/w8 forwarding, got loads={loads} masks={masks}")

  -- T_p3_2: Preheader `limit ≤ len` 2-way BCE loop versioning (raw `i < limit`)
  let pLoopBce := mkProg <| mkFunc [0, 1, 2] 1 #[
    -- v0 = arr, v1 = limit, v2 = len
    { params := [], body := #[], term := .jump ⟨1, [.imm 0, .imm 0]⟩ },
    { params := [3, 4], body := #[], term := .br .ult .w64 (.v 3) (.v 1) ⟨2, []⟩ ⟨5, []⟩ },
    { params := [], body := #[], term := .br .uge .w64 (.v 3) (.v 2) ⟨4, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .assign 5 (.bin .shl .w64 (.v 3) (.imm 2)),
        .store .w32 { base := some (.v 0), index := some (5, .one), disp := 24 } (.v 3),
        .assign 6 (.bin .add .w64 (.v 4) (.v 3)),
        .assign 7 (.bin .add .w64 (.v 3) (.imm 1))
      ]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  expectOk "p3-preheader-bce-loop" pLoopBce [[0x100, 5, 10], [0x100, 0, 0], [0x100, 8, 8], [0x100, 10, 4]]
    (localCheck := fun q => do
      -- Verify the fast loop was created (preheader branched on `limit ≤ len` into a fast loop with no trap!)
      let hasFastLoop := q.funcs[0]!.blocks.any fun b =>
        match b.term with | .br .ule .w64 (.v 1) (.v 2) _ _ => true | _ => false
      unless hasFastLoop do
        throw s!"expected preheader `limit ≤ len` guard in {repr q.funcs[0]!.blocks}"
      -- Perf #7: trivial `.ret` exit is cloned directly for fast loop with 0 extra exit jump trampolines!
      let retBlocks := q.funcs[0]!.blocks.foldl (init := 0) fun acc b =>
        match b.term with | .ret _ => acc + 1 | _ => acc
      unless retBlocks == 2 do
        throw s!"expected 2 direct `.ret` exit blocks (orig + fast, 0 exit hop trampolines), got {retBlocks}")

  -- T_p3_3: Straight-line constant-index `len ≥ K` hoisting + `.w32` store-to-load forwarding
  let pConstBce := mkProg <| mkFunc [0, 1] 1 #[
    -- v0 = arr, v1 = len; checks 0 < len, 2 < len, 7 < len
    { params := [], body := #[], term := .br .uge .w64 (.imm 0) (.v 1) ⟨4, []⟩ ⟨1, []⟩ },
    { params := []
      body := #[.store .w32 { base := some (.v 0), disp := 24 } (.imm 11)]
      term := .br .uge .w64 (.imm 2) (.v 1) ⟨5, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[.store .w32 { base := some (.v 0), disp := 32 } (.imm 22)]
      term := .br .uge .w64 (.imm 7) (.v 1) ⟨6, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .assign 2 (.load .w32 .zero { base := some (.v 0), disp := 24 }),
        .assign 3 (.load .w32 .zero { base := some (.v 0), disp := 32 }),
        .assign 4 (.bin .add .w64 (.v 2) (.v 3))
      ]
      term := .ret [.v 4] },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .trap }
  ]
  expectOk "p3-const-idx-bce-hoist" pConstBce [[0x100, 16], [0x100, 8], [0x100, 3], [0x100, 0]]
    (localCheck := fun q => do
      let hasGuard8 := match q.funcs[0]!.blocks[0]!.term with
        | .br .uge .w64 (.v 1) (.imm 8) _ _ => true | _ => false
      unless hasGuard8 do
        throw s!"expected hoisted `len ≥ 8` guard at block 0, got {repr q.funcs[0]!.blocks[0]!.term}")

  -- T_p3_4 (Perf #1): Unrelated `< 2^58` bound in scope must NOT keep `[arr + 8]` alive across
  -- a loop with an unbounded scaled store `[arr + 24 + idx * 8]` (otherwise `Lir.Opt.check` rejects!)
  let pUnrelBound := mkProg <| mkFunc [0, 1, 2] 1 #[
    -- v0 = arr, v1 = limit (unbounded!), v2 = unrelated byte source
    { params := []
      body := #[
        .assign 3 (.load .w8 .zero { base := some (.v 2), disp := 0 }),  -- unrelated `v3 ≤ 255` fact!
        .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 8 })  -- header load `[arr + 8]`
      ]
      term := .jump ⟨1, [.imm 0, .v 4]⟩ },
    { params := [5, 6], body := #[], term := .br .ult .w64 (.v 5) (.v 1) ⟨2, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .store .w64 { base := some (.v 0), index := some (5, .eight), disp := 24 } (.v 3),
        .assign 7 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 8 (.bin .add .w64 (.v 6) (.v 7)),
        .assign 9 (.bin .add .w64 (.v 5) (.imm 1))
      ]
      term := .jump ⟨1, [.v 9, .v 8]⟩ },
    { params := [], body := #[], term := .ret [.v 6] }
  ]
  expectOk "p3-perf1-unrelated-bound58" pUnrelBound [[0x100, 4, 0x100], [0x100, 0, 0x100]]

  -- T_p3_5 (Perf #2): Strict `iv < limit` with tagged `iv >>> 1` bounds check:
  -- (a) when `iv` is NOT proven odd and `limit` is NOT proven even, do NOT bloat/clone loop!
  let pTaggedUnproven := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    -- v0 = arr, v1 = limit (unknown parity), v2 = len, v3 = start iv (unknown parity)
    { params := [], body := #[], term := .jump ⟨1, [.v 3, .imm 0]⟩ },
    { params := [4, 5], body := #[], term := .br .ult .w64 (.v 4) (.v 1) ⟨2, []⟩ ⟨5, []⟩ },
    { params := []
      body := #[.assign 6 (.bin .shr .w64 (.v 4) (.imm 1))]
      term := .br .uge .w64 (.v 6) (.v 2) ⟨4, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .assign 7 (.bin .add .w64 (.v 5) (.v 6)),
        .assign 8 (.bin .add .w64 (.v 4) (.imm 1))
      ]
      term := .jump ⟨1, [.v 8, .v 7]⟩ },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .ret [.v 5] }
  ]
  expectOk "p3-perf2-tagged-unproven-no-bloat" pTaggedUnproven
    [[0x100, 3, 1, 2], [0x100, 5, 10, 0], [0x100, 0, 0, 0]]
    (localCheck := fun q => do
      -- Should NOT have cloned the loop (block count stays ≤ 6)
      unless q.funcs[0]!.blocks.size ≤ 6 do
        throw s!"expected no loop cloning when tagged iv parity is unknown, got {q.funcs[0]!.blocks.size} blocks")

  -- (b) when `iv` IS proven odd (`1`, `+ 2`), DO emit `(limit >>> 1) ≤ len` guard and fold fast-loop trap!
  let pTaggedOdd := mkProg <| mkFunc [0, 1, 2] 1 #[
    -- v0 = arr, v1 = limit, v2 = len; iv starts at 1 and increments by 2 (inductively odd!)
    { params := [], body := #[], term := .jump ⟨1, [.imm 1, .imm 0]⟩ },
    { params := [3, 4], body := #[], term := .br .ult .w64 (.v 3) (.v 1) ⟨2, []⟩ ⟨5, []⟩ },
    { params := []
      body := #[.assign 5 (.bin .shr .w64 (.v 3) (.imm 1))]
      term := .br .uge .w64 (.v 5) (.v 2) ⟨4, []⟩ ⟨3, []⟩ },
    { params := []
      body := #[
        .assign 6 (.bin .add .w64 (.v 4) (.v 5)),
        .assign 7 (.bin .add .w64 (.v 3) (.imm 2))
      ]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  expectOk "p3-perf2-tagged-odd-bce" pTaggedOdd [[0x100, 11, 5], [0x100, 10, 5], [0x100, 11, 2]]
    (localCheck := fun q => do
      let hasGuard := q.funcs[0]!.blocks.any fun b =>
        match b.term with | .br .ule .w64 _ (.v 2) _ _ => true | _ => false
      unless hasGuard do
        throw s!"expected `(limit >>> 1) ≤ len` guard for odd tagged iv, got {repr q.funcs[0]!.blocks}")

  -- T_p3_6 (Fix #1a): `.shr` untag & `addr [x+x+1]` retag CSE across `.call` (`buildAfterCallInv`)
  let pCallCse : Program := {
    funcs := #[
      mkFunc [0] 1 #[
        { params := []
          body := #[
            .assign 1 (.bin .shr .w64 (.v 0) (.imm 1)),
            .assign 2 (.addr { base := some (.v 1), index := some (1, .one), disp := 1 }),
            .call [3] 1 [.v 1],
            .assign 4 (.bin .shr .w64 (.v 0) (.imm 1)),
            .assign 5 (.addr { base := some (.v 4), index := some (4, .one), disp := 1 }),
            .assign 6 (.bin .add .w64 (.v 3) (.v 5))
          ]
          term := .ret [.v 6] }
      ],
      mkFunc [0] 1 #[
        { params := [], body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 7))], term := .ret [.v 1] }
      ]
    ],
    main := 0
  }
  expectOk "p3-after-call-addr-shr-cse" pCallCse [[5], [101], [0]] (localCheck := fun q => do
    let shrs := q.funcs[0]!.blocks[0]!.body.foldl (init := 0) fun acc s =>
      match s with | .assign _ (.bin .shr .w64 ..) => acc + 1 | _ => acc
    unless shrs == 1 do
      throw s!"expected 1 shr after cross-call CSE, got {shrs} in {repr q.funcs[0]!.blocks}")

  -- T_p3_7 (Fix #1b): narrow `.w32` ALU redundant `& 0xffffffff` elision across block edge & `.call`
  let pEdgeNarrow : Program := {
    funcs := #[
      mkFunc [0, 1] 1 #[
        { params := []
          body := #[.assign 2 (.bin .add .w32 (.v 0) (.v 1))]
          term := .jump ⟨1, []⟩ },
        { params := []
          body := #[
            .call [3] 1 [.v 2],
            .assign 4 (.bin .and .w64 (.v 2) (.imm 0xffffffff)),
            .assign 5 (.bin .add .w64 (.v 3) (.v 4))
          ]
          term := .ret [.v 5] }
      ],
      mkFunc [0] 1 #[
        { params := [], body := #[.assign 1 (.bin .xor .w64 (.v 0) (.imm 3))], term := .ret [.v 1] }
      ]
    ],
    main := 0
  }
  expectOk "p3-cross-edge-narrow-mask" pEdgeNarrow [[0x123456789, 5], [0xffffffff, 1]] (localCheck := fun q => do
    let masks := q.funcs[0]!.blocks.foldl (init := 0) fun acc b =>
      acc + b.body.foldl (init := 0) fun c s =>
        match s with | .assign _ (.bin .and .w64 _ (.imm 0xffffffff)) => c + 1 | _ => c
    unless masks == 0 do
      throw s!"expected 0 redundant 0xffffffff masks across edge+call, got {masks}")

  -- T_p3_8 (Fix #4a): Multi-block loop-header BCE (`fuel == 0` followed by `iv < limit`)
  let pMultiHdrBce := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    -- v0 = arr, v1 = limit, v2 = len, v3 = fuel
    { params := [], body := #[], term := .jump ⟨1, [.v 3, .imm 0, .imm 0]⟩ },
    { params := [4, 5, 6], body := #[], term := .br .eq .w64 (.v 4) (.imm 0) ⟨6, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[.assign 7 (.bin .sub .w64 (.v 4) (.imm 1))]
      term := .br .ult .w64 (.v 5) (.v 1) ⟨3, []⟩ ⟨7, []⟩ },
    { params := [], body := #[], term := .br .uge .w64 (.v 5) (.v 2) ⟨5, []⟩ ⟨4, []⟩ },
    { params := []
      body := #[
        .assign 8 (.bin .add .w64 (.v 6) (.v 5)),
        .assign 9 (.bin .add .w64 (.v 5) (.imm 1))
      ]
      term := .jump ⟨1, [.v 7, .v 9, .v 8]⟩ },
    { params := [], body := #[], term := .trap },
    { params := [], body := #[], term := .ret [.v 6] },
    { params := [], body := #[], term := .ret [.v 6] }
  ]
  expectOk "p3-multi-hdr-bce" pMultiHdrBce [[0x100, 5, 10, 20], [0x100, 5, 5, 3], [0x100, 10, 4, 20]]
    (localCheck := fun q => do
      let hasGuard := q.funcs[0]!.blocks.any fun b =>
        match b.term with | .br .ule .w64 (.v 1) (.v 2) _ _ => true | _ => false
      unless hasGuard do
        throw s!"expected preheader `limit ≤ len` guard past fuel check, got {repr q.funcs[0]!.blocks}")
  -- Regression test for `splitMixedDispatchFunc` target-bounds guard & cold-flag preservation.
  let mkMixedDispFunc (m1Target : Label) : Func :=
    mkFunc [0, 1] 1 #[
      -- b0 (hot entry): branch to hot b1 or cold pred b6
      { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨6, []⟩ },
      -- b1 (hot): branch to hot relay b10 or helper b9 (keeps b4/b7 reachable, avoids critical edges)
      { params := [], body := #[], term := .br .eq .w64 (.v 1) (.imm 0) ⟨10, []⟩ ⟨9, []⟩ },
      -- b2 (dispatch d): branch to hops m1=3 and m2=5
      { params := [2], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨5, []⟩ },
      -- b3 (hop m1): jump to `m1Target`
      { params := [], body := #[], term := .jump ⟨m1Target, []⟩ },
      -- b4 (inside (d, m2)): distinct exit block
      { params := [], body := #[], term := .ret [.imm 42] },
      -- b5 (hop m2): jump to b8 (> m2)
      { params := [], body := #[], term := .jump ⟨8, []⟩ },
      -- b6 (cold pred, > m2): jump to dispatch b2
      { params := [], body := #[], term := .jump ⟨2, [.v 0]⟩, cold := true },
      -- b7 (outside, > m2): exit block
      { params := [], body := #[], term := .ret [.imm 77] },
      -- b8 (outside, > m2): exit block
      { params := [], body := #[], term := .ret [.imm 88] },
      -- b9 (outside, > m2): split edges to b4 and b7 via b11 and b12
      { params := [], body := #[], term := .br .eq .w64 (.v 1) (.imm 1) ⟨11, []⟩ ⟨12, []⟩ },
      -- b10 (hot pred, > m2): jump to dispatch b2
      { params := [], body := #[], term := .jump ⟨2, [.v 0]⟩ },
      -- b11 (outside, > m2): edge-split relay to b4
      { params := [], body := #[], term := .jump ⟨4, []⟩ },
      -- b12 (outside, > m2): edge-split relay to b7
      { params := [], body := #[], term := .jump ⟨7, []⟩ }
    ] "mixedDisp"
  let fMixedBad := mkMixedDispFunc 4
  match (mkProg fMixedBad).check with
  | .error e => throw (IO.userError s!"[split-mixed-dispatch-bad] input ill-formed: {e}")
  | .ok () => pure ()
  if (splitMixedDispatchFunc fMixedBad).isSome then
    throw (IO.userError
      "[split-mixed-dispatch-bad] expected none when hop targets block inside (d, m2)")
  let fMixedGood := mkMixedDispFunc 7
  match (mkProg fMixedGood).check with
  | .error e => throw (IO.userError s!"[split-mixed-dispatch-good] input ill-formed: {e}")
  | .ok () => pure ()
  match splitMixedDispatchFunc fMixedGood with
  | none => throw (IO.userError "[split-mixed-dispatch-good] expected some for outside hop targets")
  | some f' =>
      match (mkProg f').check with
      | .error e => throw (IO.userError s!"[split-mixed-dispatch-good] output ill-formed: {e}")
      | .ok () => pure ()
      unless f'.blocks.size == fMixedGood.blocks.size + 3 do
        throw (IO.userError
          s!"[split-mixed-dispatch-good] expected {fMixedGood.blocks.size + 3} blocks, got {f'.blocks.size}")
      unless f'.blocks[2]!.cold && !f'.blocks[6]!.cold && !f'.blocks[7]!.cold && !f'.blocks[8]!.cold do
        throw (IO.userError
          "[split-mixed-dispatch-good] expected original dispatch cold and hot copy blocks non-cold")
      match evalEqual (mkProg fMixedGood) (mkProg f') [[0, 0], [0, 1], [0, 2], [1, 0]] with
      | .error e => throw (IO.userError s!"[split-mixed-dispatch-good] {e}")
      | .ok () => pure ()
  -- Positive test: RPO block relabeling eliminates fake non-loop backward edges
  let fFakeBack : Func :=
    mkFunc [0] 1 #[
      { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ },
      { params := [1], body := #[.assign 2 (.bin .add .w64 (.v 1) (.imm 10))], term := .ret [.v 2] },
      { params := [], body := #[.assign 3 (.bin .add .w64 (.v 0) (.imm 1))], term := .jump ⟨1, [.v 3]⟩ },
      { params := [], body := #[.assign 4 (.bin .add .w64 (.v 0) (.imm 2))], term := .jump ⟨1, [.v 4]⟩ }
    ] "fakeBack"
  let pFakeBack := mkProg fFakeBack
  match findRpoRelabelPerm fFakeBack with
  | none => throw (IO.userError "[relabel-rpo] expected some permutation for fake backward edges")
  | some perm =>
      match relabelSite pFakeBack 0 perm with
      | none => throw (IO.userError "[relabel-rpo] relabelSite rejected valid RPO perm")
      | some q =>
          unless q.wellFormed do throw (IO.userError s!"[relabel-rpo] ill-formed: {q.check}")
          match evalEqual pFakeBack q [[0], [1], [42]] with
          | .error e => throw (IO.userError s!"[relabel-rpo] {e}")
          | .ok () => pure ()
          if (findRpoRelabelPerm q.funcs[0]!).isSome then
            throw (IO.userError "[relabel-rpo] expected no fake backward edges remaining after relabel")
  -- Positive test: `brOvf .addC` non-overflow fact (`v0 + 6` ok => `v0 + 2` ok)
  let pOvfFact := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .brOvf .addC 1 (.v 0) (.imm 6) ⟨1, []⟩ ⟨3, []⟩ },
    { params := [], body := #[], term := .brOvf .addC 2 (.v 0) (.imm 2) ⟨2, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 3 (.bin .add .w64 (.v 1) (.v 2))], term := .ret [.v 3] },
    { params := [], body := #[], term := .ret [.imm 999], cold := true },
    { params := [], body := #[], term := .ret [.imm 888], cold := true }
  ] "ovfFact"
  expectOk "ovf-ok-facts" pOvfFact [[0], [10], [0xfffffffffffffff9], [0xfffffffffffffffd]]
    (localCheck := fun q => do
      let nOvf := (q.funcs[0]!.blocks.filter fun b => b.term matches .brOvf ..).size
      unless nOvf == 1 do
        throw s!"expected second brOvf (v0 + 2) folded by v0 + 6 non-overflow fact, got {nOvf} brOvfs")
  -- Positive test: `(x &&& m) == 0` -> `tz` fusion in `select`
  let pAndTz := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[
        .assign 3 (.bin .and .w8 (.v 0) (.imm 128)),
        .assign 4 (.select .eq .w8 (.v 3) (.imm 0) (.v 1) (.v 2))
      ]
      term := .ret [.v 4] }
  ] "andTz"
  expectOk "and-tz-select" pAndTz [[0, 10, 20], [127, 10, 20], [128, 10, 20], [255, 10, 20]]
    (localCheck := fun q => do
      let hasTz := q.funcs[0]!.blocks.any fun b =>
        b.body.any fun s => match s with | .assign _ (.select .tz .w8 ..) => true | _ => false
      unless hasTz do
        throw s!"expected (x &&& 128) == 0 fused into select.tz.8, got {repr q.funcs[0]!.blocks}")
  -- Positive test: Collatz-shaped cold diamond guard hoisting with cold outside use
  let pColdDiam := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0, .v 1, .v 2]⟩ },
    { params := [3, 4, 5], body := #[], term := .br .eq .w64 (.v 3) (.imm 0) ⟨8, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.assign 6 (.bin .sub .w64 (.v 3) (.imm 1))],
      term := .br .tnz .w64 (.v 4) (.imm 2) ⟨5, []⟩ ⟨3, []⟩ },
    { params := [], body := #[.assign 7 (.bin .shr .w64 (.v 4) (.imm 1))],
      term := .brOvf .addC 8 (.v 5) (.imm 2) ⟨4, []⟩ ⟨9, []⟩ },
    { params := [], body := #[], term := .jump ⟨1, [.v 6, .v 7, .v 8]⟩ },
    { params := [], body := #[],
      term := .br .ugt .w64 (.v 4) (.imm 0x5555555555555555) ⟨10, []⟩ ⟨6, []⟩ },
    { params := [], body := #[.assign 9 (.bin .add .w64 (.v 4) (.imm 1))],
      term := .brOvf .addC 10 (.v 5) (.imm 2) ⟨7, []⟩ ⟨11, []⟩ },
    { params := [], body := #[], term := .jump ⟨1, [.v 6, .v 9, .v 10]⟩ },
    { params := [], body := #[], term := .ret [.v 5] },
    { params := [], body := #[], term := .ret [.v 7], cold := true },
    { params := [], body := #[], term := .ret [.v 4], cold := true },
    { params := [], body := #[], term := .ret [.v 9], cold := true }
  ] "coldDiam"
  expectOk "cold-diamond-guard-hoist" pColdDiam
    [[5, 7, 1], [5, 10, 1], [3, 7, 0xfffffffffffffffe], [3, 0x6000000000000000, 1]]
  IO.println "  [ok] w32/w8 cross-block forwarding, preheader limit≤len BCE, const-index len≥K hoisting, Perf #1/#2/#4/#7, Fix #1/#4, splitMixedDispatch, relabel/ovf-facts/and-tz/cold-diamond"

/-! ## 2. Negative-control unsound mutant suite -/

def negativeControls : IO Nat := do
  let mut count := 0
  let checkMut (label : String) (p m : Program) : IO Unit := do
    expectRejected label p m
  -- M1: Wrong magic multiplier (m + 1 for d = 10)
  let pDiv10 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .udiv .w64 (.v 0) (.imm 10))], term := .ret [.v 1] }
  ]
  let m1 := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .limb 2 3 (.mulWide64 (.v 0) (.imm (0xcccccccccccccccd + 1))),
        .assign 1 (.bin .shr .w64 (.v 3) (.imm 3))
      ]
      term := .ret [.v 1] }
  ]
  checkMut "magic-m+1" pDiv10 m1; count := count + 1

  -- M2: Wrong magic shift (s - 1 for d = 10)
  let m2 := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .limb 2 3 (.mulWide64 (.v 0) (.imm 0xcccccccccccccccd)),
        .assign 1 (.bin .shr .w64 (.v 3) (.imm 2))
      ]
      term := .ret [.v 1] }
  ]
  checkMut "magic-s-1" pDiv10 m2; count := count + 1

  -- M3: Unsound narrow-width identity (`add.32 v0 0 -> v0`)
  let pNarrow := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .add .w32 (.v 0) (.imm 0))], term := .ret [.v 1] }
  ]
  let m3 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .ret [.v 0] }
  ]
  checkMut "narrow-add32-id" pNarrow m3; count := count + 1

  -- M4: Unsound hoisting of variable-divisor `udiv` into preheader
  let pHoistDiv := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 2, .imm 0]⟩ },
    { params := [3, 4], body := #[], term := .br .eq .w64 (.v 3) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 5 (.bin .udiv .w64 (.v 0) (.v 1)),
        .assign 6 (.bin .add .w64 (.v 4) (.v 5)),
        .assign 7 (.bin .sub .w64 (.v 3) (.imm 1))
      ]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  let m4 := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := [], body := #[.assign 5 (.bin .udiv .w64 (.v 0) (.v 1))], term := .jump ⟨1, [.v 2, .imm 0]⟩ },
    { params := [3, 4], body := #[], term := .br .eq .w64 (.v 3) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 6 (.bin .add .w64 (.v 4) (.v 5)),
        .assign 7 (.bin .sub .w64 (.v 3) (.imm 1))
      ]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { params := [], body := #[], term := .ret [.v 4] }
  ]
  checkMut "hoist-var-udiv" pHoistDiv m4; count := count + 1

  -- M5: Unsound hoisting of `.load` into preheader
  let pHoistLoad := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 1, .imm 0]⟩ },
    { params := [2, 3], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
        .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 6 (.bin .sub .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨1, [.v 6, .v 5]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  let m5 := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[.assign 4 (.load .w64 .zero { base := some (.v 0), disp := 0 })],
      term := .jump ⟨1, [.v 1, .imm 0]⟩ },
    { params := [2, 3], body := #[], term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨2, []⟩ },
    { params := []
      body := #[
        .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
        .assign 6 (.bin .sub .w64 (.v 2) (.imm 1))
      ]
      term := .jump ⟨1, [.v 6, .v 5]⟩ },
    { params := [], body := #[], term := .ret [.v 3] }
  ]
  checkMut "hoist-load" pHoistLoad m5; count := count + 1

  -- M6: Unsound DSE deleting a live store
  let pLiveStore := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[.store .w64 { base := some (.v 0), disp := 0 } (.v 1)]
      term := .ret [.imm 0] }
  ]
  let m6 := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .ret [.imm 0] }
  ]
  checkMut "dse-live-store" pLiveStore m6; count := count + 1

  -- M7: Unsound DSE across may-aliasing load from unknown base `v1`
  let pAliasLoad := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    { params := []
      body := #[
        .store .w64 { base := some (.v 0), disp := 0 } (.v 2),
        .assign 4 (.load .w64 .zero { base := some (.v 1), disp := 0 }),
        .store .w64 { base := some (.v 0), disp := 0 } (.v 3)
      ]
      term := .ret [.v 4] }
  ]
  let m7 := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    { params := []
      body := #[
        .assign 4 (.load .w64 .zero { base := some (.v 1), disp := 0 }),
        .store .w64 { base := some (.v 0), disp := 0 } (.v 3)
      ]
      term := .ret [.v 4] }
  ]
  checkMut "dse-across-alias-load" pAliasLoad m7; count := count + 1

  -- M8: Unsound store-to-load forwarding across may-aliasing store
  let pAliasStore := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    { params := []
      body := #[
        .store .w64 { base := some (.v 0), disp := 0 } (.v 2),
        .store .w64 { base := some (.v 1), disp := 0 } (.v 3),
        .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 0 })
      ]
      term := .ret [.v 4] }
  ]
  let m8 := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
    { params := []
      body := #[
        .store .w64 { base := some (.v 0), disp := 0 } (.v 2),
        .store .w64 { base := some (.v 1), disp := 0 } (.v 3)
      ]
      term := .ret [.v 2] }
  ]
  checkMut "fwd-across-alias-store" pAliasStore m8; count := count + 1

  -- M9: Unsound branch fold without dominating fact
  let pBr := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.imm 10] },
    { params := [], body := #[], term := .ret [.imm 20] }
  ]
  let m9 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, []⟩ },
    { params := [], body := #[], term := .ret [.imm 10] }
  ]
  checkMut "unfounded-br-fold" pBr m9; count := count + 1

  -- M10: Unsound `brOvf` fold without interval proof
  let pOvf := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .brOvf .addC 1 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 1] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  let m10 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 1))], term := .jump ⟨1, []⟩ },
    { params := [], body := #[], term := .ret [.v 1] }
  ]
  checkMut "unfounded-brovf-fold" pOvf m10; count := count + 1

  -- M11: Dropping a back-edge clock charge (turning back-edge `1 -> 1` into forward edge `0 -> 1` -> infinite loop)
  let pLoop := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0]⟩ },
    { params := [1], body := #[], term := .jump ⟨1, [.v 1]⟩ }
  ]
  let m11 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨1, [.v 0]⟩ },
    { params := [1], body := #[], term := .ret [.v 1] }
  ]
  checkMut "drop-backedge-loop" pLoop m11; count := count + 1

  -- M12: Dropped `.call` statement
  let pCall : Program :=
    { main := 0
      funcs := #[
        mkFunc [0] 1 #[{ params := [], body := #[.call [1] 1 [.v 0]], term := .ret [.v 1] }] "caller",
        mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.v 0] }] "callee"
      ] }
  let m12 : Program :=
    { main := 0
      funcs := #[
        mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.v 0] }] "caller",
        mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.v 0] }] "callee"
      ] }
  checkMut "dropped-call" pCall m12; count := count + 1

  -- M13: Corrupted `.call` argument
  let m13 : Program :=
    { main := 0
      funcs := #[
        mkFunc [0] 1 #[{ params := [], body := #[.call [1] 1 [.imm 0]], term := .ret [.v 1] }] "caller",
        mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.v 0] }] "callee"
      ] }
  checkMut "corrupted-call-arg" pCall m13; count := count + 1

  -- M14: Corrupted `.fail` resource tag (`.heap` vs `.stack`)
  let pFail := mkProg <| mkFunc [0] 1 #[{ params := [], body := #[], term := .fail .heap }]
  let m14 := mkProg <| mkFunc [0] 1 #[{ params := [], body := #[], term := .fail .stack }]
  checkMut "corrupted-fail-tag" pFail m14; count := count + 1

  -- M15: Wrong return value
  let pRet := mkProg <| mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.v 0] }]
  let m15 := mkProg <| mkFunc [0] 1 #[{ params := [], body := #[], term := .ret [.imm 0] }]
  checkMut "wrong-ret-val" pRet m15; count := count + 1

  -- M16: Invalid rotate shift sum (`12 + 19 = 31 ≠ 32`)
  let pBadRot := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.bin .shr .w32 (.v 0) (.imm 12)),
        .assign 2 (.bin .shl .w32 (.v 0) (.imm 19)),
        .assign 3 (.bin .or .w32 (.v 1) (.v 2))
      ]
      term := .ret [.v 3] }
  ]
  let m16 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 3 (.bin .ror .w32 (.v 0) (.imm 12))], term := .ret [.v 3] }
  ]
  checkMut "bad-rotate-sum" pBadRot m16; count := count + 1

  -- M17: Unsound even-`addC` tag cancellation on unconstrained (possibly odd) operands!
  let pBadTagAdd := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.bin .sub .w64 (.v 0) (.imm 1)),
        .assign 3 (.bin .sub .w64 (.v 1) (.imm 1))
      ]
      term := .brOvf .addC 4 (.v 2) (.v 3) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.assign 5 (.bin .add .w64 (.v 4) (.imm 1))], term := .ret [.v 5] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  let m17 := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[.assign 2 (.bin .sub .w64 (.v 0) (.imm 1))]
      term := .brOvf .addC 5 (.v 2) (.v 1) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 5] },
    { params := [], body := #[], term := .fail .natOverflow }
  ]
  checkMut "unfounded-even-addC-cancel" pBadTagAdd m17; count := count + 1

  -- M18: Unsound odd-bit-2 unwrap (`(x & 3) == 1 -> tz x 2`) without oddness fact!
  let pBadBit2 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[.assign 1 (.bin .and .w64 (.v 0) (.imm 3))],
      term := .br .eq .w64 (.v 1) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.imm 1] },
    { params := [], body := #[], term := .ret [.imm 0] }
  ]
  let m18 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .br .tz .w64 (.v 0) (.imm 2) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.imm 1] },
    { params := [], body := #[], term := .ret [.imm 0] }
  ]
  checkMut "unfounded-odd-bit2-unwrap" pBadBit2 m18; count := count + 1

  -- M19: Structural precondition rejection — `inlineCallSite` rejects callee with non-empty entry params
  let pBadInline : Program :=
    { main := 0
      funcs := #[
        mkFunc [0] 1 #[{ params := [], body := #[.call [1] 1 [.v 0]], term := .ret [.v 1] }] "c",
        mkFunc [0] 1 #[{ params := [1], body := #[], term := .ret [.v 0] }] "badCallee"
      ] }
  if (inlineCallSite pBadInline 0 0 0).isSome then
    throw (IO.userError "[NEGATIVE CONTROL FAILED: bad-inline-entry-params] inlineCallSite accepted!")
  count := count + 1

  -- M20: Structural precondition rejection — `unrollLoopSite` rejects entry block `h = 0`
  let pBadUnroll := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨0, []⟩ }
  ]
  if (unrollLoopSite pBadUnroll 0 0 2).isSome then
    throw (IO.userError "[NEGATIVE CONTROL FAILED: bad-unroll-h0] unrollLoopSite accepted h=0!")
  count := count + 1

  -- M21: Structural precondition rejection — `ifConvDiamondSite` rejects impure arm with `.store`!
  let pBadIfConv := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[.store .w64 { base := some (.v 1), disp := 0 } (.imm 1)], term := .jump ⟨3, [.imm 1]⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.imm 2]⟩ },
    { params := [2], body := #[], term := .ret [.v 2] }
  ]
  if (ifConvDiamondSite pBadIfConv 0 0).isSome then
    throw (IO.userError "[NEGATIVE CONTROL FAILED: bad-ifconv-store] ifConvDiamondSite accepted impure store!")
  count := count + 1

  -- M22: Structural precondition rejection — `mergeJumpSite` rejects clock-changing merge (`a < e.target ≤ b`)!
  let pBadMerge := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .jump ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.v 0] },
    { params := [], body := #[], term := .jump ⟨1, []⟩ }
  ]
  if (mergeJumpSite pBadMerge 0 0 2).isSome then
    throw (IO.userError "[NEGATIVE CONTROL FAILED: bad-merge-clock] mergeJumpSite accepted clock-changing merge!")
  count := count + 1

  -- M23: Unsound self-store elimination of a mutated value (`v1 + 1 ≠ v1` loaded from `[v0+8]`)!
  let pMutSelfStore := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 2 (.bin .add .w64 (.v 1) (.imm 1))
      ]
      term := .jump ⟨1, []⟩ },
    { params := []
      body := #[.store .w64 { base := some (.v 0), disp := 8 } (.v 2)]
      term := .ret [.v 1] }
  ]
  let m23 := mkProg <| mkFunc [0] 1 #[
    { params := []
      body := #[
        .assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 2 (.bin .add .w64 (.v 1) (.imm 1))
      ]
      term := .jump ⟨1, []⟩ },
    { params := [], body := #[], term := .ret [.v 1] }
  ]
  checkMut "mutated-self-store" pMutSelfStore m23; count := count + 1

  -- M24: Unsound self-store elimination across an intervening may-aliasing store (`[v1+8]` may alias `[v0+8]`)!
  let pAliasSelfStore := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .store .w64 { base := some (.v 1), disp := 8 } (.imm 77)
      ]
      term := .jump ⟨1, []⟩ },
    { params := []
      body := #[.store .w64 { base := some (.v 0), disp := 8 } (.v 2)]
      term := .ret [.v 2] }
  ]
  let m24 := mkProg <| mkFunc [0, 1] 1 #[
    { params := []
      body := #[
        .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .store .w64 { base := some (.v 1), disp := 8 } (.imm 77)
      ]
      term := .jump ⟨1, []⟩ },
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  checkMut "alias-self-store" pAliasSelfStore m24; count := count + 1

  -- M25: Structural precondition rejection — param-substituting `mergeJumpSite` rejects non-local param!
  let pNonLocalParam := mkProg <| mkFunc [0, 1] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 0]⟩ },
    { params := [], body := #[], term := .jump ⟨3, [.v 1]⟩ },
    { params := [2], body := #[], term := .jump ⟨4, []⟩ },
    { params := [], body := #[], term := .ret [.v 2] }
  ]
  if (mergeJumpSite pNonLocalParam 0 1 3).isSome then
    throw (IO.userError "[NEGATIVE CONTROL FAILED: nonlocal-param-merge] mergeJumpSite accepted non-local param!")
  count := count + 1

  -- M26: `relabelSite` rejects invalid permutations (non-0 entry, duplicates, wrong length, out-of-range)
  let pRelabNeg := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], body := #[], term := .ret [.imm 1] },
    { params := [], body := #[], term := .ret [.imm 2] }
  ]
  for badPerm in [[1, 0, 2], [0, 1, 1], [0, 1], [0, 1, 5], []] do
    if (relabelSite pRelabNeg 0 badPerm).isSome then
      throw (IO.userError s!"[NEGATIVE CONTROL FAILED: relabel-bad-perm] relabelSite accepted {badPerm}!")
  count := count + 1

  -- M27: Unsound `brOvf .addC` fold — `v0 + 6` non-overflow does NOT imply `v0 + 8` non-overflow!
  let pOvfBad := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .brOvf .addC 1 (.v 0) (.imm 6) ⟨1, []⟩ ⟨3, []⟩ },
    { params := [], body := #[], term := .brOvf .addC 2 (.v 0) (.imm 8) ⟨2, []⟩ ⟨4, []⟩ },
    { params := [], body := #[.assign 3 (.bin .add .w64 (.v 1) (.v 2))], term := .ret [.v 3] },
    { params := [], body := #[], term := .ret [.imm 999], cold := true },
    { params := [], body := #[], term := .ret [.imm 888], cold := true }
  ]
  let m27 := mkProg <| mkFunc [0] 1 #[
    { params := [], body := #[], term := .brOvf .addC 1 (.v 0) (.imm 6) ⟨1, []⟩ ⟨3, []⟩ },
    { params := [], body := #[.assign 2 (.bin .add .w64 (.v 0) (.imm 8))], term := .jump ⟨2, []⟩ },
    { params := [], body := #[.assign 3 (.bin .add .w64 (.v 1) (.v 2))], term := .ret [.v 3] },
    { params := [], body := #[], term := .ret [.imm 999], cold := true },
    { params := [], body := #[], term := .ret [.imm 888], cold := true }
  ]
  checkMut "ovf-ok-fact-overshoot" pOvfBad m27; count := count + 1

  -- M28: Unsound `(v0 &&& 128) == 0` -> `tnz` polarity flip in `select`
  let pAndTzNeg := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[
        .assign 3 (.bin .and .w8 (.v 0) (.imm 128)),
        .assign 4 (.select .eq .w8 (.v 3) (.imm 0) (.v 1) (.v 2))
      ]
      term := .ret [.v 4] }
  ]
  let m28 := mkProg <| mkFunc [0, 1, 2] 1 #[
    { params := []
      body := #[.assign 4 (.select .tnz .w8 (.v 0) (.imm 128) (.v 1) (.v 2))]
      term := .ret [.v 4] }
  ]
  checkMut "and-tz-polarity-flip" pAndTzNeg m28; count := count + 1

  pure count

/-! ## 3. `Lir.Gen` property-based fuzz testing -/

def fuzzSuite (numPrograms : Nat := 100) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut changed := 0
  for i in [:numPrograms] do
    let seed : UInt64 := UInt64.ofNat (0x9e3779b97f4a7c15 * (i + 1) + 42)
    let raw := (IxCCTests.Lir.Gen.program {} seed).1
    let p := raw.splitCriticalEdges
    if p.wellFormed then
      let qLocal := Lir.Opt.runLocal p
      unless qLocal.wellFormed do
        throw (IO.userError s!"[fuzz #{i}] Lir.Opt.runLocal produced ill-formed program: {qLocal.check}")
      unless Lir.Opt.check p qLocal do
        throw (IO.userError s!"[fuzz #{i}] Lir.Opt.check rejected Lir.Opt.runLocal output")
      let q := Lir.Opt.run p
      unless q.wellFormed do
        throw (IO.userError s!"[fuzz #{i}] Lir.Opt.run produced ill-formed program: {q.check}")
      if q != p then changed := changed + 1
      let mainF := p.funcs[p.main]!
      let args := (List.range mainF.params.length).map fun j => UInt64.ofNat ((i * 17 + j * 31 + 3) % 97)
      for clk in [0, 5, 50, 200] do
        let d1 := digest (Lir.eval p clk args flatMem testCtx)
        let dLoc := digest (Lir.eval qLocal clk args flatMem testCtx)
        if d1 != .stuck then
          unless d1 == dLoc do
            throw (IO.userError s!"[fuzz #{i} clk={clk}] runLocal eval mismatch: orig={repr d1}, local={repr dLoc}")
          if d1 != .timeout then
            let dFull := digest (Lir.eval q (clk * 16 + 200) args flatMem testCtx)
            unless d1 == dFull do
              throw (IO.userError s!"[fuzz #{i} clk={clk}] run eval mismatch: orig={repr d1}, opt={repr dFull}")
      checked := checked + 1
  pure (checked, changed)

/-! ## 4. K1 & K2/K3 before-vs-after measurement harness -/

private def compileLoweredOpt (l : IxCC.Rt.Lowered) : Except String IxCCTests.Rt.Machine.Compiled := do
  let optProg := Lir.Opt.run l.program
  let lOpt : IxCC.Rt.Lowered := { l with program := optProg }
  let (xv, _) ← (Xv.Select.run optProg).mapError fun e => s!"selection: {e.form}: {e.reason}"
  let cfgOpt := lOpt.config IxCCTests.Rt.Machine.testProvenance
  let r ← (Xv.Alloc.run cfgOpt.env xv).mapError (s!"allocation: " ++ ·)
  let a ← (Backend.emit r.program cfgOpt).mapError toString
  let whole ← (Backend.compileOpt l.program (l.config IxCCTests.Rt.Machine.testProvenance)).mapError toString
  unless whole.object == a.object do throw "Backend.compileOpt produced a different object than emit!"
  pure { lir := lOpt, xv, xl := r.program, artifact := a }

private def measureOne (name : String) (l : IxCC.Rt.Lowered) (sym : String) (args : List Nat)
    (fuel : Nat := 1 <<< 30) : IO String := do
  let pOrig := l.program
  let pLocal := Lir.Opt.runLocal pOrig
  unless pLocal.wellFormed && Lir.Opt.check pOrig pLocal do
    throw (IO.userError s!"[{name}] Lir.Opt.check rejected runLocal Lir!")
  let pOpt := Lir.Opt.run pOrig
  unless pOpt.wellFormed do
    throw (IO.userError s!"[{name}] optimized Lir not wellFormed: {pOpt.check}")
  let ccOrig ← IO.ofExcept (IxCCTests.Rt.Machine.compile l)
  let ccOpt ← IO.ofExcept (compileLoweredOpt l)
  let msOrig ← IO.ofExcept (IxCCTests.Rt.Machine.initMachines ccOrig)
  let (eOrig, msOrig') ← IO.ofExcept <| ← IO.lazyPure fun _ =>
    IxCCTests.Rt.Machine.runExport ccOrig sym (args.map UInt64.ofNat) msOrig fuel
  let msOpt ← IO.ofExcept (IxCCTests.Rt.Machine.initMachines ccOpt)
  let (eOpt, msOpt') ← IO.ofExcept <| ← IO.lazyPure fun _ =>
    IxCCTests.Rt.Machine.runExport ccOpt sym (args.map UInt64.ofNat) msOpt fuel
  unless eOrig.status == eOpt.status && eOrig.value == eOpt.value do
    throw (IO.userError s!"[{name}] result mismatch! orig=({eOrig.status},{eOrig.value}) opt=({eOpt.status},{eOpt.value})")
  let stmtsBefore := countStmts pOrig
  let stmtsAfter := countStmts pOpt
  let bytesBefore := ccOrig.artifact.encoded.text.size
  let bytesAfter := ccOpt.artifact.encoded.text.size
  let typedBefore := msOrig'.typedSteps - msOrig.typedSteps
  let typedAfter := msOpt'.typedSteps - msOpt.typedSteps
  let bstepsBefore := msOrig'.byteSteps - msOrig.byteSteps
  let bstepsAfter := msOpt'.byteSteps - msOpt.byteSteps
  let pct (b a : Nat) : String :=
    if b == 0 then "0.0%"
    else if a ≤ b then
      let d := (b - a) * 1000 / b
      s!"-{d / 10}.{d % 10}%"
    else
      let d := (a - b) * 1000 / b
      s!"+{d / 10}.{d % 10}%"
  pure s!"  {name} {args}: stmts {stmtsBefore}→{stmtsAfter} ({pct stmtsBefore stmtsAfter}), \
    text {bytesBefore}→{bytesAfter}B ({pct bytesBefore bytesAfter}), \
    typed {typedBefore}→{typedAfter} ({pct typedBefore typedAfter}), \
    bytes {bstepsBefore}→{bstepsAfter} ({pct bstepsBefore bstepsAfter}), \
    status={eOpt.status.toNat}, val={eOpt.value.toNat}"

def benchK1 : IO (Array String) := do
  let runs : List (String × List Nat) :=
    [("sum-loop", [5000]), ("collatz", [27]), ("prime-count", [100]),
     ("gcd", [1071, 462]), ("fib", [13]), ("sfib", [1000]),
     ("ackermann", [3, 3]), ("tak", [12, 12, 8, 4]), ("even-odd", [1001])]
  let mut out := #[]
  for (name, args) in runs do
    let (_, art) ← IxCCTests.Pipeline.compileIn name (← IxCCTests.Pipeline.benchInput name)
    let some root := art.roots.head? | throw (IO.userError s!"{name}: no root")
    let line ← measureOne name art.lowered root.symbol args
    out := out.push line
  pure out

def benchK2K3 : IO (Array String) := do
  let mut out := #[]
  -- K2: heap-allocating list & tree program from `IxCCTests.Rt.Cases` (`values'`)
  let cVal := IxCCTests.Rt.Cases.cfgOf IxCCTests.Rt.Cases.values'
  let (lVal, _) ← IxCCTests.Rt.Cases.lirOf cVal
  -- Function 2 builds a list, function 4 builds a binary tree!
  for (label, fnIdx, args) in [("k2-list-build", 2, [20]), ("k2-tree-build", 4, [4])] do
    let some sym := lVal.roots.lookup fnIdx
      | throw (IO.userError s!"{label}: root {fnIdx} not found")
    let line ← measureOne label lVal sym args
    out := out.push line
  -- K3-style constant division by 10 & 10^19 (`NatLib.toDecimal` pattern!)
  let div10Prog := IxCCTests.Rt.Cases.prog [
    ([0], .bind 1 (.prim .natDiv [IxCCTests.Rt.Cases.v 0, IxCCTests.Rt.Cases.n 10]) (.ret (IxCCTests.Rt.Cases.v 1)))
  ]
  let mod10Prog := IxCCTests.Rt.Cases.prog [
    ([0], .bind 1 (.prim .natMod [IxCCTests.Rt.Cases.v 0, IxCCTests.Rt.Cases.n 10]) (.ret (IxCCTests.Rt.Cases.v 1)))
  ]
  for (label, fp, args) in [("k3-natDiv10", div10Prog, [123456789]), ("k3-natMod10", mod10Prog, [123456789])] do
    let (l, _) ← IxCCTests.Rt.Cases.lirOf (IxCCTests.Rt.Cases.cfgOf fp)
    let some (_, sym) := l.roots.head? | throw (IO.userError s!"{label}: no root")
    let line ← measureOne label l sym args
    out := out.push line
  pure out

end IxCCTests.Lir.Opt
