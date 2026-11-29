import IxCC.Recheck.Rc.Produce
import IxCC.Fir.Semantics
import IxCCTests.Exe.Session

/-! # End-to-End Certified RC Array Lowering Tests (Native x86-64 + `Fir.run` Agreement)

Compiles `Fir.Program`s using all 10 supported `Src.ArrOp`s (`empty`, `replicate`, `size`, `get`,
`set`, `push`, `pop`, `append`, `extract`, `copySlice`) through the complete certified RC route
(`Recheck.RcReplay.produceArrFir` → `Own.Plain.Certificate.admit` → `Cfg.Rc.checkScopedProgram` →
`Cfg.Rc.Public.lowerUnified` → `Xv.Select` → `Xv.Validate` → `Backend.lay` → `Backend.finish` →
`Recheck.RcReplay.runArrFir`), links each emitted ELF64 `.o` into a standalone seccomp-confined
x86-64 executable via `TestShell.writeExe`, executes natively on the host x86-64 CPU, and checks:
1. Core lifecycle (`empty`, `push`, `size`, `get`, `set`, `pop`, 2x class growth, empty `ctor0`);
2. Shared COW aliasing (`set`, `push`, `pop` on aliased arrays + double-consume `push a a`, `set a 0 a`);
3. Bulk operations (`replicate` including `replicate 0`, `append` including empty & self-append,
   `extract` including empty/clamped/inverted, `copySlice` unique/COW/self-aliasing);
4. Deep nested reclamation (`Array (Pair (Array Nat) (Array Nat))`) in a tight 16 KB arena +
   native `cx_drop` recycling check (zero bump growth on repeated allocation);
5. Negative controls: out-of-bounds `get`/`set` trap natively (status 4) matching `Fir.run = .trap`;
6. Negative controls: fail-closed rejection of unsupported ops (`ofList`, `toList`);
7. Byte-identity control: array-free programs produce 100% byte-identical `Lir.Program` and ELF `.o`
   bytes under `Cfg.Rc.Public.lowerUnified` vs `Cfg.Rc.Public.lower`. -/

set_option autoImplicit false

namespace IxCCTests.Array.RcLowerTest

open IxCC
open IxCCTests.Exe

/-! ## Shared FIR Construction Helpers -/

def kFalse : Key.CtorKey := .src 10
def kTrue  : Key.CtorKey := .src 11
def kPair  : Key.CtorKey := .src 12

def testCtors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kPair,  tag := 2, arity := 2 }]

def testKnown : Lam.Known :=
  { boolFalse := some kFalse, boolTrue := some kTrue }

def pairCtor : Fir.CtorInfo :=
  { key := kPair, tag := 2, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

mutual
def maxVarCode : Fir.Code → Nat
  | .bind x _ k => max x (maxVarCode k)
  | .jp _ ps _ b k => max (ps.foldl max 0) (max (maxVarCode b) (maxVarCode k))
  | .case x alts d => max x (max (maxVarAlts alts) (maxVarOpt d))
  | .jmp .. | .ret _ | .tcall .. | .trap => 0
def maxVarAlts : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxVarCode b) (maxVarAlts rest)
def maxVarOpt : Option Fir.Code → Nat
  | none => 0
  | some c => maxVarCode c
end

mutual
def maxJoinCode : Fir.Code → Nat
  | .bind _ _ k => maxJoinCode k
  | .jp j _ _ b k => max (j + 1) (max (maxJoinCode b) (maxJoinCode k))
  | .case _ alts d => max (maxJoinAlts alts) (maxJoinOpt d)
  | .jmp j _ => j + 1
  | .ret _ | .tcall .. | .trap => 0
def maxJoinAlts : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxJoinCode b) (maxJoinAlts rest)
def maxJoinOpt : Option Fir.Code → Nat
  | none => 0
  | some c => maxJoinCode c
end

def mkFun (id : Nat) (params : List Nat) (body : Fir.Code) : Fir.Fun :=
  { key := .const id []
    params := params.map (·, .tobj)
    body
    vars := max (params.foldl max 0) (maxVarCode body) + 1
    joins := maxJoinCode body }

def mkProg (funs : List Fir.Fun) (exports : List Nat) : Fir.Program :=
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports
    ctors := testCtors
    known := testKnown }

def v (x : Nat) : Fir.Arg := .var x
def lit (n : Nat) : Fir.Arg := .lit (.nat n)

def arr (op : Src.ArrOp) (args : List Fir.Arg) : Fir.Rhs := .prim (.arr op) args
def natOp (op : Lam.Prim) (a b : Fir.Arg) : Fir.Rhs := .prim op [a, b]

def ifBool (cond : Nat) (tBranch fBranch : Fir.Code) : Fir.Code :=
  .case cond [.mk kTrue tBranch, .mk kFalse fBranch] none

/-! ## Native Execution Harness -/

def mem : TestShell.Mem := { stack := 65536, region := 262144 }
def regionSize : Nat := 262144
def testBudget : Nat := 65536 - 4096

structure Harness where
  s : Session.Session
  base : Nat
  assertions : IO.Ref Nat

def require (h : Harness) (c : Bool) (label : String) : IO Unit := do
  h.assertions.modify (· + 1)
  unless c do throw (IO.userError s!"FAIL RcLowerTest: {label}")

def contextAt (h : Harness) (offset : Int) : Nat := Int.toNat (h.base + 64 + offset)

def ctxField (h : Harness) (offset : Int) : IO Nat :=
  return (← Session.readWord h.s (contextAt h offset)).toNat

def putword (h : Harness) (p val : Nat) : IO Unit :=
  Session.writeWord h.s p val

def freshArena (h : Harness) (capacity : Nat := 131072) : IO Nat := do
  putword h (contextAt h (-48)) testBudget
  let (rax, _, ok) ← Session.call h.s 0 [h.base, regionSize, testBudget]
  require h (ok && rax == 0) "cx_init succeeds"
  let start ← ctxField h (-40)
  require h (start % 64 == 0 && start + capacity ≤ h.base + regionSize) "arena aligned and bounded"
  putword h (contextAt h (-32)) (start + capacity)
  return start

def invoke (h : Harness) (fnIdx : Nat) (args : List Nat) : IO (Nat × Nat) := do
  let (rax, rdx, ok) ← Session.call h.s fnIdx (h.base :: args)
  require h ok s!"native callee-saved registers & rsp preserved (fnIdx={fnIdx})"
  return (rax.toNat, rdx.toNat)

def compileAndRun (logs : System.FilePath) (tag : String) (fir : Fir.Program)
    (names : List String) (runBody : Harness → IO Unit) : IO Nat := do
  let cfg : Recheck.Config := { names }
  let (_, art) ← match Recheck.RcReplay.produceArrFir cfg fir with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL produceArrFir({tag}): {e.render}")
  let objBytes := art.backend.object
  let exportSyms := "cx_init" :: "cx_drop" :: names.map (fun n => s!"cx_{n}")
  let exePath := logs / s!"rc-arr-{tag}"
  match TestShell.writeExe mem exportSyms objBytes with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe({tag}): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile exePath exeBytes
    IO.setAccessRights exePath { user := { read := true, write := true, execution := true } }
  Session.withSession exePath (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok s!"{tag}: guarded native stack & region"
    runBody h
    h.assertions.get

def evalFirNat (fir : Fir.Program) (fn : Nat) (args : List Nat) (fuel : Nat := 100000) :
    IO Nat := do
  match Fir.run fir fuel fn (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat n)) => pure n
  | other => throw (IO.userError s!"FAIL Fir.run(fn={fn}, args={args}): unexpected {repr other}")

def expectFirTrap (fir : Fir.Program) (fn : Nat) (args : List Nat) (fuel : Nat := 100000) :
    IO Unit := do
  match Fir.run fir fuel fn (args.map fun n => .lit (.nat n)) with
  | .trap => pure ()
  | other => throw (IO.userError s!"FAIL Fir.run(fn={fn}, args={args}): expected .trap, got {repr other}")

/-- Call exported function at `fnIdx` (2 + exportPos) natively and assert exact `Nat` agreement
with `Fir.run`. -/
def checkNatAgree (h : Harness) (fir : Fir.Program) (exportPos : Nat) (args : List Nat)
    (label : String) : IO Unit := do
  let expected ← evalFirNat fir exportPos args
  let (rax, rdx) ← invoke h (2 + exportPos) args
  require h (rax == 0) s!"{label}: native status 0 (got {rax})"
  require h (rdx % 2 == 1) s!"{label}: tagged Nat result (got word {rdx})"
  require h (rdx / 2 == expected)
    s!"{label}: native={rdx / 2} matches Fir.run={expected}"

/-! ## Test 1: Core Array Lifecycle (`empty`, `push`, `size`, `get`, `set`, `pop`, growth) -/

def progLifecycle : Fir.Program :=
  -- f0(v0 = n): build #[1, 4, 7, ..., 3*(n-1)+1], set mid to 777, pop last, sum + 1000*size
  let f0Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .jp 0 [2, 3] true
      ( -- j0(v2 = i, v3 = a)
        .bind 4 (natOp .natBlt (v 2) (v 0)) <|
        ifBool 4
          ( .bind 5 (natOp .natMul (v 2) (lit 3)) <|
            .bind 6 (natOp .natAdd (v 5) (lit 1)) <|
            .bind 7 (arr .push [v 3, v 6]) <|
            .bind 8 (natOp .natAdd (v 2) (lit 1)) <|
            .jmp 0 [v 8, v 7] )
          ( .bind 9 (arr .size [v 3]) <|
            .bind 10 (natOp .natBeq (v 9) (lit 0)) <|
            ifBool 10
              ( .ret (lit 0) )
              ( .bind 11 (natOp .natDiv (v 9) (lit 2)) <|
                .bind 12 (arr .set [v 3, v 11, lit 777]) <|
                .bind 13 (arr .pop [v 12]) <|
                .bind 14 (arr .size [v 13]) <|
                .jp 1 [15, 16] true
                  ( -- j1(v15 = k, v16 = acc)
                    .bind 17 (natOp .natBlt (v 15) (v 14)) <|
                    ifBool 17
                      ( .bind 18 (arr .get [v 13, v 15]) <|
                        .bind 19 (natOp .natAdd (v 16) (v 18)) <|
                        .bind 20 (natOp .natAdd (v 15) (lit 1)) <|
                        .jmp 1 [v 20, v 19] )
                      ( .bind 21 (natOp .natMul (v 14) (lit 1000)) <|
                        .bind 22 (natOp .natAdd (v 16) (v 21)) <|
                        .ret (v 22) ) )
                  ( .jmp 1 [lit 0, lit 0] ) ) ) )
      ( .jmp 0 [lit 0, v 1] )
  -- f1(): pop empty -> empty; push 42 then pop -> empty
  let f1Body : Fir.Code :=
    .bind 0 (arr .empty [lit 0]) <|
    .bind 1 (arr .pop [v 0]) <|
    .bind 2 (arr .size [v 1]) <|
    .bind 3 (arr .push [v 1, lit 42]) <|
    .bind 4 (arr .pop [v 3]) <|
    .bind 5 (arr .size [v 4]) <|
    .bind 6 (natOp .natMul (v 2) (lit 10)) <|
    .bind 7 (natOp .natAdd (v 6) (v 5)) <|
    .bind 8 (natOp .natAdd (v 7) (lit 7)) <|
    .ret (v 8)
  mkProg [mkFun 0 [0] f0Body, mkFun 1 [] f1Body] [0, 1]

/-! ## Test 2: Shared COW Aliasing & Self-Consuming Double Occurrences -/

def progCowAliasing : Fir.Program :=
  -- f0(v0 = x): build a = #[x, x+10, x+20, x+30]; keep a live across set/push/pop
  let f0Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .bind 3 (natOp .natAdd (v 0) (lit 10)) <|
    .bind 4 (arr .push [v 2, v 3]) <|
    .bind 5 (natOp .natAdd (v 0) (lit 20)) <|
    .bind 6 (arr .push [v 4, v 5]) <|
    .bind 7 (natOp .natAdd (v 0) (lit 30)) <|
    .bind 8 (arr .push [v 6, v 7]) <|
    -- COW set/push/pop all sharing `v8`
    .bind 9  (arr .set [v 8, lit 1, lit 999]) <|
    .bind 10 (arr .push [v 8, lit 555]) <|
    .bind 11 (arr .pop [v 8]) <|
    -- Inspect original `a` (v8), `b` (v9), `c` (v10), `d` (v11)
    .bind 12 (arr .get [v 8, lit 1]) <|
    .bind 13 (arr .get [v 8, lit 3]) <|
    .bind 14 (arr .get [v 9, lit 1]) <|
    .bind 15 (arr .get [v 9, lit 2]) <|
    .bind 16 (arr .get [v 10, lit 4]) <|
    .bind 17 (arr .size [v 10]) <|
    .bind 18 (arr .get [v 11, lit 2]) <|
    .bind 19 (arr .size [v 11]) <|
    .bind 20 (natOp .natAdd (v 12) (v 13)) <|
    .bind 21 (natOp .natAdd (v 20) (v 14)) <|
    .bind 22 (natOp .natAdd (v 21) (v 15)) <|
    .bind 23 (natOp .natAdd (v 22) (v 16)) <|
    .bind 24 (natOp .natMul (v 17) (lit 1000)) <|
    .bind 25 (natOp .natAdd (v 23) (v 24)) <|
    .bind 26 (natOp .natAdd (v 25) (v 18)) <|
    .bind 27 (natOp .natMul (v 19) (lit 10000)) <|
    .bind 28 (natOp .natAdd (v 26) (v 27)) <|
    .ret (v 28)
  -- f1(v0 = x): self-nesting `push a a` and `set b 0 b` (double-consume aliasing!)
  let f1Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .bind 3 (natOp .natAdd (v 0) (lit 5)) <|
    .bind 4 (arr .push [v 2, v 3]) <|
    .bind 5 (arr .push [v 4, v 4]) <|     -- b = #[x, x+5, #[x, x+5]]
    .bind 6 (arr .get [v 5, lit 2]) <|    -- inner = #[x, x+5]
    .bind 7 (arr .get [v 6, lit 0]) <|    -- x
    .bind 8 (arr .get [v 6, lit 1]) <|    -- x+5
    .bind 9 (arr .get [v 5, lit 1]) <|    -- x+5
    .bind 10 (arr .set [v 5, lit 0, v 5]) <| -- c = #[b, x+5, #[x, x+5]]
    .bind 11 (arr .get [v 10, lit 0]) <|  -- b
    .bind 12 (arr .get [v 11, lit 1]) <|  -- x+5
    .bind 13 (natOp .natMul (v 8) (lit 10)) <|
    .bind 14 (natOp .natAdd (v 7) (v 13)) <|
    .bind 15 (natOp .natMul (v 9) (lit 100)) <|
    .bind 16 (natOp .natAdd (v 14) (v 15)) <|
    .bind 17 (natOp .natMul (v 12) (lit 1000)) <|
    .bind 18 (natOp .natAdd (v 16) (v 17)) <|
    .ret (v 18)
  mkProg [mkFun 0 [0] f0Body, mkFun 1 [0] f1Body] [0, 1]

/-! ## Test 3: Bulk Operations (`replicate`, `append`, `extract`, `copySlice`) -/

def progBulkOps : Fir.Program :=
  -- f0(v0 = n): replicate 0 on heap cell (releases!) + replicate n on heap inner array + sum
  let f0Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, lit 7]) <|
    .bind 3 (arr .push [v 2, lit 8]) <|
    .bind 4 (arr .replicate [lit 0, v 3]) <|   -- releases `v3`!
    .bind 5 (arr .size [v 4]) <|               -- 0
    .bind 6 (arr .empty [lit 0]) <|
    .bind 7 (arr .push [v 6, lit 11]) <|
    .bind 8 (arr .push [v 7, lit 22]) <|
    .bind 9 (arr .replicate [v 0, v 8]) <|     -- n copies of #[11, 22]
    .bind 10 (arr .size [v 9]) <|
    .jp 0 [11, 12] true
      ( .bind 13 (natOp .natBlt (v 11) (v 10)) <|
        ifBool 13
          ( .bind 14 (arr .get [v 9, v 11]) <|
            .bind 15 (arr .get [v 14, lit 0]) <|
            .bind 16 (arr .get [v 14, lit 1]) <|
            .bind 17 (natOp .natAdd (v 15) (v 16)) <|
            .bind 18 (natOp .natAdd (v 12) (v 17)) <|
            .bind 19 (natOp .natAdd (v 11) (lit 1)) <|
            .jmp 0 [v 19, v 18] )
          ( .bind 20 (natOp .natAdd (v 12) (v 5)) <|
            .ret (v 20) ) )
      ( .jmp 0 [lit 0, lit 0] )
  -- f1(v0 = x): append empty+a, a+empty, a+b, and self-append (ab+ab)
  let f1Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .bind 3 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 4 (arr .push [v 2, v 3]) <|
    .bind 5 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 6 (arr .push [v 4, v 5]) <|         -- a = #[x, x+1, x+2]
    .bind 7 (arr .empty [lit 0]) <|
    .bind 8 (natOp .natAdd (v 0) (lit 10)) <|
    .bind 9 (arr .push [v 7, v 8]) <|
    .bind 10 (natOp .natAdd (v 0) (lit 20)) <|
    .bind 11 (arr .push [v 9, v 10]) <|       -- b = #[x+10, x+20]
    .bind 12 (arr .empty [lit 0]) <|
    .bind 13 (arr .append [v 12, v 6]) <|     -- empty ++ a
    .bind 14 (arr .empty [lit 0]) <|
    .bind 15 (arr .append [v 13, v 14]) <|    -- (empty ++ a) ++ empty
    .bind 16 (arr .append [v 15, v 11]) <|    -- a ++ b (len 5)
    .bind 17 (arr .append [v 16, v 16]) <|    -- self-append! (len 10)
    .bind 18 (arr .size [v 17]) <|
    .bind 19 (arr .get [v 17, lit 0]) <|
    .bind 20 (arr .get [v 17, lit 3]) <|
    .bind 21 (arr .get [v 17, lit 5]) <|
    .bind 22 (arr .get [v 17, lit 9]) <|
    .bind 23 (natOp .natMul (v 18) (lit 1000)) <|
    .bind 24 (natOp .natAdd (v 23) (v 19)) <|
    .bind 25 (natOp .natAdd (v 24) (v 20)) <|
    .bind 26 (natOp .natAdd (v 25) (v 21)) <|
    .bind 27 (natOp .natAdd (v 26) (v 22)) <|
    .ret (v 27)
  -- f2(v0 = lo, v1 = hi): extract #[10, 20, 30, 40, 50] lo hi -> 1000*size + sum
  let f2Body : Fir.Code :=
    .bind 2 (arr .empty [lit 0]) <|
    .bind 3 (arr .push [v 2, lit 10]) <|
    .bind 4 (arr .push [v 3, lit 20]) <|
    .bind 5 (arr .push [v 4, lit 30]) <|
    .bind 6 (arr .push [v 5, lit 40]) <|
    .bind 7 (arr .push [v 6, lit 50]) <|
    .bind 8 (arr .extract [v 7, v 0, v 1]) <|
    .bind 9 (arr .size [v 8]) <|
    .jp 0 [10, 11] true
      ( .bind 12 (natOp .natBlt (v 10) (v 9)) <|
        ifBool 12
          ( .bind 13 (arr .get [v 8, v 10]) <|
            .bind 14 (natOp .natAdd (v 11) (v 13)) <|
            .bind 15 (natOp .natAdd (v 10) (lit 1)) <|
            .jmp 0 [v 15, v 14] )
          ( .bind 16 (natOp .natMul (v 9) (lit 1000)) <|
            .bind 17 (natOp .natAdd (v 16) (v 11)) <|
            .ret (v 17) ) )
      ( .jmp 0 [lit 0, lit 0] )
  -- f3(v0 = x): copySlice COW extending, unique in-place, and self-aliasing overlapping
  let f3Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 3 (arr .push [v 1, v 2]) <|
    .bind 4 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 5 (arr .push [v 3, v 4]) <|
    .bind 6 (natOp .natAdd (v 0) (lit 3)) <|
    .bind 7 (arr .push [v 5, v 6]) <|
    .bind 8 (natOp .natAdd (v 0) (lit 4)) <|
    .bind 9 (arr .push [v 7, v 8]) <|
    .bind 10 (natOp .natAdd (v 0) (lit 5)) <|
    .bind 11 (arr .push [v 9, v 10]) <|       -- src = #[x+1, x+2, x+3, x+4, x+5]
    .bind 12 (arr .empty [lit 0]) <|
    .bind 13 (arr .push [v 12, lit 100]) <|
    .bind 14 (arr .push [v 13, lit 101]) <|
    .bind 15 (arr .push [v 14, lit 102]) <|
    .bind 16 (arr .push [v 15, lit 103]) <|   -- dst = #[100, 101, 102, 103]
    -- COW copySlice (dst kept live below!) extending dst to len 6: #[100, 101, x+2, x+3, x+4, x+5]
    .bind 17 (arr .copySlice [v 11, lit 1, v 16, lit 2, lit 4]) <|
    -- Unique in-place copySlice overwriting [1..4): #[100, x+1, x+2, x+3, x+4, x+5]
    .bind 18 (arr .copySlice [v 11, lit 0, v 17, lit 1, lit 3]) <|
    -- Self-aliasing overlapping copySlice [0..3) -> [2..5): #[100, x+1, 100, x+1, x+2, x+5]
    .bind 19 (arr .copySlice [v 18, lit 0, v 18, lit 2, lit 3]) <|
    .bind 20 (arr .get [v 16, lit 2]) <|      -- original dst[2] == 102
    .bind 21 (arr .size [v 19]) <|            -- 6
    .bind 22 (arr .get [v 19, lit 0]) <|
    .bind 23 (arr .get [v 19, lit 1]) <|
    .bind 24 (arr .get [v 19, lit 2]) <|
    .bind 25 (arr .get [v 19, lit 3]) <|
    .bind 26 (arr .get [v 19, lit 4]) <|
    .bind 27 (arr .get [v 19, lit 5]) <|
    .bind 28 (natOp .natMul (v 21) (lit 10000)) <|
    .bind 29 (natOp .natAdd (v 28) (v 20)) <|
    .bind 30 (natOp .natAdd (v 29) (v 22)) <|
    .bind 31 (natOp .natAdd (v 30) (v 23)) <|
    .bind 32 (natOp .natAdd (v 31) (v 24)) <|
    .bind 33 (natOp .natAdd (v 32) (v 25)) <|
    .bind 34 (natOp .natAdd (v 33) (v 26)) <|
    .bind 35 (natOp .natAdd (v 34) (v 27)) <|
    .ret (v 35)
  mkProg [mkFun 0 [0] f0Body, mkFun 1 [0] f1Body, mkFun 2 [0, 1] f2Body, mkFun 3 [0] f3Body]
    [0, 1, 2, 3]

/-! ## Test 4: Deep Nested Reclamation in Tight Bounded Arena + `cx_drop` -/

def progNestedReclaim : Fir.Program :=
  -- f0(v0 = iters): loop allocating nested Array (Pair (Array Nat) (Array Nat)) + replicate array
  let f0Body : Fir.Code :=
    .jp 0 [1, 2] true
      ( .bind 3 (natOp .natBlt (v 1) (v 0)) <|
        ifBool 3
          ( .bind 4 (arr .empty [lit 0]) <|
            .bind 5 (arr .push [v 4, v 1]) <|
            .bind 6 (natOp .natAdd (v 1) (lit 1)) <|
            .bind 7 (arr .push [v 5, v 6]) <|
            .bind 8 (natOp .natAdd (v 1) (lit 2)) <|
            .bind 9 (arr .push [v 7, v 8]) <|
            .bind 10 (natOp .natAdd (v 1) (lit 3)) <|
            .bind 11 (arr .push [v 9, v 10]) <|       -- in0 = #[k, k+1, k+2, k+3]
            .bind 12 (arr .replicate [lit 4, v 6]) <| -- in1 = #[k+1, k+1, k+1, k+1]
            .bind 13 (.ctor pairCtor [v 11, v 12]) <| -- Pair(in0, in1)
            .bind 14 (arr .replicate [lit 4, v 8]) <| -- in2 = #[k+2, k+2, k+2, k+2]
            .bind 15 (arr .empty [lit 0]) <|
            .bind 16 (arr .push [v 15, v 13]) <|
            .bind 17 (arr .push [v 16, v 14]) <|      -- outer = #[Pair(in0, in1), in2]
            .bind 18 (arr .get [v 17, lit 0]) <|      -- Pair(in0, in1)
            .bind 19 (.proj 18 kPair 0) <|            -- in0
            .bind 20 (arr .get [v 19, lit 2]) <|      -- k+2
            .bind 21 (arr .get [v 17, lit 1]) <|      -- in2
            .bind 22 (arr .get [v 21, lit 1]) <|      -- k+2
            .bind 23 (natOp .natAdd (v 2) (v 20)) <|
            .bind 24 (natOp .natAdd (v 23) (v 22)) <|
            .jmp 0 [v 6, v 24] )
          ( .ret (v 2) ) )
      ( .jmp 0 [lit 0, lit 0] )
  -- f1(v0 = base): returns a fresh nested heap Array #[Pair(#[base, base+1], #[base+2, base+3]), replicate 3 base]
  let f1Body : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .bind 3 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 4 (arr .push [v 2, v 3]) <|
    .bind 5 (arr .empty [lit 0]) <|
    .bind 6 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 7 (arr .push [v 5, v 6]) <|
    .bind 8 (natOp .natAdd (v 0) (lit 3)) <|
    .bind 9 (arr .push [v 7, v 8]) <|
    .bind 10 (.ctor pairCtor [v 4, v 9]) <|
    .bind 11 (arr .replicate [lit 3, v 0]) <|
    .bind 12 (arr .empty [lit 0]) <|
    .bind 13 (arr .push [v 12, v 10]) <|
    .bind 14 (arr .push [v 13, v 11]) <|
    .ret (v 14)
  mkProg [mkFun 0 [0] f0Body, mkFun 1 [0] f1Body] [0, 1]

/-! ## Test 5: Out-of-Bounds Traps (`get`, `set`, `get` on empty) -/

def progOobTraps : Fir.Program :=
  -- f0(v0 = n): get (replicate n 1) n -> trap
  let f0Body : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 1]) <|
    .bind 2 (arr .get [v 1, v 0]) <|
    .ret (v 2)
  -- f1(v0 = n): set (replicate n 1) n 42 -> trap
  let f1Body : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 1]) <|
    .bind 2 (arr .set [v 1, v 0, lit 42]) <|
    .bind 3 (arr .size [v 2]) <|
    .ret (v 3)
  -- f2(): get (empty 0) 0 -> trap
  let f2Body : Fir.Code :=
    .bind 0 (arr .empty [lit 0]) <|
    .bind 1 (arr .get [v 0, lit 0]) <|
    .ret (v 1)
  mkProg [mkFun 0 [0] f0Body, mkFun 1 [0] f1Body, mkFun 2 [] f2Body] [0, 1, 2]

/-! ## Test 6: Fail-Closed Unsupported Op Gate (`ofList`, `toList`) -/

def progUnsupported (op : Src.ArrOp) : Fir.Program :=
  let body : Fir.Code :=
    .bind 1 (arr op [v 0]) <|
    .ret (v 1)
  mkProg [mkFun 0 [0] body] [0]

/-! ## Test 7: Byte-Identity Control for Array-Free Programs -/

def progArrayFree : Fir.Program :=
  -- f0(v0 = n): build Pair(n, n+1), project fields, sum in a loop (zero array prims)
  let f0Body : Fir.Code :=
    .jp 0 [1, 2] true
      ( .bind 3 (natOp .natBlt (v 1) (v 0)) <|
        ifBool 3
          ( .bind 4 (natOp .natAdd (v 1) (lit 1)) <|
            .bind 5 (.ctor pairCtor [v 1, v 4]) <|
            .bind 6 (.proj 5 kPair 0) <|
            .bind 7 (.proj 5 kPair 1) <|
            .bind 8 (natOp .natAdd (v 6) (v 7)) <|
            .bind 9 (natOp .natAdd (v 2) (v 8)) <|
            .jmp 0 [v 4, v 9] )
          ( .ret (v 2) ) )
      ( .jmp 0 [lit 0, lit 0] )
  mkProg [mkFun 0 [0] f0Body] [0]

/-! ## Runner -/

def run (logs : System.FilePath) : IO Nat := do
  IO.FS.createDirAll logs
  let mut total := 0

  -- 1. Core array lifecycle
  let n1 ← compileAndRun logs "lifecycle" progLifecycle ["lifecycle", "pop_edge"] fun h => do
    let _ ← freshArena h
    for n in [0, 1, 2, 5, 16, 40, 100] do
      checkNatAgree h progLifecycle 0 [n] s!"lifecycle({n})"
    checkNatAgree h progLifecycle 1 [] "pop_edge()"
  total := total + n1
  IO.println s!"PASS RcLowerTest 1/7: core lifecycle (empty/push/size/get/set/pop + growth) [{n1} assertions]"

  -- 2. Shared COW aliasing & self-consuming ops
  let n2 ← compileAndRun logs "cow" progCowAliasing ["cow_ops", "self_nest"] fun h => do
    let _ ← freshArena h
    for x in [0, 7, 42] do
      checkNatAgree h progCowAliasing 0 [x] s!"cow_ops({x})"
      checkNatAgree h progCowAliasing 1 [x] s!"self_nest({x})"
  total := total + n2
  IO.println s!"PASS RcLowerTest 2/7: shared COW aliasing & self-nesting (push a a, set b 0 b) [{n2} assertions]"

  -- 3. Bulk ops (replicate, append, extract, copySlice)
  let n3 ← compileAndRun logs "bulk" progBulkOps
      ["test_replicate", "test_append", "test_extract", "test_copy_slice"] fun h => do
    let _ ← freshArena h
    for n in [0, 1, 5, 12] do
      checkNatAgree h progBulkOps 0 [n] s!"test_replicate({n})"
    for x in [0, 13, 100] do
      checkNatAgree h progBulkOps 1 [x] s!"test_append({x})"
      checkNatAgree h progBulkOps 3 [x] s!"test_copy_slice({x})"
    for (lo, hi) in [(1, 4), (3, 3), (2, 100), (4, 2), (0, 5)] do
      checkNatAgree h progBulkOps 2 [lo, hi] s!"test_extract({lo},{hi})"
  total := total + n3
  IO.println s!"PASS RcLowerTest 3/7: bulk ops (replicate/append/extract/copySlice) [{n3} assertions]"

  -- 4. Deep nested reclamation in tight 16 KB arena + cx_drop recycling
  let n4 ← compileAndRun logs "reclaim" progNestedReclaim ["stress_loop", "make_nested"] fun h => do
    let _ ← freshArena h 16384
    -- 120 iterations (~48+ KB cumulative allocation) MUST succeed inside 16 KB arena!
    checkNatAgree h progNestedReclaim 0 [120] "stress_loop(120) in 16KB arena"
    -- Allocate nested Array (Pair (Array Nat) (Array Nat)) and drop via cx_drop;
    -- second call MUST reuse every recycled cell with ZERO bump advancement!
    let _ ← freshArena h 16384
    let (rax1, ptr1) ← invoke h 3 [17]
    require h (rax1 == 0 && ptr1 % 2 == 0) "make_nested(17) returns live heap pointer"
    let bumpAfterFirst ← ctxField h (-40)
    let (raxDrop1, _) ← invoke h 1 [ptr1]
    require h (raxDrop1 == 0) "cx_drop(ptr1) succeeds"
    let (rax2, ptr2) ← invoke h 3 [99]
    require h (rax2 == 0 && ptr2 % 2 == 0) "make_nested(99) succeeds after cx_drop"
    let bumpAfterSecond ← ctxField h (-40)
    require h (bumpAfterSecond == bumpAfterFirst)
      s!"nested reclamation reused all cells with ZERO bump growth ({bumpAfterFirst} == {bumpAfterSecond})"
    let (raxDrop2, _) ← invoke h 1 [ptr2]
    require h (raxDrop2 == 0) "cx_drop(ptr2) succeeds"
  total := total + n4
  IO.println s!"PASS RcLowerTest 4/7: deep nested reclamation in 16KB arena + cx_drop recycling [{n4} assertions]"

  -- 5. Negative controls: native OOB traps (status 4) matching Fir.run = .trap
  expectFirTrap progOobTraps 0 [3]
  expectFirTrap progOobTraps 1 [3]
  expectFirTrap progOobTraps 2 []
  let n5 ← compileAndRun logs "oob" progOobTraps ["get_oob", "set_oob", "get_empty"] fun h => do
    let _ ← freshArena h
    let (rax0, _) ← invoke h 2 [3]
    require h (rax0 == 4) s!"get_oob(3) traps natively (expected status 4, got {rax0})"
    let (rax1, _) ← invoke h 3 [3]
    require h (rax1 == 4) s!"set_oob(3) traps natively (expected status 4, got {rax1})"
    let (rax2, _) ← invoke h 4 []
    require h (rax2 == 4) s!"get_empty() traps natively (expected status 4, got {rax2})"
  total := total + n5 + 3
  IO.println s!"PASS RcLowerTest 5/7: negative controls OOB get/set traps (status 4 == Fir.run .trap) [{n5 + 3} assertions]"

  -- 6. Negative controls: fail-closed gate rejects ofList and toList
  for (op, name) in [(Src.ArrOp.ofList, "ofList"), (Src.ArrOp.toList, "toList")] do
    match Recheck.RcReplay.produceArrFir { names := [name] } (progUnsupported op) with
    | .ok _ => throw (IO.userError s!"FAIL RcLowerTest: unsupported op '{name}' was accepted!")
    | .error e =>
      unless e.stage == .rt && e.code == "rc.lower" do
        throw (IO.userError s!"FAIL RcLowerTest: unexpected rejection for '{name}': {e.render}")
  total := total + 2
  IO.println "PASS RcLowerTest 6/7: fail-closed rejection of unsupported ops (ofList, toList) [2 assertions]"

  -- 7. 100% byte-identity control for array-free programs
  if progArrayFree.hasArrPrim then
    throw (IO.userError "FAIL RcLowerTest: progArrayFree unexpectedly flagged hasArrPrim")
  let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapFull progArrayFree
  let some cand0 := Cfg.Rc.generate progArrayFree bodies
    | throw (IO.userError "FAIL RcLowerTest: Cfg.Rc.generate failed on progArrayFree")
  let cand := Cfg.Rc.Raw.withLayout progArrayFree cand0
  let lowDirect ← IO.ofExcept <|
    Cfg.Rc.Public.lower { names := ["sum_pairs"] } progArrayFree bodies cand borrows uniqs
  let lowUnified ← IO.ofExcept <|
    Cfg.Rc.Public.lowerUnified { names := ["sum_pairs"] } progArrayFree bodies cand borrows uniqs
  unless lowDirect.runtime.program == lowUnified.runtime.program &&
      lowDirect.drop == lowUnified.drop do
    throw (IO.userError "FAIL RcLowerTest: array-free lowerUnified differs from Public.lower!")
  -- Also compare full compiled ELF64 object bytes!
  let cfgFree : Recheck.Config := { names := ["sum_pairs"] }
  let (certFree, artUnified) ← match Recheck.RcReplay.produceArrFir cfgFree progArrayFree with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL produceArrFir(arrayFree): {e.render}")
  let layoutFree : Cfg.Rc.Native.Layout :=
    ⟨cand.base.size, cand.base.ctors.filter (fun c => c.arity > 0)⟩
  let envFree := layoutFree.env cfgFree.env
  let xvDirect ← IO.ofExcept <| (Xv.Select.select lowDirect.runtime.program).mapError (fun e => (Recheck.Err.ofSelect e).render)
  let xlDirect ← IO.ofExcept <| Xv.Alloc.applyProgram xvDirect certFree.alloc
  let provenance := cfgFree.provenance.getD (.ixir1Policy default 3 1)
  let bcfgDirect : Backend.Config :=
    { lowDirect.runtime.config provenance with
      layouts := some certFree.frames
      order := some certFree.order
      reps := lowDirect.reps
      env := envFree }
  let (stackedDirect, progDirect, expDirect) ← IO.ofExcept <|
    (Backend.lay xlDirect bcfgDirect).mapError (fun e => (Recheck.Err.ofBackend e).render)
  let backDirect ← IO.ofExcept <|
    (Backend.finish xlDirect.main stackedDirect progDirect expDirect provenance).mapError (fun e => (Recheck.Err.ofBackend e).render)
  unless backDirect.object == artUnified.backend.object do
    throw (IO.userError "FAIL RcLowerTest: array-free ELF64 bytes differ!")
  -- Execute the array-free program natively too!
  let n7 ← compileAndRun logs "array_free" progArrayFree ["sum_pairs"] fun h => do
    let _ ← freshArena h
    for n in [0, 5, 20] do
      checkNatAgree h progArrayFree 0 [n] s!"sum_pairs({n})"
  total := total + n7 + 3
  IO.println s!"PASS RcLowerTest 7/7: array-free 100% byte-identity (Lir + ELF64) + native check [{n7 + 3} assertions]"

  IO.println s!"PASS RcLowerTest: {total} total end-to-end certified RC array assertions"
  return total

end IxCCTests.Array.RcLowerTest
