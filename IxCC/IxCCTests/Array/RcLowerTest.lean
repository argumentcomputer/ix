import IxCC.Recheck.Rc.Produce
import IxCC.Cfg.Rc.ArrayInline
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Fir.Semantics
import IxCC.Anf.Semantics
import IxCCTests.Exe.Session

/-! # End-to-End Certified RC Array Lowering Tests (Native x86-64 + `Anf`/`Fir` Agreement)

Compiles programs using ALL 12/12 `Src.ArrOp`s (`empty`, `replicate`, `size`, `get`,
`set`, `push`, `pop`, `append`, `extract`, `copySlice`, `ofList`, `toList`) through the complete
certified RC route (`Fir.lowerArr` → `Recheck.RcReplay.produceArrFir` →
`Own.Plain.Certificate.admit` → `Cfg.Rc.checkScopedProgram` → `Cfg.Rc.Public.lowerUnifiedAuto` →
`Xv.Select` → `Xv.Validate` → `Backend.lay` → `Backend.finish` → `Recheck.RcReplay.runArrFir`),
links each emitted ELF64 `.o` into a standalone seccomp-confined x86-64 executable via
`TestShell.writeExe`, executes natively on the host x86-64 CPU, and checks:
1. Core lifecycle (`empty`, `push`, `size`, `get`, `set`, `pop`, 2x class growth, empty `ctor0`);
2. Shared COW aliasing (`set`, `push`, `pop` on aliased arrays + double-consume `push a a`, `set a 0 a`);
3. Bulk operations (`replicate` including `replicate 0`, `append` including empty & self-append,
   `extract` including empty/clamped/inverted, `copySlice` unique/COW/self-aliasing);
4. Deep nested reclamation (`Array (Pair (Array Nat) (Array Nat))`) in a tight 16 KB arena +
   native `cx_drop` recycling check (zero bump growth on repeated allocation);
5. Negative controls: out-of-bounds `get`/`set` trap natively (status 4) matching `Fir.run = .trap`;
6. Complete `ofList` & `toList` (12/12 `Src.ArrOp`s!): empty/singleton/multi-element round-trips,
   shared/COW list inputs, `toList` after `push`/`set`/`pop`/`extract`, nested `List (Array Nat)`
   and `Array (List Nat)`, 16 KB arena reclamation + `cx_drop` zero bump growth, heap exhaustion
   OOM refusal (status 1), and invalid `ListLayout` fail-closed gate;
7. Byte-identity control: an array-free program produces the same ELF `.o` bytes under the
   unified replay as under a direct `Cfg.Rc.Public.lowerUnifiedAuto`;
8. Full `Lam → Anf → Fir.lowerArr → produceArrAnf → runArrFir → ELF64 → native x86-64` pipeline
   (verifying `Anf.run == Fir.run == native x86-64`, OOB trap agreement, `Fir.lower` `.arrays`
   preservation, and `ofList`/`toList` through `Anf → Fir.lowerArr → x86-64`). -/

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

/-- The array lowering's program before `ArrayInline.inlineProgram` (what
`Cfg.Rc.ArrayInline.lowerNative` inlines), with critical edges split: the baseline the inline
tests compare call counts and element specialisation against. -/
def preInline (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Cfg.Rc.Program) (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) :
    Except String Lir.Program := do
  let some main := P.base.exports.head? | throw "no exports"
  let l : Cfg.Rc.Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let arrL := Cfg.Rc.ArrayNative.verifiedArrLayout F
  let uniqSets :=
    Cfg.Rc.DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs)
  let pairs ← Cfg.Rc.ArrayNative.consumeAll P arrL uniqSets
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let funcs ← (Rt.LowerRaw.functions (Cfg.Rc.ArrayNative.rawTables l arrL consumed) consumed roots
    (List.range P.base.size)).mapError Rt.Error.render
  pure (Cfg.Rc.ArrayNative.rawProgram l funcs main).splitCriticalEdges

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

/-! ## Test 6: Boxed `ofList` & `toList` (12/12 `Src.ArrOp`s) -/

def kNil  : Key.CtorKey := .src 13
def kCons : Key.CtorKey := .src 14

def listCtors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kPair,  tag := 2, arity := 2 },
   { key := kNil,   tag := 0, arity := 0 },
   { key := kCons,  tag := 1, arity := 2 }]

def nilCtor : Fir.CtorInfo :=
  { key := kNil, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }

def consCtor : Fir.CtorInfo :=
  { key := kCons, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

def listKnown : Lam.Known :=
  { testKnown with listNil := some kNil, listCons := some kCons }

def mkListProg (funs : List Fir.Fun) (exports : List Nat) : Fir.Program :=
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports
    ctors := listCtors
    known := listKnown }

/-- Positional weighted checksum matching `checkList` and `checkArr`:
`10000 * xs.length + ∑ (i + 1) * xs[i]`. -/
def expectedChecksum (xs : List Nat) : Nat :=
  10000 * xs.length + (xs.zipIdx.foldl (fun acc (e, i) => acc + (i + 1) * e) 0)

def progListOps : Fir.Program :=
  -- fn 0: buildList(v0 = n) -> [1, 4, 7, ..., 3*(n-1)+1]
  let buildListBody : Fir.Code :=
    .bind 1 (.ctor nilCtor []) <|
    .jp 0 [2, 3] true
      ( .bind 4 (natOp .natBeq (v 2) (lit 0)) <|
        ifBool 4
          ( .ret (v 3) )
          ( .bind 5 (natOp .natSub (v 2) (lit 1)) <|
            .bind 6 (natOp .natMul (v 5) (lit 3)) <|
            .bind 7 (natOp .natAdd (v 6) (lit 1)) <|
            .bind 8 (.ctor consCtor [v 7, v 3]) <|
            .jmp 0 [v 5, v 8] ) )
      ( .jmp 0 [v 0, v 1] )
  -- fn 1: checkList(v0 = xs) -> 10000 * len + sum (i+1)*xs[i]
  let checkListBody : Fir.Code :=
    .jp 0 [1, 2, 3] true
      ( .case 1
          [ .mk kNil
              ( .bind 4 (natOp .natMul (v 2) (lit 10000)) <|
                .bind 5 (natOp .natAdd (v 4) (v 3)) <|
                .ret (v 5) ),
            .mk kCons
              ( .bind 6 (.proj 1 kCons 0) <|
                .bind 7 (.proj 1 kCons 1) <|
                .bind 8 (natOp .natAdd (v 2) (lit 1)) <|
                .bind 9 (natOp .natMul (v 8) (v 6)) <|
                .bind 10 (natOp .natAdd (v 3) (v 9)) <|
                .jmp 0 [v 7, v 8, v 10] ) ]
          none )
      ( .jmp 0 [v 0, lit 0, lit 0] )
  -- fn 2: checkArr(v0 = a) -> 10000 * size + sum (i+1)*a[i]
  let checkArrBody : Fir.Code :=
    .bind 1 (arr .size [v 0]) <|
    .jp 0 [2, 3] true
      ( .bind 4 (natOp .natBlt (v 2) (v 1)) <|
        ifBool 4
          ( .bind 5 (arr .get [v 0, v 2]) <|
            .bind 6 (natOp .natAdd (v 2) (lit 1)) <|
            .bind 7 (natOp .natMul (v 6) (v 5)) <|
            .bind 8 (natOp .natAdd (v 3) (v 7)) <|
            .jmp 0 [v 6, v 8] )
          ( .bind 9 (natOp .natMul (v 1) (lit 10000)) <|
            .bind 10 (natOp .natAdd (v 9) (v 3)) <|
            .ret (v 10) ) )
      ( .jmp 0 [lit 0, lit 0] )
  -- fn 3 (export 0): roundtrip(v0 = n): xs -> ofList -> toList -> ofList; checks all 3 checksums
  let roundtripBody : Fir.Code :=
    .bind 1 (.call 0 [v 0]) <|
    .bind 2 (arr .ofList [v 1]) <|
    .bind 3 (arr .toList [v 2]) <|
    .bind 4 (arr .ofList [v 3]) <|
    .bind 5 (.call 2 [v 2]) <|
    .bind 6 (.call 1 [v 3]) <|
    .bind 7 (.call 2 [v 4]) <|
    .bind 8 (natOp .natBeq (v 5) (v 6)) <|
    ifBool 8
      ( .bind 9 (natOp .natBeq (v 6) (v 7)) <|
        ifBool 9 (.ret (v 6)) (.ret (lit 999999999)) )
      ( .ret (lit 999999999) )
  -- fn 4 (export 1): cowList(v0 = x): shared list input kept live across ofList + COW set/push/pop + toList
  let cowListBody : Fir.Code :=
    .bind 1 (.ctor nilCtor []) <|
    .bind 2 (natOp .natAdd (v 0) (lit 30)) <|
    .bind 3 (.ctor consCtor [v 2, v 1]) <|
    .bind 4 (natOp .natAdd (v 0) (lit 20)) <|
    .bind 5 (.ctor consCtor [v 4, v 3]) <|
    .bind 6 (natOp .natAdd (v 0) (lit 10)) <|
    .bind 7 (.ctor consCtor [v 6, v 5]) <|
    .bind 8 (.ctor consCtor [v 0, v 7]) <|
    .bind 9 (arr .ofList [v 8]) <|
    .bind 10 (arr .set [v 9, lit 1, lit 999]) <|
    .bind 11 (arr .push [v 9, lit 555]) <|
    .bind 12 (arr .pop [v 9]) <|
    .bind 13 (arr .toList [v 10]) <|
    .bind 14 (.call 1 [v 8]) <|
    .bind 15 (.call 2 [v 10]) <|
    .bind 16 (.call 1 [v 13]) <|
    .bind 17 (.call 2 [v 11]) <|
    .bind 18 (.call 2 [v 12]) <|
    .bind 19 (natOp .natBeq (v 15) (v 16)) <|
    ifBool 19
      ( .bind 20 (natOp .natAdd (v 14) (v 15)) <|
        .bind 21 (natOp .natAdd (v 20) (v 17)) <|
        .bind 22 (natOp .natAdd (v 21) (v 18)) <|
        .ret (v 22) )
      ( .ret (lit 999999999) )
  -- fn 5 (export 2): toListAfterOps(v0 = x): toList on empty + after push/set/pop/extract
  let toListAfterOpsBody : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .toList [v 1]) <|
    .bind 3 (.call 1 [v 2]) <|
    .bind 4 (arr .empty [lit 0]) <|
    .bind 5 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 6 (arr .push [v 4, v 5]) <|
    .bind 7 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 8 (arr .push [v 6, v 7]) <|
    .bind 9 (natOp .natAdd (v 0) (lit 3)) <|
    .bind 10 (arr .push [v 8, v 9]) <|
    .bind 11 (natOp .natAdd (v 0) (lit 4)) <|
    .bind 12 (arr .push [v 10, v 11]) <|
    .bind 13 (natOp .natAdd (v 0) (lit 5)) <|
    .bind 14 (arr .push [v 12, v 13]) <|
    .bind 15 (arr .set [v 14, lit 2, lit 88]) <|
    .bind 16 (arr .pop [v 15]) <|
    .bind 17 (arr .extract [v 16, lit 1, lit 4]) <|
    .bind 18 (arr .toList [v 17]) <|
    .bind 19 (.call 1 [v 18]) <|
    .bind 20 (natOp .natAdd (v 3) (v 19)) <|
    .ret (v 20)
  -- fn 6 (export 3): nestedListArr(v0 = x): List (Array Nat) <-> Array (Array Nat) & Array (List Nat) -> List (List Nat)
  let nestedListArrBody : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 3 (arr .push [v 1, v 2]) <|
    .bind 4 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 5 (arr .push [v 3, v 4]) <|
    .bind 6 (arr .empty [lit 0]) <|
    .bind 7 (natOp .natAdd (v 0) (lit 3)) <|
    .bind 8 (arr .push [v 6, v 7]) <|
    .bind 9 (natOp .natAdd (v 0) (lit 4)) <|
    .bind 10 (arr .push [v 8, v 9]) <|
    .bind 11 (natOp .natAdd (v 0) (lit 5)) <|
    .bind 12 (arr .push [v 10, v 11]) <|
    .bind 13 (.ctor nilCtor []) <|
    .bind 14 (.ctor consCtor [v 12, v 13]) <|
    .bind 15 (.ctor consCtor [v 5, v 14]) <|
    .bind 16 (arr .ofList [v 15]) <|
    .bind 17 (arr .toList [v 16]) <|
    .bind 18 (arr .get [v 16, lit 0]) <|
    .bind 19 (arr .get [v 18, lit 1]) <|
    .bind 20 (arr .get [v 16, lit 1]) <|
    .bind 21 (arr .get [v 20, lit 2]) <|
    .case 17
      [ .mk kNil (.ret (lit 999999999)),
        .mk kCons
          ( .bind 22 (.proj 17 kCons 0) <|
            .bind 23 (.proj 17 kCons 1) <|
            .bind 24 (.call 2 [v 22]) <|
            .case 23
              [ .mk kNil (.ret (lit 999999999)),
                .mk kCons
                  ( .bind 25 (.proj 23 kCons 0) <|
                    .bind 26 (.call 2 [v 25]) <|
                    .bind 27 (.ctor nilCtor []) <|
                    .bind 28 (natOp .natAdd (v 0) (lit 20)) <|
                    .bind 29 (.ctor consCtor [v 28, v 27]) <|
                    .bind 30 (natOp .natAdd (v 0) (lit 10)) <|
                    .bind 31 (.ctor consCtor [v 30, v 29]) <|
                    .bind 32 (.ctor nilCtor []) <|
                    .bind 33 (natOp .natAdd (v 0) (lit 40)) <|
                    .bind 34 (.ctor consCtor [v 33, v 32]) <|
                    .bind 35 (natOp .natAdd (v 0) (lit 30)) <|
                    .bind 36 (.ctor consCtor [v 35, v 34]) <|
                    .bind 37 (arr .empty [lit 0]) <|
                    .bind 38 (arr .push [v 37, v 31]) <|
                    .bind 39 (arr .push [v 38, v 36]) <|
                    .bind 40 (arr .toList [v 39]) <|
                    .case 40
                      [ .mk kNil (.ret (lit 999999999)),
                        .mk kCons
                          ( .bind 41 (.proj 40 kCons 0) <|
                            .bind 42 (.proj 40 kCons 1) <|
                            .bind 43 (.call 1 [v 41]) <|
                            .case 42
                              [ .mk kNil (.ret (lit 999999999)),
                                .mk kCons
                                  ( .bind 44 (.proj 42 kCons 0) <|
                                    .bind 45 (.call 1 [v 44]) <|
                                    .bind 46 (natOp .natAdd (v 19) (v 21)) <|
                                    .bind 47 (natOp .natAdd (v 46) (v 24)) <|
                                    .bind 48 (natOp .natAdd (v 47) (v 26)) <|
                                    .bind 49 (natOp .natAdd (v 48) (v 43)) <|
                                    .bind 50 (natOp .natAdd (v 49) (v 45)) <|
                                    .ret (v 50) ) ]
                              none ) ]
                      none ) ]
              none ) ]
      none
  -- fn 7 (export 4): listReclaimLoop(v0 = iters): stress loop in tight 16KB arena
  let listReclaimLoopBody : Fir.Code :=
    .jp 0 [1, 2] true
      ( .bind 3 (natOp .natBlt (v 1) (v 0)) <|
        ifBool 3
          ( .bind 4 (.call 0 [lit 8]) <|
            .bind 5 (arr .ofList [v 4]) <|
            .bind 6 (arr .push [v 5, lit 99]) <|
            .bind 7 (arr .toList [v 6]) <|
            .bind 8 (.call 1 [v 7]) <|
            .bind 9 (natOp .natAdd (v 2) (v 8)) <|
            .bind 10 (natOp .natAdd (v 1) (lit 1)) <|
            .jmp 0 [v 10, v 9] )
          ( .ret (v 2) ) )
      ( .jmp 0 [lit 0, lit 0] )
  -- fn 8 (export 5): makeNestedListArr(v0 = base): returns fresh List (Array Nat) for cx_drop recycling
  let makeNestedListArrBody : Fir.Code :=
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .bind 3 (natOp .natAdd (v 0) (lit 1)) <|
    .bind 4 (arr .push [v 2, v 3]) <|
    .bind 5 (arr .empty [lit 0]) <|
    .bind 6 (natOp .natAdd (v 0) (lit 2)) <|
    .bind 7 (arr .push [v 5, v 6]) <|
    .bind 8 (natOp .natAdd (v 0) (lit 3)) <|
    .bind 9 (arr .push [v 7, v 8]) <|
    .bind 10 (.ctor nilCtor []) <|
    .bind 11 (.ctor consCtor [v 9, v 10]) <|
    .bind 12 (.ctor consCtor [v 4, v 11]) <|
    .bind 13 (arr .ofList [v 12]) <|
    .bind 14 (arr .toList [v 13]) <|
    .ret (v 14)
  mkListProg
    [ mkFun 0 [0] buildListBody,
      mkFun 1 [0] checkListBody,
      mkFun 2 [0] checkArrBody,
      mkFun 3 [0] roundtripBody,
      mkFun 4 [0] cowListBody,
      mkFun 5 [0] toListAfterOpsBody,
      mkFun 6 [0] nestedListArrBody,
      mkFun 7 [0] listReclaimLoopBody,
      mkFun 8 [0] makeNestedListArrBody ]
    [3, 4, 5, 6, 7, 8]

/-! ## Test 8: Full `Lam → Anf → Fir.lowerArr → produceArrAnf → ELF64 → Native x86-64` -/

def lamArrProg : Lam.Program :=
  let lArr (op : Src.ArrOp) (as : List Lam.Term) : Lam.Term := .prim (.arr op) as
  let lLit (n : Nat) : Lam.Term := .lit (.nat n)
  let lFn (b : Lam.Term) : Lam.Term := .lam .strict .many b
  let x0 : Lam.Term := .var 0
  let bodies : List Lam.Term :=
    [ -- r0(n): size (replicate n 3 ++ #[n])
      lFn (lArr .size [lArr .append [lArr .replicate [x0, lLit 3], lArr .push [lArr .empty [lLit 0], x0]]]),
      -- r1(n): get (set (extract #[n, n+10, n+20] 0 3) 1 77) 1 + get (pop #[n, 99]) 0
      lFn (.prim .natAdd
        [ lArr .get [lArr .set [lArr .extract
            [lArr .push [lArr .push [lArr .push [lArr .empty [lLit 0], x0],
              .prim .natAdd [x0, lLit 10]], .prim .natAdd [x0, lLit 20]], lLit 0, lLit 3],
            lLit 1, lLit 77], lLit 1],
          lArr .get [lArr .pop [lArr .push [lArr .push [lArr .empty [lLit 0], x0], lLit 99]], lLit 0] ]),
      -- r2(n): size (copySlice (replicate 4 n) 1 (replicate 2 0) 1 3) * 100 + get ... 2
      lFn (.letE Anf.freshLet
        (lArr .copySlice [lArr .replicate [lLit 4, x0], lLit 1, lArr .replicate [lLit 2, lLit 0], lLit 1, lLit 3])
        (.prim .natAdd [.prim .natMul [lArr .size [.var 0], lLit 100], lArr .get [.var 0, lLit 2]])),
      -- r3(n): OOB get (replicate n 7) n -> trap
      lFn (lArr .get [lArr .replicate [x0, lLit 7], x0]) ]
  let gs : List Lam.Global := bodies.zipIdx.map fun (b, i) => { key := .const i [], body := b }
  { globals := Src.NatMap.ofList (gs.zipIdx.map fun (g, i) => (i, g))
    size := gs.length
    roots := List.range gs.length
    ctors := testCtors
    known := testKnown }

/-- Direct `Anf.Program` exercising `ofList` + `toList` + `push` through
`Fir.lowerArr → produceArrAnf → ELF64 → native x86-64`.
For parameter `x` (de Bruijn var 0): builds `[x, x+10]`, converts via `ofList`, pushes `x+20`,
converts back via `toList`, pattern-matches the 3 elements and returns `a + 10*b + 100*c`. -/
def anfListArrProg : Anf.Program :=
  let b (r : Anf.Bind) (k : Anf.Exp) : Anf.Exp := .bind Anf.freshLet r k
  let av (i : Nat) : Anf.Atom := .var i
  let al (n : Nat) : Anf.Atom := .lit (.nat n)
  let body : Anf.Exp :=
    b (.con kNil []) <|                                  -- v0 = nil, x = v1
    b (.prim .natAdd [av 1, al 10]) <|                   -- v0 = x+10, nil = v1, x = v2
    b (.con kCons [av 0, av 1]) <|                       -- v0 = [x+10], x+10 = v1, nil = v2, x = v3
    b (.con kCons [av 3, av 0]) <|                       -- v0 = [x, x+10], ..., x = v4
    b (.prim (.arr .ofList) [av 0]) <|                   -- v0 = #[x, x+10], ..., x = v5
    b (.prim .natAdd [av 5, al 20]) <|                   -- v0 = x+20, arr = v1
    b (.prim (.arr .push) [av 1, av 0]) <|               -- v0 = #[x, x+10, x+20]
    b (.prim (.arr .toList) [av 0]) <|                   -- v0 = [x, x+10, x+20]
    .case (av 0)
      [ .mk kNil 0 (.ret (al 999999999)),
        .mk kCons 2 (                                    -- v1 = a, v0 = tl1
          .case (av 0)
            [ .mk kNil 0 (.ret (al 999999999)),
              .mk kCons 2 (                              -- v1 = b, v0 = tl2, v3 = a
                .case (av 0)
                  [ .mk kNil 0 (.ret (al 999999999)),
                    .mk kCons 2 (                        -- v1 = c, v0 = tl3, v3 = b, v5 = a
                      b (.prim .natMul [av 3, al 10]) <| -- v0 = 10*b, v2 = c, v6 = a
                      b (.prim .natAdd [av 6, av 0]) <|  -- v0 = a + 10*b, v3 = c
                      b (.prim .natMul [av 3, al 100]) <| -- v0 = 100*c, v1 = a+10*b
                      b (.prim .natAdd [av 1, av 0]) <|
                      .ret (av 0) ) ]
                  none ) ]
            none ) ]
      none
  let g0 : Anf.GDef := { key := .const 0 [], ps := [.many], body }
  { globals := Src.NatMap.ofList [(0, g0)]
    size := 1
    roots := [0]
    ctors := listCtors
    known := listKnown }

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
  IO.println s!"PASS RcLowerTest 1/8: core lifecycle (empty/push/size/get/set/pop + growth) [{n1} assertions]"

  -- 2. Shared COW aliasing & self-consuming ops
  let n2 ← compileAndRun logs "cow" progCowAliasing ["cow_ops", "self_nest"] fun h => do
    let _ ← freshArena h
    for x in [0, 7, 42] do
      checkNatAgree h progCowAliasing 0 [x] s!"cow_ops({x})"
      checkNatAgree h progCowAliasing 1 [x] s!"self_nest({x})"
  total := total + n2
  IO.println s!"PASS RcLowerTest 2/8: shared COW aliasing & self-nesting (push a a, set b 0 b) [{n2} assertions]"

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
  IO.println s!"PASS RcLowerTest 3/8: bulk ops (replicate/append/extract/copySlice) [{n3} assertions]"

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
  IO.println s!"PASS RcLowerTest 4/8: deep nested reclamation in 16KB arena + cx_drop recycling [{n4} assertions]"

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
  IO.println s!"PASS RcLowerTest 5/8: negative controls OOB get/set traps (status 4 == Fir.run .trap) [{n5 + 3} assertions]"

  -- 6. Complete ofList & toList native x86-64 tests (12/12 Src.ArrOp coverage!)
  let n6 ← compileAndRun logs "list_ops" progListOps
      ["roundtrip", "cow_list", "to_list_ops", "nested_list_arr", "list_reclaim", "make_list_arr"] fun h => do
    let _ ← freshArena h
    -- 6a. ofList / toList round-trips (empty, singleton, multi-element, growth)
    for n in [0, 1, 2, 5, 16, 40] do
      let xs := (List.range n).map (fun i => 3 * i + 1)
      let expected := expectedChecksum xs
      let (rax, rdx) ← invoke h 2 [n]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == expected)
        s!"roundtrip({n}): got status={rax}, val={rdx / 2}, expected={expected}"
    -- 6b. Shared/COW list inputs
    for x in [0, 7, 42] do
      let expected :=
        expectedChecksum [x, x + 10, x + 20, x + 30] +
        expectedChecksum [x, 999, x + 20, x + 30] +
        expectedChecksum [x, x + 10, x + 20, x + 30, 555] +
        expectedChecksum [x, x + 10, x + 20]
      let (rax, rdx) ← invoke h 3 [x]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == expected)
        s!"cow_list({x}): got status={rax}, val={rdx / 2}, expected={expected}"
    -- 6c. toList on empty + after push/set/pop/extract
    for x in [0, 15, 100] do
      let expected := expectedChecksum [x + 2, 88, x + 4]
      let (rax, rdx) ← invoke h 4 [x]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == expected)
        s!"to_list_ops({x}): got status={rax}, val={rdx / 2}, expected={expected}"
    -- 6d. Nested List (Array Nat) & Array (List Nat)
    for x in [0, 11, 50] do
      let expected := 90198 + 17 * x
      let (rax, rdx) ← invoke h 5 [x]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == expected)
        s!"nested_list_arr({x}): got status={rax}, val={rdx / 2}, expected={expected}"
    -- 6e. Tight 16 KB arena stress loop (80 iters > 40 KB cumulative) + cx_drop zero bump growth
    let _ ← freshArena h 16384
    let iterExpected := 80 * expectedChecksum ((List.range 8).map (fun i => 3 * i + 1) ++ [99])
    let (raxL, rdxL) ← invoke h 6 [80]
    require h (raxL == 0 && rdxL % 2 == 1 && rdxL / 2 == iterExpected)
      s!"list_reclaim(80) in 16KB arena: got status={raxL}, val={rdxL / 2}, expected={iterExpected}"
    let _ ← freshArena h 16384
    let (raxM1, ptrM1) ← invoke h 7 [19]
    require h (raxM1 == 0 && ptrM1 % 2 == 0) "make_list_arr(19) returns live heap list pointer"
    let bump1 ← ctxField h (-40)
    let (raxD1, _) ← invoke h 1 [ptrM1]
    require h (raxD1 == 0) "cx_drop(ptrM1) succeeds"
    let (raxM2, ptrM2) ← invoke h 7 [73]
    require h (raxM2 == 0 && ptrM2 % 2 == 0) "make_list_arr(73) succeeds after cx_drop"
    let bump2 ← ctxField h (-40)
    require h (bump2 == bump1)
      s!"list/array nested reclamation reused all cells with ZERO bump growth ({bump1} == {bump2})"
    let (raxD2, _) ← invoke h 1 [ptrM2]
    require h (raxD2 == 0) "cx_drop(ptrM2) succeeds"
    -- 6f. Heap exhaustion refusal (OOM status 1 in tiny 128-byte arena)
    let _ ← freshArena h 128
    let (raxOom, _) ← invoke h 2 [20]
    require h (raxOom == 1) s!"roundtrip(20) in 128B arena refuses with heap OOM (expected status 1, got {raxOom})"
  -- 6g. Fail-closed invalid ListLayout gate
  let badLayout : Rt.Rc.Array.ListLayout := { nilTag := 1000000 }
  match Recheck.RcReplay.produceArrFir { names := ["r", "c", "t", "n", "l", "m"] } progListOps badLayout with
  | .ok _ => throw (IO.userError "FAIL RcLowerTest: invalid ListLayout was accepted!")
  | .error e =>
    unless e.stage == .rt && e.code == "rc.lower" do
      throw (IO.userError s!"FAIL RcLowerTest: unexpected rejection for invalid ListLayout: {e.render}")
  total := total + n6 + 1
  IO.println s!"PASS RcLowerTest 6/8: 12/12 ofList/toList (roundtrip, COW, nested, 16KB reclaim, OOM, bad layout) [{n6 + 1} assertions]"

  -- 6h. Stub pass (`Cfg.Rc.Public.Lowered.stub`): `progLifecycle` never calls `Array.ofList`, yet
  -- its boxed `ofList` wrapper keeps its body, because the `--stdin` entry appended after lowering
  -- (`RcReplay.bytesArrEntry`) calls it; procedures nothing reaches become one-block `trap` stubs.
  let (_, _, _, lcP) := Recheck.RcReplay.ArrLive.proposeArrOwn progLifecycle
  let lcOwn ← IO.ofExcept <| Own.Plain.Certificate.admit progLifecycle lcP
  let some lcCand := Cfg.Rc.generate progLifecycle lcOwn.bodies
    | throw (IO.userError "FAIL RcLowerTest: Cfg.Rc.generate failed on progLifecycle")
  let lcLow ← IO.ofExcept <| Cfg.Rc.Public.lowerUnifiedAuto { names := ["lifecycle", "pop_edge"] }
    progLifecycle lcOwn.bodies lcCand lcOwn.borrows lcOwn.uniqs
  let lcLayout : Cfg.Rc.Native.Layout :=
    ⟨lcCand.base.size, lcCand.base.ctors.filter (fun c => c.arity > 0)⟩
  let isStub (fn : Lir.FunId) : Bool :=
    match lcLow.runtime.program.funcs[fn]? with
    | some F => F.blocks.size == 1 && F.blocks[0]!.body.isEmpty && F.blocks[0]!.term == .trap
    | none => false
  let ofListWrapper := Cfg.Rc.ArrayNative.arrOpWrapperId lcLayout 10
  unless progLifecycle.hasArrPrim && ofListWrapper < lcLow.runtime.program.funcs.size &&
      !isStub ofListWrapper do
    throw (IO.userError "FAIL RcLowerTest: the stdin entry's ofList wrapper was stubbed")
  unless (List.range lcLow.runtime.program.funcs.size).any isStub do
    throw (IO.userError "FAIL RcLowerTest: the stub pass stubbed no unreached procedure")
  IO.println "PASS RcLowerTest 6h: stub pass keeps the stdin ofList wrapper, stubs unreached procedures"

  -- 7. 100% byte-identity control for array-free programs
  if progArrayFree.hasArrPrim then
    throw (IO.userError "FAIL RcLowerTest: progArrayFree unexpectedly flagged hasArrPrim")
  let (bodies, borrows, uniqs) := Own.Plain.Live.liveMapFull progArrayFree
  let some cand := Cfg.Rc.generate progArrayFree bodies
    | throw (IO.userError "FAIL RcLowerTest: Cfg.Rc.generate failed on progArrayFree")
  let lowDirect ← IO.ofExcept <|
    Cfg.Rc.Public.lowerUnifiedAuto { names := ["sum_pairs"] } progArrayFree bodies cand borrows uniqs
  -- Also compare full compiled ELF64 object bytes!
  let cfgFree : Recheck.Config := { names := ["sum_pairs"] }
  let (certFree, artUnified) ← match Recheck.RcReplay.produceArrFir cfgFree progArrayFree with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL produceArrFir(arrayFree): {e.render}")
  let layoutFree : Cfg.Rc.Native.Layout :=
    ⟨cand.base.size, cand.base.ctors.filter (fun c => c.arity > 0)⟩
  let envFree := layoutFree.arrEnv cfgFree.env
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
  IO.println s!"PASS RcLowerTest 7/8: array-free 100% byte-identity (Lir + ELF64) + native check [{n7 + 3} assertions]"

  -- 8. Full Anf -> Fir.lowerArr -> produceArrAnf -> runArrFir -> ELF64 -> native x86-64
  let anfTrace ← IO.ofExcept ((Anf.Pipeline.produce {} lamArrProg).mapError ("anf.produce: " ++ ·))
  let anfBase ← IO.ofExcept ((Anf.convert lamArrProg).mapError ("anf.convert: " ++ ·))
  let anfFinal := (anfTrace.stages.getLast?.map (·.2)).getD anfBase
  let anfClosed ← IO.ofExcept (Anf.Pipeline.closures (lamArrProg.roots.map fun _ => 1) anfFinal)
  -- Confirm Fir.lower (immortal route) STILL refuses array ANF programs
  match Fir.lower anfClosed with
  | .error (.arrays _) => pure ()
  | .error e => throw (IO.userError s!"FAIL RcLowerTest 8: expected Fir.lower .arrays, got {e.render}")
  | .ok _ => throw (IO.userError "FAIL RcLowerTest 8: expected Fir.lower to refuse array ANF, got .ok")
  -- Lower & compile through Fir.lowerArr -> produceArrAnf -> ELF64
  let anfNames := ["anf_rep_app", "anf_ext_set_pop", "anf_copy_slice", "anf_oob_trap"]
  let (anfFir, _, anfArt) ← match Recheck.RcReplay.produceArrAnf { names := anfNames } anfClosed with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL produceArrAnf(lamArrProg): {e.render}")
  let anfExe := logs / "rc-arr-anf-pipeline"
  let anfSyms := "cx_init" :: "cx_drop" :: anfNames.map (fun n => s!"cx_{n}")
  match TestShell.writeExe mem anfSyms anfArt.backend.object with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe(anf-pipeline): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile anfExe exeBytes
    IO.setAccessRights anfExe { user := { read := true, write := true, execution := true } }
  let n8a ← Session.withSession anfExe (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok "anf-pipeline: guarded native stack & region"
    let _ ← freshArena h
    for n in [0, 1, 5, 12] do
      for (r, name) in [(0, "anf_rep_app"), (1, "anf_ext_set_pop"), (2, "anf_copy_slice")] do
        let anfRes := Anf.run anfClosed 100000 r [.lit (.nat n)]
        let anfNat ← match anfRes with
          | .ok (.lit (.nat v)) => pure v
          | _ => throw (IO.userError s!"FAIL Anf.run({name},{n}): unexpected non-nat result")
        let firNat ← evalFirNat anfFir r [n]
        require h (anfNat == firNat) s!"{name}({n}): Anf.run={anfNat} == Fir.run={firNat}"
        let (rax, rdx) ← invoke h (2 + r) [n]
        require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == anfNat)
          s!"{name}({n}): native={rdx / 2} == Anf.run={anfNat} == Fir.run={firNat}"
    -- OOB trap agrees across Anf.run, Fir.run, and native x86-64 (status 4)
    let anfTrap := Anf.run anfClosed 100000 3 [.lit (.nat 3)]
    require h (anfTrap matches .trap) "anf_oob_trap(3): Anf.run == .trap"
    expectFirTrap anfFir 3 [3]
    let (raxT, _) ← invoke h 5 [3]
    require h (raxT == 4) s!"anf_oob_trap(3): native trap status 4 (got {raxT})"
    h.assertions.get
  -- Also run direct Anf.Program with ofList + toList through Fir.lowerArr -> produceArrAnf -> native x86-64!
  let (_, _, listAnfArt) ← match Recheck.RcReplay.produceArrAnf { names := ["anf_list_rt"] } anfListArrProg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL produceArrAnf(anfListArrProg): {e.render}")
  let listAnfExe := logs / "rc-arr-anf-list"
  match TestShell.writeExe mem ["cx_init", "cx_drop", "cx_anf_list_rt"] listAnfArt.backend.object with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe(anf-list): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile listAnfExe exeBytes
    IO.setAccessRights listAnfExe { user := { read := true, write := true, execution := true } }
  let n8b ← Session.withSession listAnfExe (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok "anf-list: guarded native stack & region"
    let _ ← freshArena h
    for x in [0, 3, 25] do
      let expected := x + 10 * (x + 10) + 100 * (x + 20)
      let (rax, rdx) ← invoke h 2 [x]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == expected)
        s!"anf_list_rt({x}): native={rdx / 2} == expected={expected}"
    h.assertions.get
  total := total + n8a + n8b + 1
  IO.println s!"PASS RcLowerTest 8/8: Anf -> Fir.lowerArr -> produceArrAnf -> ELF64 -> native x86-64 [{n8a + n8b + 1} assertions]"

  -- Test 9: Certified inline array fast paths (`Cfg.Rc.ArrayInline.lowerPublic` + `Layout.arrEnv`)
  -- and packed `ElemKind` RC wrappers (`Rt.Rc.Array.arrBaseProcsK` / `arrWrapperFuncsK`)!
  let compileInlined (prog : Fir.Program) (names : List String) :
      IO (Lir.Program × Lir.Program × Backend.Artifact) := do
    let (cert, _) ← match Recheck.RcReplay.produceArrFir { names } prog with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 produceArrFir: {e.render}")
    let own ← match Own.Plain.Certificate.admit prog cert.own with
      | .ok a => pure a
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 admit: {e}")
    let some cand := Cfg.Rc.generate prog own.bodies
      | throw (IO.userError "FAIL RcLowerTest 9: Cfg.Rc.generate returned none")
    let cfg9 : Rt.Config := { names }
    let rawP ← match preInline cfg9 prog own.bodies cand own.borrows own.uniqs with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 preInline: {e}")
    let inlL ← match Cfg.Rc.ArrayPublic.lower cfg9 prog own.bodies cand own.borrows own.uniqs with
      | .ok l => pure l
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 ArrayPublic.lower: {e}")
    let l9 : Cfg.Rc.Native.Layout := ⟨cand.base.size, cand.base.ctors.filter (fun c => c.arity > 0)⟩
    let rcEnv := l9.arrEnv {}
    let xv ← match Xv.Select.select inlL.runtime.program with
      | .ok vp => pure vp
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 Xv.Select.select: {reprStr e}")
    let allocated ← match Xv.Alloc.runProducer rcEnv xv with
      | .ok xp => pure xp
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 Xv.Alloc: {e}")
    match Xv.Validate.program rcEnv xv allocated.outs with
    | .ok () => pure ()
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 Xv.Validate (Layout.arrEnv): {reprStr e}")
    let provenance : X86.ELF.Provenance := .ixir1Policy default 3 1
    let backendCfg : Backend.Config :=
      { inlL.runtime.config provenance with reps := inlL.reps, env := rcEnv }
    let (stacked, program, exports) ← match Backend.lay allocated.program backendCfg with
      | .ok la => pure la
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 Backend.lay: {reprStr e}")
    let art ← match Backend.finish allocated.program.main stacked program exports provenance with
      | .ok a => pure a
      | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 Backend.finish: {reprStr e}")
    pure (rawP, inlL.runtime.program, art)
  let countHotCalls (F : Lir.Func) (target : Lir.FunId) : Nat :=
    F.blocks.foldl (init := 0) fun acc b =>
      if b.cold then acc else
      acc + b.body.foldl (init := 0) fun a s =>
        match s with
        | .call _ g _ => if g == target then a + 1 else a
        | _ => a
  -- 9a: `progLifecycle` via `ArrayInline.lowerPublic` + `Layout.arrEnv`
  let (inlRaw, inlOpt, inlArt) ← compileInlined progLifecycle ["inl_lifecycle", "inl_pop_edge"]
  let lCore : Cfg.Rc.Native.Layout := ⟨progLifecycle.size, progLifecycle.ctors.filter (fun c => c.arity > 0)⟩
  let emptyId := Cfg.Rc.ArrayNative.arrOpWrapperId lCore 0
  let sizeId  := Cfg.Rc.ArrayNative.arrOpWrapperId lCore 2
  let getId   := Cfg.Rc.ArrayNative.arrOpWrapperId lCore 3
  let rawFastCalls := countHotCalls inlRaw.funcs[0]! emptyId + countHotCalls inlRaw.funcs[0]! sizeId + countHotCalls inlRaw.funcs[0]! getId
  let inlFastCalls := countHotCalls inlOpt.funcs[0]! emptyId + countHotCalls inlOpt.funcs[0]! sizeId + countHotCalls inlOpt.funcs[0]! getId
  unless rawFastCalls > 0 && inlFastCalls == 0 do
    throw (IO.userError s!"FAIL RcLowerTest 9: expected ArrayInline to eliminate hot-path empty/size/get wrapper calls (raw={rawFastCalls}, inl={inlFastCalls})")
  let inlExe := logs / "rc-arr-inline-core"
  match TestShell.writeExe mem ["cx_init", "cx_drop", "cx_inl_lifecycle", "cx_inl_pop_edge"] inlArt.object with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe(rc-arr-inline-core): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile inlExe exeBytes
    IO.setAccessRights inlExe { user := { read := true, write := true, execution := true } }
  let n9a ← Session.withSession inlExe (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok "arr-inline-core: guarded native stack & region"
    let _ ← freshArena h
    for n in [0, 1, 5, 17, 40] do
      let exp ← evalFirNat progLifecycle 0 [n]
      let (rax, rdx) ← invoke h 2 [n]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == exp)
        s!"inl_lifecycle({n}): native={rdx / 2} == Fir.run={exp}"
    let expPop ← evalFirNat progLifecycle 1 []
    let (raxP, rdxP) ← invoke h 3 []
    require h (raxP == 0 && rdxP % 2 == 1 && rdxP / 2 == expPop)
      s!"inl_pop_edge(): native={rdxP / 2} == Fir.run={expPop}"
    h.assertions.get
  -- 9b: `progOobTraps` via `ArrayInline.lowerPublic` verifying native OOB trap status 4
  let (_, _, oobInlArt) ← compileInlined progOobTraps ["inl_oob_get", "inl_oob_set"]
  let oobInlExe := logs / "rc-arr-inline-oob"
  match TestShell.writeExe mem ["cx_init", "cx_drop", "cx_inl_oob_get", "cx_inl_oob_set"] oobInlArt.object with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe(rc-arr-inline-oob): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile oobInlExe exeBytes
    IO.setAccessRights oobInlExe { user := { read := true, write := true, execution := true } }
  let n9o ← Session.withSession oobInlExe (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok "arr-inline-oob: guarded native stack & region"
    let _ ← freshArena h
    let (raxG, _) ← invoke h 2 [3]
    require h (raxG == 4) s!"inl_oob_get(3): native trap status 4 (got {raxG})"
    let (raxS, _) ← invoke h 3 [3]
    require h (raxS == 4) s!"inl_oob_set(3): native trap status 4 (got {raxS})"
    h.assertions.get
  -- 9c: Static packed `ElemKind` RC wrappers (`ArrayNative.rawProgram` includes `arrPackedProcs`) well-formedness check
  let mut n9b : Nat := 0
  let lPack : Cfg.Rc.Native.Layout := ⟨0, [{ key := kPair, tag := 2, arity := 2 }]⟩
  let pPack : Lir.Program := (Cfg.Rc.ArrayNative.rawProgram lPack [] 0).splitCriticalEdges
  match pPack.check with
  | .ok () => n9b := n9b + 5
  | .error e => throw (IO.userError s!"FAIL RcLowerTest 9 packed rawProgram Lir.Program.check: {e}")
  -- 9d: `Own.Plain.Live.liveMapArr` infers interprocedural `@borrowed` on read-only array helper
  -- and `@unique` on mutating array helper, passes `Certificate.admit`, and runs natively via `ArrayInline`!
  -- f1(arr, idx): read-only helper returning arr.size + arr[idx] (infers @borrowed + epoch-borrowed arrGet!)
  let f1ReadBody : Fir.Code :=
    .bind 2 (.prim (.arr .size) [.var 0]) <|
    .bind 3 (.prim (.arr .get) [.var 0, .var 1]) <|
    .bind 4 (.prim .natAdd [.var 2, .var 3]) <|
    .ret (.var 4)
  -- f2(arr, idx, val): mutating helper returning arr.set idx val (should infer @unique on arr + ret!)
  let f2MutBody : Fir.Code :=
    .bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 2]) <|
    .ret (.var 3)
  -- f0(n): exported driver: builds arr of size n+1 via replicate, mutates via f2, reads via f1
  let f0DriverBody : Fir.Code :=
    .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
    .bind 2 (.prim (.arr .replicate) [.var 1, .lit (.nat 7)]) <|
    .bind 3 (.call 2 [.var 2, .lit (.nat 0), .var 0]) <|
    .bind 4 (.call 1 [.var 3, .lit (.nat 0)]) <|
    .ret (.var 4)
  let progArrBorrowUniq : Fir.Program :=
    { funs := Src.NatMap.ofList
        [(0, mkFun 0 [0] f0DriverBody),
         (1, mkFun 1 [0, 1] f1ReadBody),
         (2, mkFun 2 [0, 1, 2] f2MutBody)]
      size := 3, exports := [0], ctors := testCtors, known := testKnown }
  let (arrB, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArr progArrBorrowUniq
  unless arrBorrows.getD 1 [] == [true, true] do
    throw (IO.userError s!"FAIL RcLowerTest 9d: expected f1 read-only array helper to infer @borrowed [true, true], got {reprStr (arrBorrows.getD 1 [])}")
  unless (arrUniqs.getD 2 ([], false)) == ([true, false, false], true) ||
      ((arrUniqs.getD 2 ([], false)).1.getD 0 false && (arrUniqs.getD 2 ([], false)).2) do
    throw (IO.userError s!"FAIL RcLowerTest 9d: expected f2 mutating array helper to infer @unique on arr param + return, got {reprStr (arrUniqs.getD 2 ([], false))}")
  let ownP9d := Own.Plain.Certificate.proposalFull progArrBorrowUniq arrB arrBorrows arrUniqs
  match Own.Plain.Certificate.admit progArrBorrowUniq ownP9d with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"FAIL RcLowerTest 9d: Certificate.admit refused liveMapArr: {e}")
  let (_, _, buArt) ← compileInlined progArrBorrowUniq ["inl_arr_bu"]
  let buExe := logs / "rc-arr-inline-bu"
  match TestShell.writeExe mem ["cx_init", "cx_drop", "cx_inl_arr_bu"] buArt.object with
  | .error err => throw (IO.userError s!"FAIL TestShell.writeExe(rc-arr-inline-bu): {err}")
  | .ok exeBytes =>
    IO.FS.writeBinFile buExe exeBytes
    IO.setAccessRights buExe { user := { read := true, write := true, execution := true } }
  let n9d ← Session.withSession buExe (seconds := some 30) fun s => do
    let h : Harness := { s, base := mem.base, assertions := ← IO.mkRef 0 }
    require h mem.ok "arr-inline-bu: guarded native stack & region"
    let _ ← freshArena h
    for n in [0, 1, 10, 42] do
      let exp ← evalFirNat progArrBorrowUniq 0 [n]
      let (rax, rdx) ← invoke h 2 [n]
      require h (rax == 0 && rdx % 2 == 1 && rdx / 2 == exp)
        s!"inl_arr_bu({n}): native={rdx / 2} == Fir.run={exp}"
    h.assertions.get
  total := total + n9a + n9o + n9b + n9d + 4
  IO.println s!"PASS RcLowerTest 9/9: ArrayInline fast paths (incl. arrPush + liveMapArr @borrowed/@unique) & packed ElemKind RC wrappers [{n9a + n9o + n9b + n9d + 4} assertions]"

  -- 10: Adaptive packed `.w8` / `.w32` / `.boxed` representation, promotion (`set` & `push`),
  -- cross-kind `append` & `copySlice`, and 1-byte/elem compact arena footprint check!
  -- f0(n): replicate n 1 (u8), set idx 0 to 300 (promote u8->u32), push 2^40 (promote u32->boxed),
  --        set idx 1 to 200 (fits boxed), sum elements + size.
  let bigVal : Nat := 1099511627776 -- 2^40 (exceeds u32, forces boxed!)
  let f10PromoteBody : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 1]) <|
    .bind 2 (arr .set [v 1, lit 0, lit 300]) <|
    .bind 3 (arr .push [v 2, lit bigVal]) <|
    .bind 4 (arr .set [v 3, lit 1, lit 200]) <|
    .bind 5 (arr .get [v 4, lit 0]) <|
    .bind 6 (arr .get [v 4, lit 1]) <|
    .bind 7 (arr .get [v 4, v 0]) <|
    .bind 8 (arr .size [v 4]) <|
    .bind 9 (natOp .natAdd (v 5) (v 6)) <|
    .bind 10 (natOp .natAdd (v 9) (v 7)) <|
    .bind 11 (natOp .natAdd (v 10) (v 8)) <|
    .ret (v 11)
  -- f1(k): cross-kind append & copySlice: u8 ++ u32, copySlice u8->u32, copySlice u32->u8 (promotes!),
  --        copySlice boxed->u8 (promotes!), plus extract on u8 & u32.
  let f10CrossBody : Fir.Code :=
    .bind 1 (arr .replicate [lit 4, lit 7]) <|          -- u8: #[7,7,7,7]
    .bind 2 (arr .replicate [lit 4, lit 1000]) <|       -- u32: #[1000,1000,1000,1000]
    .bind 3 (arr .replicate [lit 4, lit bigVal]) <|     -- boxed: #[2^40,...]
    .bind 4 (arr .append [v 1, v 2]) <|                 -- u8 ++ u32 -> u32 len 8
    .bind 5 (arr .copySlice [v 2, lit 1, v 1, lit 1, lit 2]) <| -- u32 into u8 -> u32 #[7,1000,1000,7]
    .bind 6 (arr .copySlice [v 3, lit 0, v 5, lit 2, lit 1]) <| -- boxed into u32 -> boxed #[7,1000,2^40,7]
    .bind 7 (arr .extract [v 4, lit 2, lit 6]) <|       -- extract u32 #[7,7,1000,1000]
    .bind 8 (arr .get [v 6, lit 0]) <|
    .bind 9 (arr .get [v 6, lit 1]) <|
    .bind 10 (arr .get [v 6, lit 2]) <|
    .bind 11 (arr .get [v 7, lit 1]) <|
    .bind 12 (arr .get [v 7, lit 2]) <|
    .bind 13 (natOp .natAdd (v 8) (v 9)) <|
    .bind 14 (natOp .natAdd (v 13) (v 10)) <|
    .bind 15 (natOp .natAdd (v 14) (v 11)) <|
    .bind 16 (natOp .natAdd (v 15) (v 12)) <|
    .bind 17 (natOp .natAdd (v 16) (v 0)) <|
    .ret (v 17)
  -- f2(n): allocate a u8 array of n bytes (e.g. n = 8192 -> ~8 KB packed vs 64 KB boxed!),
  --        mutate via inline u8 set, read via inline u8 get.
  let f10CompactU8Body : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 42]) <|
    .bind 2 (arr .set [v 1, lit 0, lit 99]) <|
    .bind 3 (arr .set [v 2, lit 100, lit 255]) <|
    .bind 4 (arr .get [v 3, lit 0]) <|
    .bind 5 (arr .get [v 3, lit 100]) <|
    .bind 6 (arr .get [v 3, lit 200]) <|
    .bind 7 (natOp .natAdd (v 4) (v 5)) <|
    .bind 8 (natOp .natAdd (v 7) (v 6)) <|
    .ret (v 8)
  let progAdaptive : Fir.Program :=
    mkProg
      [mkFun 0 [0] f10PromoteBody,
       mkFun 1 [0] f10CrossBody,
       mkFun 2 [0] f10CompactU8Body]
      [0, 1, 2]
  let n10 ← compileAndRun logs "adaptive" progAdaptive ["adapt_promote", "adapt_cross", "adapt_u8"] fun h => do
    let _ ← freshArena h 131072
    checkNatAgree h progAdaptive 0 [2] "adapt_promote(2)"
    checkNatAgree h progAdaptive 0 [10] "adapt_promote(10)"
    checkNatAgree h progAdaptive 1 [5] "adapt_cross(5)"
    -- Compact u8 footprint check: 8192-byte u8 array MUST fit inside a 24 KiB arena (boxed needs >64 KiB!)
    let _ ← freshArena h 24576
    checkNatAgree h progAdaptive 2 [8192] "adapt_u8(8192 in 24KiB arena)"
  total := total + n10
  IO.println s!"PASS RcLowerTest 10/10: Adaptive packed .w8/.w32/.boxed + promotions + cross-kind ops + 8x memory compaction [{n10} assertions]"

  -- 11: Wave 5 Track A — Static ElemKind specialization (u8 / smallU32 / wideU32 / boxed),
  -- fused `arrGet + inc` (packed skips inc; boxed inlines inc; cold fallback on mismatch),
  -- and inlined constructor `alloc` on the array route.
  -- f1(a, i): read-only helper reading `a[i]` (called with a u8 array -> interprocedural .u8 hint)
  let f11ReadU8Body : Fir.Code :=
    .bind 2 (arr .get [v 0, v 1]) <|
    .ret (v 2)
  -- f2(a, i): read-only helper reading `a[i]` (called with a wideU32 array -> interprocedural .wideU32 hint)
  let f11ReadU32Body : Fir.Code :=
    .bind 2 (arr .get [v 0, v 1]) <|
    .ret (v 2)
  -- f0(n): builds u8 array via replicate n 7, mutates with 200, reads via f1;
  --        builds wideU32 array via replicate n 100000, mutates with 123456, reads via f2;
  --        builds boxed Array (Pair Nat Nat), reads element twice (exercising fused arrGet+inc on boxed!),
  --        and returns sum of results.
  let f11DriverBody : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 7]) <|
    .bind 2 (arr .set [v 1, lit 0, lit 200]) <|
    .bind 3 (.call 1 [v 2, lit 0]) <|
    .bind 4 (arr .replicate [v 0, lit 100000]) <|
    .bind 5 (arr .set [v 4, lit 0, lit 123456]) <|
    .bind 6 (.call 2 [v 5, lit 0]) <|
    .bind 7 (.ctor pairCtor [v 3, v 6]) <|
    .bind 8 (arr .replicate [v 0, v 7]) <|
    .bind 9 (arr .get [v 8, lit 0]) <|
    .bind 10 (arr .get [v 8, lit 1]) <|
    .bind 11 (.proj 9 kPair 0) <|
    .bind 12 (.proj 10 kPair 1) <|
    .bind 13 (natOp .natAdd (v 11) (v 12)) <|
    .ret (v 13)
  let progSpec : Fir.Program :=
    mkProg
      [mkFun 0 [0] f11DriverBody,
       mkFun 1 [0, 1] f11ReadU8Body,
       mkFun 2 [0, 1] f11ReadU32Body]
      [0]
  let n11 ← compileAndRun logs "spec-hotpath" progSpec ["spec_driver"] fun h => do
    let _ ← freshArena h 131072
    checkNatAgree h progSpec 0 [4] "spec_driver(4)"
    checkNatAgree h progSpec 0 [16] "spec_driver(16)"
    -- Verify zero bump growth across repeated calls (proving boxed arrGet+inc + inline alloc + dec balance!)
    let _ ← freshArena h 65536
    checkNatAgree h progSpec 0 [8] "spec_driver_warmup(8)"
    let bumpBefore ← ctxField h (-40)
    for _ in List.range 5 do
      checkNatAgree h progSpec 0 [8] "spec_driver_recycle(8)"
    let bumpAfter ← ctxField h (-40)
    require h (bumpAfter == bumpBefore)
      s!"spec_driver zero bump growth on boxed arrGet+inc & inline alloc (before={bumpBefore}, after={bumpAfter})"
  -- Also directly verify `verifiedArrLayout` & `ArrayInline.classify` specialize `f1` to `.packed .w8`
  -- and `f2` to `.packed .w32` (zero dynamic tag dispatch!).
  let mut specChecks := 0
  let (cert11, _) ← match Recheck.RcReplay.produceArrFir { names := ["spec_driver"] } progSpec with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 11 produceArrFir: {e.render}")
  let own11 ← match Own.Plain.Certificate.admit progSpec cert11.own with
    | .ok a => pure a
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 11 admit: {e}")
  let some cand11 := Cfg.Rc.generate progSpec own11.bodies
    | throw (IO.userError "FAIL RcLowerTest 11: Cfg.Rc.generate returned none")
  let raw11 ← match preInline { names := ["spec_driver"] } progSpec own11.bodies cand11 own11.borrows own11.uniqs with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 11: preInline failed: {e}")
  let lay11 : Cfg.Rc.Native.Layout := ⟨cand11.base.size, cand11.base.ctors.filter (fun c => c.arity > 0)⟩
  -- In f1 (funId 1), param 0 is the u8 array -> must specialize arrGet to static `.packed .w8`!
  let mut sawU8Single := false
  if let some f1 := raw11.funcs[1]? then
    for blk in f1.blocks do
      for s in blk.body do
        if let some (.arrGet _ _ _ (.packed .w8)) := Cfg.Rc.ArrayInline.classify lay11 s then
          sawU8Single := true
  unless sawU8Single do
    throw (IO.userError "FAIL RcLowerTest 11: expected f1 arrGet to specialize to static `.packed .w8`")
  specChecks := specChecks + 1
  -- In f2 (funId 2), param 0 is the wideU32 array -> must specialize arrGet to static `.packed .w32`!
  let mut sawU32Primary := false
  if let some f2 := raw11.funcs[2]? then
    for blk in f2.blocks do
      for s in blk.body do
        if let some (.arrGet _ _ _ (.packed .w32)) := Cfg.Rc.ArrayInline.classify lay11 s then
          sawU32Primary := true
  unless sawU32Primary do
    throw (IO.userError "FAIL RcLowerTest 11: expected f2 arrGet to specialize to static `.packed .w32`")
  specChecks := specChecks + 1
  -- Verify the inlined + split-critical-edges program passes `Lir.Program.check` cleanly.
  let inl11 := (Cfg.Rc.ArrayInline.inlineProgram lay11 raw11).splitCriticalEdges
  match Lir.Program.check inl11 with
  | .ok () => specChecks := specChecks + 1
  | .error e => throw (IO.userError s!"FAIL RcLowerTest 11: inlineProgram Lir.Program.check failed: {e}")
  total := total + n11 + specChecks
  IO.println s!"PASS RcLowerTest 11/12: Static ElemKind specialization + fused arrGet+inc + inline alloc [{n11 + specChecks} assertions]"

  -- 12: Struct-projected scalar `Fir.Shape` propagation into packed `.w32` arrays.
  -- A struct holds `(arr : Array UInt32, flags : UInt32)` where `flags` is a wide u32 scalar.
  -- Pushing `s.flags` into `s.arr` and reading in a helper must stay static `.packed .w32`!
  let f12HelperBody : Fir.Code :=
    .bind 2 (arr .get [v 0, v 1]) <|
    .ret (v 2)
  let f12DriverBody : Fir.Code :=
    .bind 1 (arr .replicate [v 0, lit 100000]) <|
    .bind 2 (.ctor pairCtor [v 1, lit 65537]) <|
    .bind 3 (.proj 2 kPair 0) <|
    .bind 4 (.proj 2 kPair 1) <|
    .bind 5 (arr .push [v 3, v 4]) <|
    .bind 6 (.call 1 [v 5, v 0]) <|
    .ret (v 6)
  let progFieldScalar : Fir.Program :=
    mkProg
      [mkFun 0 [0] f12DriverBody,
       mkFun 1 [0, 1] f12HelperBody]
      [0]
  let n12 ← compileAndRun logs "fieldtree-scalar" progFieldScalar ["fieldtree_scalar"] fun h => do
    let _ ← freshArena h 131072
    checkNatAgree h progFieldScalar 0 [4] "fieldtree_scalar(4)"
    checkNatAgree h progFieldScalar 0 [16] "fieldtree_scalar(16)"
  let mut fieldChecks := 0
  let (cert12, _) ← match Recheck.RcReplay.produceArrFir { names := ["fieldtree_scalar"] } progFieldScalar with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 12 produceArrFir: {e.render}")
  let own12 ← match Own.Plain.Certificate.admit progFieldScalar cert12.own with
    | .ok a => pure a
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 12 admit: {e}")
  let some cand12 := Cfg.Rc.generate progFieldScalar own12.bodies
    | throw (IO.userError "FAIL RcLowerTest 12: Cfg.Rc.generate returned none")
  let raw12 ← match preInline { names := ["fieldtree_scalar"] } progFieldScalar own12.bodies cand12 own12.borrows own12.uniqs with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL RcLowerTest 12: preInline failed: {e}")
  let lay12 : Cfg.Rc.Native.Layout := ⟨cand12.base.size, cand12.base.ctors.filter (fun c => c.arity > 0)⟩
  let mut sawFieldU32Single := false
  if let some f1 := raw12.funcs[1]? then
    for blk in f1.blocks do
      for s in blk.body do
        if let some (.arrGet _ _ _ (.packed .w32)) := Cfg.Rc.ArrayInline.classify lay12 s then
          sawFieldU32Single := true
  unless sawFieldU32Single do
    throw (IO.userError "FAIL RcLowerTest 12: expected struct-projected scalar to preserve static `.packed .w32`")
  fieldChecks := fieldChecks + 1
  let inl12 := (Cfg.Rc.ArrayInline.inlineProgram lay12 raw12).splitCriticalEdges
  match Lir.Program.check inl12 with
  | .ok () => fieldChecks := fieldChecks + 1
  | .error e => throw (IO.userError s!"FAIL RcLowerTest 12: inlineProgram Lir.Program.check failed: {e}")
  total := total + n12 + fieldChecks
  IO.println s!"PASS RcLowerTest 12/13: Struct-projected scalar `Fir.Shape` propagation [{n12 + fieldChecks} assertions]"

  -- 13: Cross-function straight-line `arrPush` chain > 256 steps through `ShapeInfer.runCells`.
  -- `f1` pushes 120 bytes onto an array passed from `f0`, and `f0` pushes 180 more bytes (300 total)
  -- before returning the array as `.any` (export result), forcing backward `demoteCodeFlow` across
  -- all 300 bindings while an unrelated packed `.w8` array in `f0` stays `.packed .w8`.
  let rec pushChain (startVar : Nat) (n : Nat) (tail : Nat → Fir.Code) : Fir.Code :=
    match n with
    | 0 => tail startVar
    | k + 1 =>
      let nextVar := startVar + 1
      .bind nextVar (arr .push [v startVar, lit (nextVar % 256)]) (pushChain nextVar k tail)
  let f13HelperBody : Fir.Code :=
    pushChain 0 120 fun last => .ret (v last)
  let f13DriverBody : Fir.Code :=
    .bind 1 (arr .replicate [lit 4, lit 7]) <|
    .bind 2 (arr .get [v 1, lit 0]) <|
    .bind 3 (arr .empty [lit 0]) <|
    pushChain 3 180 fun mid =>
      .bind (mid + 1) (.call 1 [v mid]) <|
      .bind (mid + 2) (.prim .natBeq [v 0, lit 0]) <|
      .case (mid + 2)
        [ .mk kTrue
            (.bind (mid + 3) (.ctor pairCtor [v (mid + 1), v 2]) <|
             .ret (v (mid + 3))),
          .mk kFalse
            (.bind (mid + 4) (.ctor pairCtor [v 0, v 2]) <|
             .ret (v (mid + 4))) ]
        none
  let progLongChain : Fir.Program :=
    mkProg
      [mkFun 0 [0] f13DriverBody,
       mkFun 1 [0] f13HelperBody]
      [0]
  let mut chainChecks := 0
  let (sc13, ok13) := Fir.ShapeInfer.runCells progLongChain
  unless ok13 do
    throw (IO.userError "FAIL RcLowerTest 13: ShapeInfer.runCells failed on 300-push cross-function chain")
  chainChecks := chainChecks + 1
  let arrL13 := Cfg.Rc.ArrayNative.verifiedArrLayoutCells progLongChain
  unless Cfg.Rc.Raw.arrLayoutOk progLongChain arrL13 do
    throw (IO.userError "FAIL RcLowerTest 13: verifiedArrLayoutCells failed arrLayoutOk")
  chainChecks := chainChecks + 1
  unless arrL13.arrKind 0 1 == .packed .w8 do
    throw (IO.userError s!"FAIL RcLowerTest 13: expected unrelated array v1 to stay packed .w8, got {repr (arrL13.arrKind 0 1)} (shape={Fir.ShapeInfer.render ((sc13.fn 0).var 1)})")
  chainChecks := chainChecks + 1
  unless arrL13.arrKind 0 3 == .boxed && arrL13.arrKind 1 120 == .boxed do
    throw (IO.userError s!"FAIL RcLowerTest 13: expected demoted chain to be boxed, got v3={repr (arrL13.arrKind 0 3)}, f1.v120={repr (arrL13.arrKind 1 120)}")
  chainChecks := chainChecks + 1
  total := total + chainChecks
  IO.println s!"PASS RcLowerTest 13/13: Cross-function 300-push `ShapeInfer.runCells` settling preserves unrelated packed arrays [{chainChecks} assertions]"

  IO.println s!"PASS RcLowerTest: {total} total end-to-end certified RC array assertions"
  return total

end IxCCTests.Array.RcLowerTest
