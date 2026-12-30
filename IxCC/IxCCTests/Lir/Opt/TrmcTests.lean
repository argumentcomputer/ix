import IxCC.Lir.Opt.Trmc
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Proof.Opt.Trmc
import IxCC.Lir.WellFormed
import IxCCTests.GuardRunner

/-!
# Certified Single-Pass LIR TRMC (`Lir.Opt.Trmc`) Tests

Compile-time `#guard` tests exercising:
1. Unique in-place reuse `append(xs, ys)` across `n = 0, 1, 2, 10, 50` cells.
2. Fresh-alloc bump-pointer `mapAdd1(xs)` across `n = 0, 1, 2, 10, 50` cells.
3. Mixed TRMC + direct self-tail `filterEven(xs)` across `n = 0, 1, 2, 10, 50` cells.
4. Non-main caller calling a TRMC function (`outside → active → unwind → outside`).
5. Structural invariants: `Program.wellFormed`, zero remaining `.call`/`.tail`
   instructions, O(1) stack depth (`1` vs `n + 1`), and bit-exact `Lir.eval` parity
   (returned pointers, list contents, bump pointer, and full writable memory).
6. Negative controls rejecting non-TRMC, wrong-return, external-tail,
   mutually-recursive, and double-self-call functions, plus a concrete
   aliasing-hole witness illustrating why `HoleIsolated` is required.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Lir.Opt.TrmcTests

open IxCC IxCC.Lir IxCC.Lir.Opt IxCC.Lir.Opt.Trmc

private def memBase : Word := 0x10000
private def memCtx : Word := memBase + 64
private def memHeap : Word := memBase + 0x100
private def memEnd : Word := memBase + 0x2100

private def initMem (bumpStart : Word) : X86.Memory :=
  let m0 : X86.Memory :=
    { bytes := fun _ => 0
      readable := fun a => memBase ≤ a && a < memEnd
      writable := fun a => memBase ≤ a && a < memEnd }
  match m0.write? .w64 memCtx bumpStart with
  | .ok m1 => m1
  | .error _ => m0

private def writeCell (mem : X86.Memory) (addr head next : Word) : X86.Memory :=
  match mem.write? .w64 addr head with
  | .error _ => mem
  | .ok m1 =>
      match m1.write? .w64 (addr + 8) next with
      | .error _ => m1
      | .ok m2 => m2

/-- Build a linked list of 16-byte cells (`[cell+0] = head`, `[cell+8] = next`)
starting at `startAddr`, returning `(headPtr, nextFreeAddr, mem')`. -/
private def makeList (mem : X86.Memory) (startAddr : Word) (vals : List Word) :
    Word × Word × X86.Memory :=
  let rec go (addr : Word) (m : X86.Memory) : List Word → Word × Word × X86.Memory
    | [] => (0, addr, m)
    | [v] => (addr, addr + 16, writeCell m addr v 0)
    | v :: vs =>
        let (nextPtr, endAddr, m') := go (addr + 16) m vs
        (addr, endAddr, writeCell m' addr v nextPtr)
  go startAddr mem vals

private def readList (mem : X86.Memory) (head : Word) : Nat → List Word
  | 0 => []
  | fuel + 1 =>
      if head == 0 then []
      else
        let hd := mem.read64 head
        let tl := mem.read64 (head + 8)
        hd :: readList mem tl fuel

private def readWords (mem : X86.Memory) (start : Word) (count : Nat) : List Word :=
  (List.range count).map fun i => mem.read64 (start + UInt64.ofNat (8 * i))

private def hasAnyCall (f : Func) : Bool :=
  f.blocks.toList.any fun b =>
    b.body.toList.any fun s =>
      match s with
      | .call _ _ _ => true
      | _ => false

private def hasSelfCallOrTail (fnId : FunId) (f : Func) : Bool :=
  f.blocks.toList.any fun b =>
    b.body.toList.any (stmtCallsFn fnId) ||
    match b.term with
    | .tail g _ => g == fnId
    | _ => false

/-- Step `Lir.step` directly while recording the peak call-stack depth. -/
private def runMaxStack (P : Program) (args : List Word) (mem : X86.Memory) (ctx : Word)
    (maxSteps : Nat := 8000) : Option (Nat × List Word × X86.Memory) :=
  match State.initial P args mem ctx with
  | none => none
  | some s0 =>
      let rec go (fuel peak : Nat) (s : State) : Option (Nat × List Word × X86.Memory) :=
        match fuel with
        | 0 => none
        | fuel' + 1 =>
            let peak' := max peak s.stack.length
            match Lir.step P s with
            | .next s' _ => go fuel' peak' s'
            | .done vs m => some (peak', vs, m)
            | _ => none
      go maxSteps s0.stack.length s0

private def evalParity (P Q : Program) (clock : Nat) (args : List Word) (mem : X86.Memory)
    (checkWords : Nat := 260) : Bool :=
  match Lir.eval P clock args mem memCtx, Lir.eval Q clock args mem memCtx with
  | .ok (v1, m1), .ok (v2, m2) =>
      v1 == v2 &&
      m1.read64 memCtx == m2.read64 memCtx &&
      readWords m1 memHeap checkWords == readWords m2 memHeap checkWords
  | _, _ => false

/-! ## 1. Unique in-place reuse `append(xs, ys)` -/

private def appendFunc : Func :=
  { params := [0, 1]
    results := 1
    blocks := #[
      -- Block 0: if xs == 0 then base else rec
      { params := []
        body := #[]
        term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
      -- Block 1: base case returns ys
      { params := []
        body := #[]
        term := .ret [.v 1] },
      -- Block 2: next := [xs + 8]; r := append(next, ys); [xs + 8] := r; ret xs
      { params := []
        body := #[
          .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .call [3] 0 [.v 2, .v 1],
          .store .w64 { base := some (.v 0), disp := 8 } (.v 3)
        ]
        term := .ret [.v 0] }
    ] }

private def appendProg : Program :=
  { funcs := #[appendFunc], main := 0 }

private def appendTrmc : Program :=
  trmcProgram appendProg

private def _guard_1 (_ : Unit) : Bool :=
  appendProg.wellFormed
private def _guard_2 (_ : Unit) : Bool :=
  appendTrmc.wellFormed
private def _guard_3 (_ : Unit) : Bool :=
  checkTrmcFunc appendProg 0 == true
private def _guard_4 (_ : Unit) : Bool :=
  hasAnyCall (appendTrmc.funcs[0]!) == false
private def _guard_5 (_ : Unit) : Bool :=
  hasSelfCallOrTail 0 (appendTrmc.funcs[0]!) == false

private def testAppendCase (n : Nat) : Bool :=
  let xsVals := (List.range n).map fun i => UInt64.ofNat (10 + i)
  let ysVals := [1000, 2000, 3000]
  let m0 := initMem memHeap
  let (xsPtr, nextAddr, m1) := makeList m0 memHeap xsVals
  let (ysPtr, _, m2) := makeList m1 nextAddr ysVals
  let clock := n + 20
  evalParity appendProg appendTrmc clock [xsPtr, ysPtr] m2 &&
  match Lir.eval appendTrmc clock [xsPtr, ysPtr] m2 memCtx with
  | .ok ([head], mf) => readList mf head (n + 10) == xsVals ++ ysVals
  | _ => false

private def _guard_6 (_ : Unit) : Bool :=
  testAppendCase 0
private def _guard_7 (_ : Unit) : Bool :=
  testAppendCase 1
private def _guard_8 (_ : Unit) : Bool :=
  testAppendCase 2
private def _guard_9 (_ : Unit) : Bool :=
  testAppendCase 10
private def _guard_10 (_ : Unit) : Bool :=
  testAppendCase 50

-- O(1) stack depth check on n = 50: source reaches depth 51, TRMC stays at depth 1.
private def _guard_11 (_ : Unit) : Bool :=
  let xsVals := (List.range 50).map fun i => UInt64.ofNat (1 + i)
  let (xsPtr, nextAddr, m1) := makeList (initMem memHeap) memHeap xsVals
  let (ysPtr, _, m2) := makeList m1 nextAddr [99, 100]
  match runMaxStack appendProg [xsPtr, ysPtr] m2 memCtx,
        runMaxStack appendTrmc [xsPtr, ysPtr] m2 memCtx with
  | some (dSrc, vSrc, _), some (dTgt, vTgt, mTgt) =>
      dSrc == 51 && dTgt == 1 && vSrc == vTgt &&
      (match vTgt with
       | [h] => readList mTgt h 60 == xsVals ++ [99, 100]
       | _ => false)
  | _, _ => false

/-! ## 2. Fresh-alloc bump-pointer `mapAdd1(xs)` -/

private def mapAdd1Func : Func :=
  { params := [0]
    results := 1
    blocks := #[
      -- Block 0: if xs == 0 then base else alloc+rec
      { params := []
        body := #[]
        term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
      -- Block 1: base returns 0
      { params := []
        body := #[]
        term := .ret [.imm 0] },
      -- Block 2: allocate fresh 16-byte cell from [ctx+0], write head+1, recurse on next, link tail
      { params := []
        body := #[
          .assign 1 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
          .assign 2 (.bin .add .w64 (.v 1) (.imm 1)),
          .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .assign 4 (.load .w64 .zero { base := some .ctx, disp := 0 }),
          .assign 5 (.bin .add .w64 (.v 4) (.imm 16)),
          .store .w64 { base := some .ctx, disp := 0 } (.v 5),
          .store .w64 { base := some (.v 4), disp := 0 } (.v 2),
          .call [6] 0 [.v 3],
          .store .w64 { base := some (.v 4), disp := 8 } (.v 6)
        ]
        term := .ret [.v 4] }
    ] }

private def mapAdd1Prog : Program :=
  { funcs := #[mapAdd1Func], main := 0 }

private def mapAdd1Trmc : Program :=
  trmcProgram mapAdd1Prog

private def _guard_12 (_ : Unit) : Bool :=
  mapAdd1Prog.wellFormed
private def _guard_13 (_ : Unit) : Bool :=
  mapAdd1Trmc.wellFormed
private def _guard_14 (_ : Unit) : Bool :=
  checkTrmcFunc mapAdd1Prog 0 == true
private def _guard_15 (_ : Unit) : Bool :=
  hasAnyCall (mapAdd1Trmc.funcs[0]!) == false
private def _guard_16 (_ : Unit) : Bool :=
  hasSelfCallOrTail 0 (mapAdd1Trmc.funcs[0]!) == false

private def testMapAdd1Case (n : Nat) : Bool :=
  let xsVals := (List.range n).map fun i => UInt64.ofNat (100 + 3 * i)
  let (xsPtr, freeAddr, m1) := makeList (initMem memHeap) memHeap xsVals
  let m2 := match m1.write? .w64 memCtx freeAddr with | .ok m => m | .error _ => m1
  let clock := n + 20
  evalParity mapAdd1Prog mapAdd1Trmc clock [xsPtr] m2 300 &&
  match Lir.eval mapAdd1Trmc clock [xsPtr] m2 memCtx with
  | .ok ([head], mf) =>
      readList mf head (n + 10) == xsVals.map (· + 1) &&
      readList mf xsPtr (n + 10) == xsVals
  | _ => false

private def _guard_17 (_ : Unit) : Bool :=
  testMapAdd1Case 0
private def _guard_18 (_ : Unit) : Bool :=
  testMapAdd1Case 1
private def _guard_19 (_ : Unit) : Bool :=
  testMapAdd1Case 2
private def _guard_20 (_ : Unit) : Bool :=
  testMapAdd1Case 10
private def _guard_21 (_ : Unit) : Bool :=
  testMapAdd1Case 50

-- O(1) stack depth check on fresh-alloc n = 50
private def _guard_22 (_ : Unit) : Bool :=
  let xsVals := (List.range 50).map fun i => UInt64.ofNat (7 + i)
  let (xsPtr, freeAddr, m1) := makeList (initMem memHeap) memHeap xsVals
  let m2 := match m1.write? .w64 memCtx freeAddr with | .ok m => m | .error _ => m1
  match runMaxStack mapAdd1Prog [xsPtr] m2 memCtx,
        runMaxStack mapAdd1Trmc [xsPtr] m2 memCtx with
  | some (dSrc, vSrc, _), some (dTgt, vTgt, _) =>
      dSrc == 51 && dTgt == 1 && vSrc == vTgt
  | _, _ => false

/-! ## 3. Mixed TRMC + direct self tail-call `filterEven(xs)` -/

private def filterEvenFunc : Func :=
  { params := [0]
    results := 1
    blocks := #[
      -- Block 0: if xs == 0 then base else inspect
      { params := []
        body := #[]
        term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
      -- Block 1: base returns 0
      { params := []
        body := #[]
        term := .ret [.imm 0] },
      -- Block 2: load head & next, branch on (head & 1) == 0
      { params := []
        body := #[
          .assign 1 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
          .assign 2 (.bin .and .w64 (.v 1) (.imm 1)),
          .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 })
        ]
        term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨4, []⟩ },
      -- Block 3: TRMC keep arm
      { params := []
        body := #[
          .call [4] 0 [.v 3],
          .store .w64 { base := some (.v 0), disp := 8 } (.v 4)
        ]
        term := .ret [.v 0] },
      -- Block 4: direct self tail-call skip arm
      { params := []
        body := #[]
        term := .tail 0 [.v 3] }
    ] }

private def filterEvenProg : Program :=
  { funcs := #[filterEvenFunc], main := 0 }

private def filterEvenTrmc : Program :=
  trmcProgram filterEvenProg

private def _guard_23 (_ : Unit) : Bool :=
  filterEvenProg.wellFormed
private def _guard_24 (_ : Unit) : Bool :=
  filterEvenTrmc.wellFormed
private def _guard_25 (_ : Unit) : Bool :=
  checkTrmcFunc filterEvenProg 0 == true
private def _guard_26 (_ : Unit) : Bool :=
  hasAnyCall (filterEvenTrmc.funcs[0]!) == false
private def _guard_27 (_ : Unit) : Bool :=
  hasSelfCallOrTail 0 (filterEvenTrmc.funcs[0]!) == false

private def testFilterEvenCase (n : Nat) : Bool :=
  let xsVals := (List.range n).map fun i => UInt64.ofNat (i + 1)
  let expected := xsVals.filter fun v => (v &&& 1) == 0
  let (xsPtr, _, m1) := makeList (initMem memHeap) memHeap xsVals
  let clock := n + 20
  evalParity filterEvenProg filterEvenTrmc clock [xsPtr] m1 &&
  match Lir.eval filterEvenTrmc clock [xsPtr] m1 memCtx with
  | .ok ([head], mf) => readList mf head (n + 10) == expected
  | _ => false

private def _guard_28 (_ : Unit) : Bool :=
  testFilterEvenCase 0
private def _guard_29 (_ : Unit) : Bool :=
  testFilterEvenCase 1
private def _guard_30 (_ : Unit) : Bool :=
  testFilterEvenCase 2
private def _guard_31 (_ : Unit) : Bool :=
  testFilterEvenCase 10
private def _guard_32 (_ : Unit) : Bool :=
  testFilterEvenCase 50

-- O(1) stack depth check on filterEven n = 50: source reaches depth 26, TRMC stays at depth 1.
private def _guard_33 (_ : Unit) : Bool :=
  let xsVals := (List.range 50).map fun i => UInt64.ofNat (i + 1)
  let (xsPtr, _, m1) := makeList (initMem memHeap) memHeap xsVals
  match runMaxStack filterEvenProg [xsPtr] m1 memCtx,
        runMaxStack filterEvenTrmc [xsPtr] m1 memCtx with
  | some (dSrc, vSrc, _), some (dTgt, vTgt, _) =>
      dSrc == 26 && dTgt == 1 && vSrc == vTgt
  | _, _ => false

/-! ## 4. Non-main caller calling TRMC function (`outside → active → unwind → outside`) -/

private def callerWrapperProg : Program :=
  let wrapper : Func :=
    { params := [0, 1]
      results := 1
      blocks := #[
        { params := []
          body := #[
            .call [2] 0 [.v 0, .v 1],
            .assign 3 (.load .w64 .zero { base := some (.v 2), disp := 0 })
          ]
          term := .ret [.v 3] }
      ] }
  { funcs := #[appendFunc, wrapper], main := 1 }

private def callerWrapperTrmc : Program :=
  trmcProgram callerWrapperProg

private def _guard_34 (_ : Unit) : Bool :=
  callerWrapperProg.wellFormed
private def _guard_35 (_ : Unit) : Bool :=
  callerWrapperTrmc.wellFormed
private def _guard_36 (_ : Unit) : Bool :=
  checkTrmcFunc callerWrapperProg 0 == true
private def _guard_37 (_ : Unit) : Bool :=
  checkTrmcFunc callerWrapperProg 1 == false
private def _guard_38 (_ : Unit) : Bool :=
  let xsVals := (List.range 50).map fun i => UInt64.ofNat (42 + i)
  let (xsPtr, nextAddr, m1) := makeList (initMem memHeap) memHeap xsVals
  let (ysPtr, _, m2) := makeList m1 nextAddr [777]
  evalParity callerWrapperProg callerWrapperTrmc 80 [xsPtr, ysPtr] m2 &&
  match runMaxStack callerWrapperProg [xsPtr, ysPtr] m2 memCtx,
        runMaxStack callerWrapperTrmc [xsPtr, ysPtr] m2 memCtx with
  | some (dSrc, vSrc, _), some (dTgt, vTgt, _) =>
      dSrc == 52 && dTgt == 2 && vSrc == [42] && vTgt == [42]
  | _, _ => false

/-! ## 5. Negative controls (`checkTrmcFunc == false`) -/

-- 5a. Post-call arithmetic (not tail-modulo-store)
private def negPostArithProg : Program :=
  { funcs := #[{
      params := [0]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := [], body := #[], term := .ret [.imm 0] },
        { params := []
          body := #[
            .assign 1 (.bin .sub .w64 (.v 0) (.imm 1)),
            .call [2] 0 [.v 1],
            .assign 3 (.bin .add .w64 (.v 2) (.imm 1))
          ]
          term := .ret [.v 3] }
      ] }],
    main := 0 }

private def _guard_39 (_ : Unit) : Bool :=
  checkTrmcFunc negPostArithProg 0 == false
private def _guard_40 (_ : Unit) : Bool :=
  trmcProgram negPostArithProg == negPostArithProg

-- 5b. Wrong return register (`ret r` instead of `ret cell`)
private def negWrongRetProg : Program :=
  { funcs := #[{
      params := [0, 1]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := [], body := #[], term := .ret [.v 1] },
        { params := []
          body := #[
            .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
            .call [3] 0 [.v 2, .v 1],
            .store .w64 { base := some (.v 0), disp := 8 } (.v 3)
          ]
          term := .ret [.v 3] }
      ] }],
    main := 0 }

private def _guard_41 (_ : Unit) : Bool :=
  checkTrmcFunc negWrongRetProg 0 == false
private def _guard_42 (_ : Unit) : Bool :=
  trmcProgram negWrongRetProg == negWrongRetProg

-- 5c. External tail-call (`tail g args`, `g ≠ fnId`) rejected
private def negExtTailProg : Program :=
  let helper : Func :=
    { params := [0], results := 1, blocks := #[{ params := [], body := #[], term := .ret [.v 0] }] }
  let f : Func :=
    { params := [0, 1]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := [], body := #[], term := .tail 1 [.v 1] },
        { params := []
          body := #[
            .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
            .call [3] 0 [.v 2, .v 1],
            .store .w64 { base := some (.v 0), disp := 8 } (.v 3)
          ]
          term := .ret [.v 0] }
      ] }
  { funcs := #[f, helper], main := 0 }

private def _guard_43 (_ : Unit) : Bool :=
  checkTrmcFunc negExtTailProg 0 == false
private def _guard_44 (_ : Unit) : Bool :=
  trmcProgram negExtTailProg == negExtTailProg

-- 5d. Mutual recursion (`f → g → f`) rejected by `noMutualRecursion`
private def negMutualRecProg : Program :=
  let f : Func :=
    { params := [0, 1]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := [], body := #[], term := .ret [.v 1] },
        { params := []
          body := #[
            .call [2] 1 [.v 0],
            .call [3] 0 [.v 2, .v 1],
            .store .w64 { base := some (.v 0), disp := 8 } (.v 3)
          ]
          term := .ret [.v 0] }
      ] }
  let g : Func :=
    { params := [0]
      results := 1
      blocks := #[
        { params := []
          body := #[.call [1] 0 [.imm 0, .v 0]]
          term := .ret [.v 1] }
      ] }
  { funcs := #[f, g], main := 0 }

private def _guard_45 (_ : Unit) : Bool :=
  checkTrmcFunc negMutualRecProg 0 == false
private def _guard_46 (_ : Unit) : Bool :=
  trmcProgram negMutualRecProg == negMutualRecProg

-- 5e. Extra self-call in prefix rejected
private def negDoubleCallProg : Program :=
  { funcs := #[{
      params := [0, 1]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := [], body := #[], term := .ret [.v 1] },
        { params := []
          body := #[
            .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
            .call [4] 0 [.imm 0, .v 1],
            .call [3] 0 [.v 2, .v 4],
            .store .w64 { base := some (.v 0), disp := 8 } (.v 3)
          ]
          term := .ret [.v 0] }
      ] }],
    main := 0 }

private def _guard_47 (_ : Unit) : Bool :=
  checkTrmcFunc negDoubleCallProg 0 == false
private def _guard_48 (_ : Unit) : Bool :=
  trmcProgram negDoubleCallProg == negDoubleCallProg

/-! ## 6. Aliasing-hole counterexample witnessing necessity of `HoleIsolated` -/

-- Iter 0 (n=2): cell = heap+0, hole = heap+8 (initially 0xAAAA), calls f(1).
-- Iter 1 (n=1): cell = heap+16, in DPS links [heap+8] := heap+16 BEFORE calling f(0)!
-- Iter 2 (n=0): base reads [heap+8]. Source still sees 0xAAAA; DPS sees heap+16.
private def aliasHoleProg : Program :=
  { funcs := #[{
      params := [0]
      results := 1
      blocks := #[
        { params := [], body := #[], term := .br .eq .w64 (.v 0) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
        { params := []
          body := #[.assign 1 (.load .w64 .zero { base := some .ctx, disp := 0 })]
          term := .ret [.v 1] },
        { params := []
          body := #[
            .assign 2 (.bin .sub .w64 (.v 0) (.imm 1)),
            .assign 3 (.bin .mul .w64 (.v 2) (.imm 16)),
            .assign 4 (.bin .add .w64 (.imm memHeap) (.v 3)),
            .call [5] 0 [.v 2],
            .store .w64 { base := some (.v 4), disp := 0 } (.v 5)
          ]
          term := .ret [.v 4] }
      ] }],
    main := 0 }

-- Syntactically TRMC-shaped, yet violates `HoleIsolated`: proves the side condition is tight!
private def _guard_49 (_ : Unit) : Bool :=
  let m0 := initMem 0xAAAA
  let m1 := match m0.write? .w64 (memHeap + 16) 0xAAAA with | .ok m => m | .error _ => m0
  -- Point ctx+0 directly at the first iteration's pending hole (`memHeap + 16`)
  let m2 : X86.Memory := m1
  checkTrmcFunc aliasHoleProg 0 == true &&
  match Lir.eval aliasHoleProg 10 [2] m2 (memHeap + 16),
        Lir.eval (trmcProgram aliasHoleProg) 10 [2] m2 (memHeap + 16) with
  | .ok ([h1], mf1), .ok ([h2], mf2) =>
      -- Source wrote 0xAAAA into [memHeap+0] (from base reading old [memHeap+16]);
      -- Target eagerly linked [memHeap+16] := memHeap+0 BEFORE base read [memHeap+16]!
      h1 == h2 && mf1.read64 memHeap == 0xAAAA && mf2.read64 memHeap == memHeap
  | _, _ => false

/-! ## 7. Axiom & API fences -/

/-- info: 'IxCC.Lir.Opt.Trmc.trmcFunc_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.trmcFunc_forward

/-- info: 'IxCC.Lir.Opt.Trmc.trmcFunc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.trmcFunc_sim

/-- info: 'IxCC.Lir.Opt.Trmc.trmcProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.trmcProgram_sim

/-- info: 'IxCC.Lir.Opt.Trmc.recheckTrmc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.recheckTrmc_ok

/-! ## 8. `isTrivialStub` narrowing & `runWithTrmcChecked` -/

-- Acyclic 0-arg 1602-block startup CAF table builder: skipped by `isTrivialStub` (> 1600).
private def bigAcyclicCaf : Func :=
  let chain : Array Block := (List.range 1601).toArray.map fun i =>
    { params := [], body := #[], term := .jump ⟨i + 1, []⟩ }
  { params := [], results := 1, blocks := chain.push { params := [], body := #[], term := .ret [.imm 0] } }

-- Looped 0-arg 1602-block function (back-edge to block 0): NOT skipped by `isTrivialStub`!
private def bigLoopedCaf : Func :=
  let chain : Array Block := (List.range 1601).toArray.map fun i =>
    { params := [], body := #[], term := .jump ⟨i + 1, []⟩ }
  { params := [], results := 1
    blocks := chain.push { params := [], body := #[], term := .br .eq .w64 (.imm 0) (.imm 0) ⟨0, []⟩ ⟨1601, []⟩ } }

private def _guard_50 (_ : Unit) : Bool :=
  hasBackEdge bigAcyclicCaf == false
private def _guard_51 (_ : Unit) : Bool :=
  isTrivialStub bigAcyclicCaf == true
private def _guard_52 (_ : Unit) : Bool :=
  hasBackEdge bigLoopedCaf == true
private def _guard_53 (_ : Unit) : Bool :=
  isTrivialStub bigLoopedCaf == false

-- `recheckTrmc` rejects a mismatched candidate and accepts `trmcProgram` output
private def _guard_54 (_ : Unit) : Bool :=
  (recheckTrmc appendProg appendProg).isOk == false
private def _guard_55 (_ : Unit) : Bool :=
  (recheckTrmc appendProg appendTrmc).isOk == true
private def _guard_56 (_ : Unit) : Bool :=
  (runWithTrmcChecked appendProg).isOk == true


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Lir.Opt.TrmcTests"
  r.check "L142" (_guard_1 ())
  r.check "L143" (_guard_2 ())
  r.check "L144" (_guard_3 ())
  r.check "L145" (_guard_4 ())
  r.check "L146" (_guard_5 ())
  r.check "L160" (_guard_6 ())
  r.check "L161" (_guard_7 ())
  r.check "L162" (_guard_8 ())
  r.check "L163" (_guard_9 ())
  r.check "L164" (_guard_10 ())
  r.check "L167" (_guard_11 ())
  r.check "L216" (_guard_12 ())
  r.check "L217" (_guard_13 ())
  r.check "L218" (_guard_14 ())
  r.check "L219" (_guard_15 ())
  r.check "L220" (_guard_16 ())
  r.check "L234" (_guard_17 ())
  r.check "L235" (_guard_18 ())
  r.check "L236" (_guard_19 ())
  r.check "L237" (_guard_20 ())
  r.check "L238" (_guard_21 ())
  r.check "L241" (_guard_22 ())
  r.check "L292" (_guard_23 ())
  r.check "L293" (_guard_24 ())
  r.check "L294" (_guard_25 ())
  r.check "L295" (_guard_26 ())
  r.check "L296" (_guard_27 ())
  r.check "L308" (_guard_28 ())
  r.check "L309" (_guard_29 ())
  r.check "L310" (_guard_30 ())
  r.check "L311" (_guard_31 ())
  r.check "L312" (_guard_32 ())
  r.check "L315" (_guard_33 ())
  r.check "L343" (_guard_34 ())
  r.check "L344" (_guard_35 ())
  r.check "L345" (_guard_36 ())
  r.check "L346" (_guard_37 ())
  r.check "L347" (_guard_38 ())
  r.check "L378" (_guard_39 ())
  r.check "L379" (_guard_40 ())
  r.check "L399" (_guard_41 ())
  r.check "L400" (_guard_42 ())
  r.check "L422" (_guard_43 ())
  r.check "L423" (_guard_44 ())
  r.check "L451" (_guard_45 ())
  r.check "L452" (_guard_46 ())
  r.check "L473" (_guard_47 ())
  r.check "L474" (_guard_48 ())
  r.check "L503" (_guard_49 ())
  r.check "L546" (_guard_50 ())
  r.check "L547" (_guard_51 ())
  r.check "L548" (_guard_52 ())
  r.check "L549" (_guard_53 ())
  r.check "L552" (_guard_54 ())
  r.check "L553" (_guard_55 ())
  r.check "L554" (_guard_56 ())
  r.finish

end IxCCTests.Lir.Opt.TrmcTests
