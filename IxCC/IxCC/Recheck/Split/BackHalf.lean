import IxCC.Recheck.Run
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.Rc.Replay

/-!
# Per-Function Split Back-Half Rechecker & Content-Addressed Memoization (`Recheck.Split`)

Factors the back-half certificate rechecker (`Select → Validate → Alloc.apply →
Stacking facts / frame-layout check / rbp check`) into:

1. **Position-independent shallow content key (`FuncKey`)**: depends solely on
   the single function's `Lir.Func`, its `Xv.Alloc.Output`, its
   `Xv.Stacking.FrameLayout`, `env.allowRbp`, and the declared clobber sets of
   its LIR callees — never on the function's index `fn`, sibling functions, or
   Merkle/Ixon addresses.
2. **Independent per-function check unit (`checkFuncUnit`, `evalFuncKey`)**:
   runs `Xv.Select.selectFunc false` + `Xv.Select.Vec16.optFunc`,
   `Xv.Validate.func`, `Xv.Alloc.apply`, `Xv.Func.facts`,
   `Xv.Stacking.FrameLayout.check`, and `Xv.Stacking.usesRbp` for one function
   in complete isolation.
3. **Pure content-addressed memo store (`FuncMemo`)**: a persistent `Std.TreeMap`
   bucketed by a 64-bit structural fingerprint with exact `DecidableEq`
   verification on every lookup (zero hash-collision trust assumption).
4. **Top-level split & memoized drivers**:
   - `runSplit` / `runSplitMemo` (exact twin of `Recheck.run`)
   - `runTypedSplit` / `runTypedSplitMemo` (exact twin of `Recheck.runTyped`)
   - `backTypedSplit` / `backTypedSplitMemo` (exact twin of `Recheck.backTyped`)
   - `runOptSplit` / `runOptSplitMemo` (exact twin of `Recheck.OptReplay.runOpt`)
   - `runOptRcSplit` / `runOptRcSplitMemo` (exact twin of `Recheck.OptReplay.runOptRc`)
   - `runRcSplit` / `runRcSplitMemo` (exact twin of `Recheck.RcReplay.run`)
   - `runRcUnifiedSplit` / `runRcUnifiedSplitMemo` (exact twin of `Recheck.RcReplay.runUnified`)

Exact checker equality (`runSplit_eq`, `runSplitMemo_eq`, and the soundness
corollary `runSplit_sound`) is proved in `IxCC.Recheck.Split.Proof`.
All functions here are total and kernel-evaluable (zero `partial`/`unsafe`).
-/

set_option autoImplicit false

namespace IxCC.Recheck.Split

open IxCC.Lir (VReg Label FunId Word)

/-! ## Callee extraction -/

/-- Deduplicated list of direct callee `FunId`s occurring in `f`'s statements,
in order of first appearance. -/
def lirCallCallees (f : Lir.Func) : List FunId :=
  let raw := f.blocks.toList.flatMap fun b =>
    b.body.toList.filterMap fun
      | .call _ g _ => some g
      | _ => none
  let rec dedup (seen : Std.TreeMap Nat Unit compare) (acc : List FunId) :
      List FunId → List FunId
    | [] => acc.reverse
    | g :: gs =>
        if (seen.get? g).isSome then dedup seen acc gs
        else dedup (seen.insert g ()) (g :: acc) gs
  dedup {} [] raw

/-- Direct callee `FunId`s occurring in an `Xv.Func`'s `.call` instructions. -/
def xvCallCallees (f : Xv.Func VReg) : List FunId :=
  f.blocks.toList.flatMap fun b =>
    b.body.toList.filterMap fun
      | .call g _ _ => some g
      | _ => none

/-! ## Position-independent shallow content key (`FuncKey`) & structural fingerprint -/

/-- Position-independent shallow content key for one function's back-half check:
captures only the function's LIR code, its allocation and frame-layout
certificates, `allowRbp`, and the declared clobber sets of its LIR callees. -/
structure FuncKey where
  func : Lir.Func
  alloc : Option Xv.Alloc.Output
  frame : Option Xv.Stacking.FrameLayout
  allowRbp : Bool
  calleeClobbers : List (FunId × List X86.GPR)
  deriving DecidableEq, Repr, Inhabited

/-- Reconstruct a local `Xv.Xl.Env` from a `FuncKey`. -/
def FuncKey.localEnv (k : FuncKey) : Xv.Xl.Env :=
  { clobbers := fun g =>
      match k.calleeClobbers.find? (fun p => p.1 == g) with
      | some (_, rs) => rs
      | none => X86.SysV.callerSaved.toList
    allowRbp := k.allowRbp }

/-- Build the shallow content key for function `f` under environment `env` and
per-function certificate slices `o?` and `fl?`. -/
def FuncKey.of (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) : FuncKey :=
  { func := f
    alloc := o?
    frame := fl?
    allowRbp := env.allowRbp
    calleeClobbers := (lirCallCallees f).map fun g => (g, env.clobbers g) }

section Fingerprint

private def fnvOffset : UInt64 := 14695981039346656037
private def fnvPrime : UInt64 := 1099511628211

private def mix64 (h v : UInt64) : UInt64 := (h ^^^ v) * fnvPrime

private def mixNat (h : UInt64) (n : Nat) : UInt64 := mix64 h (UInt64.ofNat n)

private def mixBool (h : UInt64) (b : Bool) : UInt64 := mix64 h (if b then 1 else 0)

private def mixInt (h : UInt64) (i : Int) : UInt64 :=
  match i with
  | .ofNat n => mixNat (mix64 h 0) n
  | .negSucc n => mixNat (mix64 h 1) n

private def mixStr (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun acc b => mix64 acc b.toUInt64) (mixNat h s.utf8ByteSize)

private def mixList {α : Type} (f : UInt64 → α → UInt64) (h : UInt64) (xs : List α) : UInt64 :=
  xs.foldl f (mixNat h xs.length)

private def mixOption {α : Type} (f : UInt64 → α → UInt64) (h : UInt64) : Option α → UInt64
  | none => mix64 h 0
  | some a => f (mix64 h 1) a

private def mixWidth (h : UInt64) : Lir.Width → UInt64
  | .w8 => mix64 h 1
  | .w16 => mix64 h 2
  | .w32 => mix64 h 3
  | .w64 => mix64 h 4

private def mixExt (h : UInt64) : Lir.Ext → UInt64
  | .zero => mix64 h 1
  | .sign => mix64 h 2

private def mixScale (h : UInt64) : X86.Scale → UInt64
  | .one => mix64 h 1
  | .two => mix64 h 2
  | .four => mix64 h 4
  | .eight => mix64 h 8

private def mixBase (h : UInt64) : Lir.Base → UInt64
  | .v x => mixNat (mix64 h 1) x
  | .ctx => mix64 h 2

private def mixAddr (h : UInt64) (a : Lir.Addr) : UInt64 :=
  let h := mixOption mixBase h a.base
  let h := mixOption (fun h (x, s) => mixScale (mixNat h x) s) h a.index
  mixInt h a.disp

private def mixArg (h : UInt64) : Lir.Arg → UInt64
  | .v x => mixNat (mix64 h 1) x
  | .imm w => mix64 (mix64 h 2) w

private def mixCond (h : UInt64) : Lir.Cond → UInt64
  | .eq => mix64 h 1 | .ne => mix64 h 2
  | .ult => mix64 h 3 | .ule => mix64 h 4 | .ugt => mix64 h 5 | .uge => mix64 h 6
  | .slt => mix64 h 7 | .sle => mix64 h 8 | .sgt => mix64 h 9 | .sge => mix64 h 10
  | .tz => mix64 h 11 | .tnz => mix64 h 12

private def mixBinOp (h : UInt64) : Lir.BinOp → UInt64
  | .add => mix64 h 1 | .sub => mix64 h 2 | .and => mix64 h 3 | .or => mix64 h 4
  | .xor => mix64 h 5 | .mul => mix64 h 6 | .shl => mix64 h 7 | .shr => mix64 h 8
  | .sar => mix64 h 9 | .rol => mix64 h 10 | .ror => mix64 h 11
  | .udiv => mix64 h 12 | .urem => mix64 h 13

private def mixOvf (h : UInt64) : Lir.Ovf → UInt64
  | .addC => mix64 h 1 | .subB => mix64 h 2 | .mulOvf => mix64 h 3

private def mixLimbOp (h : UInt64) : Lir.LimbOp → UInt64
  | .mulWide64 a b => mixArg (mixArg (mix64 h 1) a) b
  | .divWide64 hi lo d => mixArg (mixArg (mixArg (mix64 h 2) hi) lo) d
  | .addCarry64 a b c => mixArg (mixArg (mixArg (mix64 h 3) a) b) c
  | .subBorrow64 a b c => mixArg (mixArg (mixArg (mix64 h 4) a) b) c
  | .mulAddCarry64 a b acc c => mixArg (mixArg (mixArg (mixArg (mix64 h 5) a) b) acc) c

private def mixRhs (h : UInt64) : Lir.Rhs → UInt64
  | .arg a => mixArg (mix64 h 1) a
  | .bin o w a b => mixArg (mixArg (mixWidth (mixBinOp (mix64 h 2) o) w) a) b
  | .load w e m => mixAddr (mixExt (mixWidth (mix64 h 3) w) e) m
  | .addr m => mixAddr (mix64 h 4) m
  | .select c w a b t f =>
      mixArg (mixArg (mixArg (mixArg (mixWidth (mixCond (mix64 h 5) c) w) a) b) t) f
  | .test c w a b => mixArg (mixArg (mixWidth (mixCond (mix64 h 6) c) w) a) b
  | .bsr64 a => mixArg (mix64 h 7) a

private def mixStmt (h : UInt64) : Lir.Stmt → UInt64
  | .assign x r => mixRhs (mixNat (mix64 h 1) x) r
  | .limb r1 r2 op => mixLimbOp (mixNat (mixNat (mix64 h 2) r1) r2) op
  | .store w m a => mixArg (mixAddr (mixWidth (mix64 h 3) w) m) a
  | .call rs f as => mixList mixArg (mixNat (mixList mixNat (mix64 h 4) rs) f) as

private def mixEdge (h : UInt64) (e : Lir.Edge) : UInt64 :=
  mixList mixArg (mixNat h e.target) e.args

private def mixResource (h : UInt64) : Sem.Resource → UInt64
  | .heap => mix64 h 1 | .stack => mix64 h 2 | .natOverflow => mix64 h 3

private def mixTerm (h : UInt64) : Lir.Term → UInt64
  | .jump e => mixEdge (mix64 h 1) e
  | .br c w a b t f =>
      mixEdge (mixEdge (mixArg (mixArg (mixWidth (mixCond (mix64 h 2) c) w) a) b) t) f
  | .brOvf o x a b ok ovf =>
      mixEdge (mixEdge (mixArg (mixArg (mixNat (mixOvf (mix64 h 3) o) x) a) b) ok) ovf
  | .ret as => mixList mixArg (mix64 h 4) as
  | .tail f as => mixList mixArg (mixNat (mix64 h 5) f) as
  | .fail r => mixResource (mix64 h 6) r
  | .trap => mix64 h 7

private def mixBlock (h : UInt64) (b : Lir.Block) : UInt64 :=
  let h := mixList mixNat h b.params
  let h := mixList mixStmt h b.body.toList
  let h := mixTerm h b.term
  mixBool h b.cold

private def mixConv (h : UInt64) : Lir.Conv → UInt64
  | .internal => mix64 h 1
  | .sysvExport sym => mixStr (mix64 h 2) sym

private def mixLirFunc (h : UInt64) (f : Lir.Func) : UInt64 :=
  let h := mixStr h f.name
  let h := mixList mixNat h f.params
  let h := mixNat h f.results
  let h := mixList mixBlock h f.blocks.toList
  mixConv h f.conv

private def gprTag : X86.GPR → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private def mixGPR (h : UInt64) (r : X86.GPR) : UInt64 :=
  mixNat h (gprTag r)

private def mixLoc (h : UInt64) : Xv.Loc → UInt64
  | .reg r => mixGPR (mix64 h 1) r
  | .slot i => mixNat (mix64 h 2) i
  | .inArg i => mixNat (mix64 h 3) i
  | .outArg i => mixNat (mix64 h 4) i

private def mixEdit (h : UInt64) : Xv.Alloc.Edit → UInt64
  | .move dst src => mixLoc (mixLoc (mix64 h 1) dst) src

private def mixBlockOut (h : UInt64) (bo : Xv.Alloc.BlockOut) : UInt64 :=
  let h := mixList (mixList mixLoc) h bo.locs
  let h := mixList mixLoc h bo.termLocs
  let h := mixList (fun h (i, e) => mixEdit (mixNat h i) e) h bo.edits
  mixList (fun h (l, vs) => mixList mixNat (mixLoc h l) vs) h bo.cert

private def mixAllocOutput (h : UInt64) (o : Xv.Alloc.Output) : UInt64 :=
  mixNat (mixList mixBlockOut h o.blocks) o.numSlots

private def mixFrameLayout (h : UInt64) (fl : Xv.Stacking.FrameLayout) : UInt64 :=
  let h := mixNat h fl.size
  let h := mixList mixNat h fl.slotOff
  let h := mixList (fun h (r, off) => mixNat (mixGPR h r) off) h fl.saveOff
  mixNat h fl.outArgs

/-- Pure 64-bit structural fingerprint of a `FuncKey` (used strictly for
TreeMap bucket selection; never trusted for equality). -/
def FuncKey.fingerprint (k : FuncKey) : UInt64 :=
  let h := mixLirFunc fnvOffset k.func
  let h := mixOption mixAllocOutput h k.alloc
  let h := mixOption mixFrameLayout h k.frame
  let h := mixBool h k.allowRbp
  mixList (fun h (g, rs) => mixList mixGPR (mixNat h g) rs) h k.calleeClobbers

end Fingerprint

/-! ## Independent per-function check unit (`checkFuncUnit`) -/

/-- Pre-checked per-function back-half artifact: selected Xv function,
validated and applied Xl function, precomputed stacking facts, local frame
layout check result, and `rbp`-usage flag. -/
structure CheckedFuncUnit where
  xv : Xv.Func VReg
  xl : Xv.Func Xv.Loc
  facts : Xv.Stacking.Facts
  frameOk : Option Bool
  usesRbp : Bool
  deriving Repr, Inhabited

/-- Complete per-function outcome of the split back-half unit check
(normalized to `fn = 0`, independent of position in the program). -/
inductive FuncUnitResult where
  | selectErr (e : Xv.Select.Error)
  | allocMissing (xv : Xv.Func VReg)
  | validateErr (xv : Xv.Func VReg) (e : Xv.Validate.Err)
  | applyErr (xv : Xv.Func VReg) (msg : String)
  | ok (unit : CheckedFuncUnit)
  deriving Repr, Inhabited

/-- Select and optimize a single `Lir.Func` at normalized `fn = 0` with
statistics off (`stats = false`). -/
def selectOne0 (f : Lir.Func) : Except Xv.Select.Error (Xv.Func VReg) :=
  match (Xv.Select.selectFunc false 0 f).run {} with
  | .error e => .error e
  | .ok (xf, _) => .ok (Xv.Select.Vec16.optFunc xf)

/-- Core per-function back-half check under an explicit `Xv.Xl.Env`,
normalized to `fn = 0`. -/
def evalFuncCore (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    FuncUnitResult :=
  match selectOne0 f with
  | .error e => .selectErr e
  | .ok xv =>
      match o? with
      | none => .allocMissing xv
      | some o =>
          match Xv.Validate.func env 0 xv o with
          | .error e => .validateErr xv e
          | .ok () =>
              match Xv.Alloc.apply xv o with
              | .error msg => .applyErr xv msg
              | .ok xl =>
                  let facts := xl.facts
                  let frameOk := fl?.map (·.check facts)
                  let usesRbp := Xv.Stacking.usesRbp xl
                  .ok { xv, xl, facts, frameOk, usesRbp }

/-- Pure per-function check evaluated solely from the shallow content key `k`. -/
def evalFuncKey (k : FuncKey) : FuncUnitResult :=
  evalFuncCore k.localEnv k.func k.alloc k.frame

/-- Whether `k.localEnv` agrees with `env` on every callee in `xv`. -/
def clobbersAgreeXv (env : Xv.Xl.Env) (k : FuncKey) (xv : Xv.Func VReg) : Bool :=
  (xvCallCallees xv).all fun g => k.localEnv.clobbers g == env.clobbers g

/-- Reconcile a `FuncUnitResult` computed under `k.localEnv` with `env`.
When `clobbersAgreeXv` holds (always true on selected LIR functions), returns
`res` directly with zero recomputation; otherwise falls back to `evalFuncCore`. -/
def reconcileEnv (env : Xv.Xl.Env) (k : FuncKey) (res : FuncUnitResult) : FuncUnitResult :=
  match res with
  | .selectErr e => .selectErr e
  | .allocMissing xv => .allocMissing xv
  | .validateErr xv _ =>
      if clobbersAgreeXv env k xv then res
      else evalFuncCore env k.func k.alloc k.frame
  | .applyErr xv _ =>
      if clobbersAgreeXv env k xv then res
      else evalFuncCore env k.func k.alloc k.frame
  | .ok u =>
      if clobbersAgreeXv env k u.xv then res
      else evalFuncCore env k.func k.alloc k.frame

/-- Independent, position-independent per-function back-half check unit
(unmemoized). -/
def checkFuncUnit (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    FuncUnitResult :=
  let k := FuncKey.of env f o? fl?
  reconcileEnv env k (evalFuncKey k)

/-! ## Pure per-function content-addressed shallow-key cache (`FuncMemo`) -/

/-- Pure content-addressed shallow-key cache for per-function back-half checks.
Indexed by 64-bit structural fingerprint (`UInt64.toNat`) in a persistent
`Std.TreeMap`, with exact `DecidableEq` verification on every lookup. -/
structure FuncMemo where
  buckets : Std.TreeMap Nat (List (FuncKey × FuncUnitResult)) compare := {}
  hits : Nat := 0
  misses : Nat := 0

/-- Empty cache. -/
def FuncMemo.empty : FuncMemo := {}

/-- Look up a shallow key `k` in `m`, verifying exact `DecidableEq` equality. -/
def FuncMemo.lookup (m : FuncMemo) (k : FuncKey) : Option FuncUnitResult :=
  match m.buckets.get? k.fingerprint.toNat with
  | none => none
  | some entries => (entries.find? fun p => decide (p.1 = k)).map Prod.snd

/-- Insert `(k, v)` into `m`, replacing any existing entry with key `k`. -/
def FuncMemo.insert (m : FuncMemo) (k : FuncKey) (v : FuncUnitResult) : FuncMemo :=
  let fp := k.fingerprint.toNat
  let prev := (m.buckets.get? fp).getD []
  let next := (k, v) :: prev.filter fun p => !decide (p.1 = k)
  { m with buckets := m.buckets.insert fp next }

/-- Number of cached function entries currently stored in `m`. -/
def FuncMemo.entryCount (m : FuncMemo) : Nat :=
  m.buckets.toList.foldl (fun n (_, es) => n + es.length) 0

/-- Zero the hit/miss counters while retaining all cached entries. -/
def FuncMemo.resetStats (m : FuncMemo) : FuncMemo :=
  { m with hits := 0, misses := 0 }

/-- Memoized independent per-function check unit: returns `(result, updatedMemo)`. -/
def checkFuncUnitMemo (memo : FuncMemo) (env : Xv.Xl.Env) (f : Lir.Func)
    (o? : Option Xv.Alloc.Output) (fl? : Option Xv.Stacking.FrameLayout) :
    FuncUnitResult × FuncMemo :=
  let k := FuncKey.of env f o? fl?
  match memo.lookup k with
  | some cached =>
      (reconcileEnv env k cached, { memo with hits := memo.hits + 1 })
  | none =>
      let res := evalFuncKey k
      let memo' := { memo.insert k res with misses := memo.misses + 1 }
      (reconcileEnv env k res, memo')

/-! ## Per-function slicing and stage-ordered combination -/

/-- Pair each function in `funcs` with its optional allocation and frame layout
slices (truncating or padding with `none` independently for each list). -/
def zipFuncInputs : List Lir.Func → List Xv.Alloc.Output → List Xv.Stacking.FrameLayout →
    List (Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout)
  | [], _, _ => []
  | f :: fs, [], [] => (f, none, none) :: zipFuncInputs fs [] []
  | f :: fs, o :: os, [] => (f, some o, none) :: zipFuncInputs fs os []
  | f :: fs, [], fl :: fls => (f, none, some fl) :: zipFuncInputs fs [] fls
  | f :: fs, o :: os, fl :: fls => (f, some o, some fl) :: zipFuncInputs fs os fls

/-- Run `checkFuncUnit` independently across every function unit (embarrassingly
parallel pure map). -/
def checkAllUnits (env : Xv.Xl.Env)
    (inputs : List (Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout)) :
    List FuncUnitResult :=
  inputs.map fun (f, o?, fl?) => checkFuncUnit env f o? fl?

/-- Run `checkFuncUnitMemo` across every function unit, threading the pure cache. -/
def checkAllUnitsMemo (memo : FuncMemo) (env : Xv.Xl.Env) :
    List (Lir.Func × Option Xv.Alloc.Output × Option Xv.Stacking.FrameLayout) →
    List FuncUnitResult × FuncMemo
  | [] => ([], memo)
  | (f, o?, fl?) :: rest =>
      let (r, memo1) := checkFuncUnitMemo memo env f o? fl?
      let (rs, memo2) := checkAllUnitsMemo memo1 env rest
      (r :: rs, memo2)

/-- Phase 1 (Select): collect selected Xv functions, failing at the first
`.selectErr` with its exact function index `i`. -/
def extractSelect : List FuncUnitResult → Nat → Except Xv.Select.Error (List (Xv.Func VReg))
  | [], _ => .ok []
  | .selectErr e :: _, i => .error { e with fn := i }
  | .allocMissing xv :: rest, i => (xv :: ·) <$> extractSelect rest (i + 1)
  | .validateErr xv _ :: rest, i => (xv :: ·) <$> extractSelect rest (i + 1)
  | .applyErr xv _ :: rest, i => (xv :: ·) <$> extractSelect rest (i + 1)
  | .ok u :: rest, i => (u.xv :: ·) <$> extractSelect rest (i + 1)

/-- Phase 2 (Validate): verify allocation validation outcomes in function order,
including exact length-mismatch error reporting matching `Xv.Validate.program`. -/
def checkValidateUnits : List FuncUnitResult → Nat → Nat → Except Xv.Validate.Err Unit
  | [], allocLen, i =>
      if allocLen > i then .error { fn := i, code := .shape } else .ok ()
  | .allocMissing _ :: _, _, i => .error { fn := i, code := .shape }
  | .validateErr _ e :: _, _, i => .error { e with fn := i }
  | _ :: rest, allocLen, i => checkValidateUnits rest allocLen (i + 1)

/-- Phase 3 (Apply): collect applied per-function `CheckedFuncUnit`s, failing
at the first `.applyErr` with the exact error string of `Xv.Alloc.applyProgram`. -/
def extractApply : List FuncUnitResult → Nat → Except String (List CheckedFuncUnit)
  | [], _ => .ok []
  | .ok u :: rest, i => (u :: ·) <$> extractApply rest (i + 1)
  | .applyErr _ msg :: _, i => .error s!"function {i}: {msg}"
  | _ :: _, _ => .error "the allocation's function count differs from the program's"

/-- Phase 4 (Stacking): perform whole-program stacking reusing the per-function
precomputed `facts`, `frameOk`, and `usesRbp` from `CheckedFuncUnit`. -/
def stackingFromUnits (xl : Xv.LProgram) (units : List CheckedFuncUnit)
    (layouts : List Xv.Stacking.FrameLayout)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env) :
    Except Xv.Stacking.Error Xv.Stacking.Stacked := do
  unless layouts.length == units.length do throw (.layouts units.length layouts.length)
  let checkedFns : List (Xv.Func Xv.Loc × FunId × Xv.Stacking.FrameLayout × Xv.Stacking.Facts) :=
    (units.zipIdx.zip layouts).map fun ((u, fn), l) => (u.xl, fn, l, u.facts)
  match units.zipIdx.find? (fun (u, _) => u.frameOk == some false) with
  | some (_, fn) => throw (.layout fn)
  | none => pure ()
  match checkedFns.find? (fun (f, fn, l, a) => !(Xv.Stacking.extraChanges xl env f fn l a).isEmpty) with
  | some (f, fn, l, a) => throw (.clobbers fn (Xv.Stacking.extraChanges xl env f fn l a))
  | none => pure ()
  match checkedFns.find? (fun (f, _, _, _) => !Xv.Stacking.aritiesOk xl f) with
  | some (_, fn, _, _) => throw (.arity fn)
  | none => pure ()
  if !env.allowRbp then
    match units.zipIdx.find? (fun (u, _) => u.usesRbp) with
    | some (_, fn) => throw (.func fn "reserved register IxCC.X86.GPR.rbp")
    | none => pure ()
  let exports := Xv.Stacking.exportsOf reps checkedFns
  let (wrappers, next) := Xv.Stacking.placeExports exports
  let (placed, total) := Xv.Stacking.placeFuncs checkedFns next
  unless total < 2 ^ 32 do throw (.tooLarge total)
  let entries := Xv.Stacking.entriesOf placed
  let wrapperCode ← (wrappers.zip exports).mapM fun (w, (_, _, _, f)) =>
    Xv.Stacking.wrapperOf entries w f
  let funcCode ← placed.mapM fun pl =>
    (Xv.Stacking.emitFunc entries 0 pl.func pl.layout pl.facts pl.start).mapError (.func pl.fn)
  let some main := wrappers.find? (·.fn == xl.main) | throw .noEntry
  let program : X86.Program :=
    { blocks := (Xv.Stacking.exitGroup 0 ++ wrapperCode.flatten ++ funcCode.flatten).toArray
      entry := UInt32.ofNat main.start }
  unless program.wellFormedK do throw .malformed
  pure {
    program
    shape := { groups := Xv.Stacking.groupsOf wrappers placed, roots := wrappers.map (·.start) }
    exports := wrappers.map fun w => { fn := w.fn, symbol := w.symbol, block := w.start } }

/-- Combine pre-checked per-function `FuncUnitResult`s through Select, Validate,
Apply, Stacking, Tunnel, and Layout into the laid-out typed x86 program. -/
def combineBackHalf (lir : Lir.Program) (allocLen : Nat)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (onBackendErr : Backend.Error → Err) (units : List FuncUnitResult) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let xvs ← (extractSelect units 0).mapError Err.ofSelect
  let xv : Xv.VProgram := { funcs := xvs.toArray, main := lir.main }
  (checkValidateUnits units allocLen 0).mapError Err.ofValidate
  let checkedUnits ← (extractApply units 0).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let xl : Xv.LProgram := { funcs := (checkedUnits.map (·.xl)).toArray, main := lir.main }
  let stacked ← (stackingFromUnits xl checkedUnits frames reps env).mapError
    (fun e => onBackendErr (.stacking e))
  let tunnelled := X86.Layout.tunnel stacked.program
  let (program, pos) ← (X86.Layout.run tunnelled stacked.shape order).mapError
    (fun why => onBackendErr (.layout why))
  let exports := stacked.exports.map fun e =>
    (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))
  pure (xv, xl, stacked, program, exports)

/-- Run the split per-function back half (unmemoized). -/
def backHalfSplit (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (onBackendErr : Backend.Error → Err) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) :=
  let inputs := zipFuncInputs lir.funcs.toList alloc frames
  let units := checkAllUnits env inputs
  combineBackHalf lir alloc.length frames order reps env onBackendErr units

/-- Run the split per-function back half with pure shallow-key memoization. -/
def backHalfSplitMemo (memo : FuncMemo) (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (onBackendErr : Backend.Error → Err) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) × FuncMemo :=
  let inputs := zipFuncInputs lir.funcs.toList alloc frames
  let (units, memo') := checkAllUnitsMemo memo env inputs
  (combineBackHalf lir alloc.length frames order reps env onBackendErr units, memo')

/-! ## Total `Backend.Error → Err` matching `Recheck.Run` -/

/-- Kernel-clean `Backend.Error → Err` conversion matching `Recheck.Run`'s
private `ofBackendClean`. -/
def ofBackendClean : Backend.Error → Err
  | .select why => { stage := .select, code := "select", message := why }
  | .alloc why => { stage := .alloc, code := "alloc", message := why }
  | .stacking e =>
    let msg := match e with
      | .layouts expected given => s!"stacking: {given} frame layouts for {expected} functions"
      | .layout fn => s!"stacking: the frame layout of function {fn} fails its check"
      | .func fn why => s!"stacking: function {fn}: {why}"
      | .export fn why => s!"stacking: the wrapper of function {fn}: {why}"
      | .noEntry => "stacking: main is not a SysV export"
      | .tooLarge blocks => s!"stacking: program has too many blocks ({blocks})"
      | .clobbers fn _ => s!"stacking: function {fn} clobbers undeclared registers"
      | .malformed => "stacking: emitted typed program is malformed"
      | .arity fn => s!"stacking: arity mismatch in function {fn}"
    { stage := .stacking, code := stackingCode e, message := msg }
  | .layout why => { stage := .layout, code := "layout.order", message := why }
  | .check e =>
    let msg := match e with
      | .malformedControl => "malformedControl"
      | .malformedInstruction => "malformedInstruction"
    { stage := .x86, code := "x86.check", message := msg }
  | .stream e =>
    let msg := match e with
      | .encoder _ => "encoder error"
      | .invalidStream => "invalidStream"
    { stage := .x86, code := "x86.stream", message := msg }
  | .elf e =>
    let msg := match e with
      | .writer _ => "elf writer error"
      | .invalidObject => "invalidObject"
    { stage := .elf, code := "elf.check", message := msg }
  | .symbols s => { stage := .stacking, code := "stacking.symbols", message := s!"two exports share the symbol {s}" }

/-! ## Top-level split & memoized recheck drivers -/

/-- Split twin of `Recheck.backTyped`. The per-function split selects with
`Xv.Select.select`, so a named target (`cfg.isa`) runs `Recheck.backTyped`
itself. -/
def backTypedSplit (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) :=
  match cfg.isa with
  | some _ => Recheck.backTyped cfg l root c
  | none =>
    let bcfg := Recheck.backendConfig cfg l root c
    backHalfSplit l.program c.alloc c.frames c.order bcfg.reps bcfg.env ofBackendClean

/-- Memoized split twin of `Recheck.backTyped` (`Recheck.backTyped` itself, the
memo unchanged, for a named target). -/
def backTypedSplitMemo (memo : FuncMemo) (cfg : Config) (l : Rt.Lowered)
    (root : Ixon.Address) (c : Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) × FuncMemo :=
  match cfg.isa with
  | some _ => (Recheck.backTyped cfg l root c, memo)
  | none =>
    let bcfg := Recheck.backendConfig cfg l root c
    backHalfSplitMemo memo l.program c.alloc c.frames c.order bcfg.reps bcfg.env ofBackendClean

/-- Split twin of `Recheck.runTyped`. -/
def runTypedSplit (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Typed := do
  let f ← runLir cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let (xv, xl, stacked, program, exports) ← backTypedSplit cfg f.lowered root c
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := rootsOf cfg f.src f.cfg f.lowered rows
  pure { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir, own := f.own
         cfg := f.cfg, lowered := f.lowered, xv, xl, stacked, program, exports
         provenance := cfg.provenance.getD (defaultProvenance root), roots }

/-- Memoized split twin of `Recheck.runTyped`. -/
def runTypedSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program) (c : Cert) :
    Except Err Typed × FuncMemo :=
  match runLir cfg P c with
  | .error e => (.error e, memo)
  | .ok f =>
      let root := (f.src.roots.head?.map (·.1)).getD default
      let (res, memo') := backTypedSplitMemo memo cfg f.lowered root c
      match res with
      | .error e => (.error e, memo')
      | .ok (xv, xl, stacked, program, exports) =>
          let rows := (List.range f.src.roots.length).zip
            (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
          let roots := rootsOf cfg f.src f.cfg f.lowered rows
          (.ok { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir
                 own := f.own, cfg := f.cfg, lowered := f.lowered, xv, xl, stacked, program, exports
                 provenance := cfg.provenance.getD (defaultProvenance root), roots }, memo')

/-- **Per-function split back-half rechecker (`runSplit`)**: exact twin of
`Recheck.run` (`runSplit_eq`). -/
def runSplit (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Artifact := do
  let t ← runTypedSplit cfg P c
  checkSymbols t.stacked.exports
  let backend ← (Backend.finish t.xl.main t.stacked t.program t.exports t.provenance).mapError
    ofBackendClean
  pure { src := t.src, checked := t.checked, lam := t.lam, anf := t.anf, fir := t.fir
         own := t.own, cfg := t.cfg, lowered := t.lowered, xv := t.xv, xl := t.xl, backend
         roots := t.roots }

/-- **Memoized per-function split back-half rechecker (`runSplitMemo`)**:
exact twin of `Recheck.run` for any valid `FuncMemo` (`runSplitMemo_eq`). -/
def runSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program) (c : Cert) :
    Except Err Artifact × FuncMemo :=
  let (rt, memo') := runTypedSplitMemo memo cfg P c
  let res : Except Err Artifact := do
    let t ← rt
    checkSymbols t.stacked.exports
    let backend ← (Backend.finish t.xl.main t.stacked t.program t.exports t.provenance).mapError
      ofBackendClean
    pure { src := t.src, checked := t.checked, lam := t.lam, anf := t.anf, fir := t.fir
           own := t.own, cfg := t.cfg, lowered := t.lowered, xv := t.xv, xl := t.xl, backend
           roots := t.roots }
  (res, memo')

/-! ## Split & memoized drivers for `--opt` (`OptReplay`) and plain-RC (`RcReplay`) -/

/-- Split twin of `Recheck.OptReplay.runOpt` (`runOpt` itself for a named target, whose
selection the per-function split does not run). -/
def runOptSplit (cfg : Config) (P : Src.Program) (cert : OptReplay.OptReplayCert) :
    Except Err OptReplay.OptArtifact :=
  match cfg.isa with
  | some _ => OptReplay.runOpt cfg P cert
  | none => do
    let f ← Recheck.runLir cfg P cert.base
    let structLir := OptReplay.gatedOpt cfg f.cfg f.lowered.program
    let optLir ← OptReplay.checkOptCert structLir cert.optLir cert.optPlan
    let (compactLir, gcMap) := Lir.Gc.compactExports optLir
    let bcfg := OptReplay.optCompactBackendConfig cfg f cert.base gcMap
    let (xv, xl, stacked, program, exports) ←
      backHalfSplit compactLir cert.base.alloc cert.base.frames cert.base.order bcfg.reps bcfg.env
        Err.ofBackend
    Recheck.checkSymbols stacked.exports
    let backend ← (Backend.finish xl.main stacked program exports
      (OptReplay.optProvenance cfg f)).mapError Err.ofBackend
    let rows := (List.range f.src.roots.length).zip
      (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
    let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
    pure { front := f, optLir, xv, xl, backend, roots }

/-- Memoized split twin of `Recheck.OptReplay.runOpt` (`runOpt` itself for a named target). -/
def runOptSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program)
    (cert : OptReplay.OptReplayCert) : Except Err OptReplay.OptArtifact × FuncMemo :=
  match cfg.isa with
  | some _ => (OptReplay.runOpt cfg P cert, memo)
  | none =>
    match Recheck.runLir cfg P cert.base with
    | .error e => (.error e, memo)
    | .ok f =>
        let structLir := OptReplay.gatedOpt cfg f.cfg f.lowered.program
        match OptReplay.checkOptCert structLir cert.optLir cert.optPlan with
        | .error e => (.error e, memo)
        | .ok optLir =>
            let (compactLir, gcMap) := Lir.Gc.compactExports optLir
            let bcfg := OptReplay.optCompactBackendConfig cfg f cert.base gcMap
            let (res, memo') :=
              backHalfSplitMemo memo compactLir cert.base.alloc cert.base.frames cert.base.order
                bcfg.reps bcfg.env Err.ofBackend
            let out : Except Err OptReplay.OptArtifact := do
              let (xv, xl, stacked, program, exports) ← res
              Recheck.checkSymbols stacked.exports
              let backend ← (Backend.finish xl.main stacked program exports
                (OptReplay.optProvenance cfg f)).mapError Err.ofBackend
              let rows := (List.range f.src.roots.length).zip
                (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
              let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
              pure { front := f, optLir, xv, xl, backend, roots }
            (out, memo')

/-- Split twin of `Recheck.OptReplay.runOptRc` (`runOptRc` itself for a named target). -/
def runOptRcSplit (cfg : Config) (P : Src.Program) (cert : OptReplay.RcOptReplayCert) :
    Except Err OptReplay.RcOptArtifact :=
  match cfg.isa with
  | some _ => OptReplay.runOptRc cfg P cert
  | none => do
    let f ← RcReplay.runFrontUnified cfg P cert.rc
    let structLir := OptReplay.gatedOpt cfg f.cfg.base f.lowered.program
    let optLir ← OptReplay.checkOptCert structLir cert.optLir cert.optPlan
    let (compactLir, gcMap) := Lir.Gc.compactExports optLir
    let bcfg := OptReplay.rcOptCompactBackendConfig cfg f cert.rc.base gcMap
    let (xv, xl, stacked, program, exports) ←
      backHalfSplit compactLir cert.rc.base.alloc cert.rc.base.frames cert.rc.base.order
        bcfg.reps bcfg.env Err.ofBackend
    Recheck.checkSymbols stacked.exports
    let backend ← (Backend.finish xl.main stacked program exports
      (OptReplay.rcOptProvenance cfg f)).mapError Err.ofBackend
    let rows := (List.range f.src.roots.length).zip
      (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
    let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
    pure { front := f, optLir, xv, xl, backend, roots }

/-- Memoized split twin of `Recheck.OptReplay.runOptRc` (`runOptRc` itself for a named
target). -/
def runOptRcSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program)
    (cert : OptReplay.RcOptReplayCert) : Except Err OptReplay.RcOptArtifact × FuncMemo :=
  match cfg.isa with
  | some _ => (OptReplay.runOptRc cfg P cert, memo)
  | none =>
    match RcReplay.runFrontUnified cfg P cert.rc with
    | .error e => (.error e, memo)
    | .ok f =>
        let structLir := OptReplay.gatedOpt cfg f.cfg.base f.lowered.program
        match OptReplay.checkOptCert structLir cert.optLir cert.optPlan with
        | .error e => (.error e, memo)
        | .ok optLir =>
            let (compactLir, gcMap) := Lir.Gc.compactExports optLir
            let bcfg := OptReplay.rcOptCompactBackendConfig cfg f cert.rc.base gcMap
            let (res, memo') :=
              backHalfSplitMemo memo compactLir cert.rc.base.alloc cert.rc.base.frames cert.rc.base.order
                bcfg.reps bcfg.env Err.ofBackend
            let out : Except Err OptReplay.RcOptArtifact := do
              let (xv, xl, stacked, program, exports) ← res
              Recheck.checkSymbols stacked.exports
              let backend ← (Backend.finish xl.main stacked program exports
                (OptReplay.rcOptProvenance cfg f)).mapError Err.ofBackend
              let rows := (List.range f.src.roots.length).zip
                (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
              let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
              pure { front := f, optLir, xv, xl, backend, roots }
            (out, memo')

/-- Split twin of `Recheck.RcReplay.run`. -/
def runRcSplit (cfg : Config) (P : Src.Program) (c : RcReplay.Cert) :
    Except Err RcReplay.Artifact := do
  let f ← RcReplay.runFront cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let rcEnv := f.env (Recheck.replayEnv cfg c.base)
  let (_, xl, stacked, program, exports) ←
    backHalfSplit f.lowered.program c.base.alloc c.base.frames c.base.order f.reps rcEnv
      Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

/-- Memoized split twin of `Recheck.RcReplay.run`. -/
def runRcSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program) (c : RcReplay.Cert) :
    Except Err RcReplay.Artifact × FuncMemo :=
  match RcReplay.runFront cfg P c with
  | .error e => (.error e, memo)
  | .ok f =>
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg := { cfg with provenance := some provenance }
      let rcEnv := f.env (Recheck.replayEnv cfg c.base)
      let (res, memo') :=
        backHalfSplitMemo memo f.lowered.program c.base.alloc c.base.frames c.base.order
          f.reps rcEnv Err.ofBackend
      let out : Except Err RcReplay.Artifact := do
        let (_, xl, stacked, program, exports) ← res
        Recheck.checkSymbols stacked.exports
        let backend ← (Backend.finish xl.main stacked program exports provenance).mapError
          Err.ofBackend
        let rows := (List.range f.src.roots.length).zip
          (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
        return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }
      (out, memo')

/-- Split twin of `Recheck.RcReplay.runUnified`. -/
def runRcUnifiedSplit (cfg : Config) (P : Src.Program) (c : RcReplay.Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err RcReplay.Artifact := do
  let f ← RcReplay.runFrontUnified cfg P c ll
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let rcEnv := f.envUnified (Recheck.replayEnv cfg c.base)
  let (_, xl, stacked, program, exports) ←
    backHalfSplit f.lowered.program c.base.alloc c.base.frames c.base.order f.reps rcEnv
      Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

/-- Memoized split twin of `Recheck.RcReplay.runUnified`. -/
def runRcUnifiedSplitMemo (memo : FuncMemo) (cfg : Config) (P : Src.Program) (c : RcReplay.Cert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err RcReplay.Artifact × FuncMemo :=
  match RcReplay.runFrontUnified cfg P c ll with
  | .error e => (.error e, memo)
  | .ok f =>
      let root := (f.src.roots.head?.map (·.1)).getD default
      let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
      let cfg := { cfg with provenance := some provenance }
      let rcEnv := f.envUnified (Recheck.replayEnv cfg c.base)
      let (res, memo') :=
        backHalfSplitMemo memo f.lowered.program c.base.alloc c.base.frames c.base.order
          f.reps rcEnv Err.ofBackend
      let out : Except Err RcReplay.Artifact := do
        let (_, xl, stacked, program, exports) ← res
        Recheck.checkSymbols stacked.exports
        let backend ← (Backend.finish xl.main stacked program exports provenance).mapError
          Err.ofBackend
        let rows := (List.range f.src.roots.length).zip
          (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
        return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }
      (out, memo')

end IxCC.Recheck.Split
