import IxCCAiur.Mutable.Runtime
import IxCC.Own.Plain.Program
import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Live
import Aiur.Mutable.Typecheck
import Aiur.Mutable.Eval

set_option autoImplicit false

/-! # Perceus/FBIP `IxCC.Own.Plain → Aiur.Mutable` Lowering (`IxCCAiur.Mutable.Lower`)

Lowers a certified Perceus/FBIP ownership program (`IxCC.Own.Plain.Program`) into a
Mutable Aiur program (`Aiur.Mutable.MutProgram Nat`) with:
- **100% mutable heap pointers (`MutPtr`)** — zero immutable `.store` or `.load` operations
  (`lowerOwnPlain_noImmutablePtrs`);
- **Zero memoization** — every user, join-point, entry, and runtime function is mutable
  (`isMutable = true`), and every arithmetic primitive helper is pure `no_memoize`
  (`noMemoize = true`), so every function uses the append-only push log
  (`lowerOwnPlain_allPushLog`);
- **In-place Perceus FBIP `reset`/`reuse`** — static-unique `reset`/`reuse` verifies
  `rc == 1`, writes the placeholder reset shell before dropping dead fields, and reuses the
  cell in place with zero free-list/alloc traffic; dynamic `reset`/`reuse` falls back to
  intrusive free-list recycling (`rt_alloc_cell`) and drops/retains fields exactly per
  `IxCC.Own.Plain.Semantics` and `HeapModel.PhysState`;
- **Join-point lambda lifting** — `.jp` bodies are lifted to top-level `mut fn j<fid>_<uid>`
  taking `(fl, captured..., params...)` with empty reuse slots (matching `Own.Plain.eval`);
- **Fail-closed Perceus pipeline** (`compileFirToMutable`) — runs `Own.Plain.Live.liveMapDeep`,
  enforces `Own.Plain.checkOwnedAuto`, and lowers via `lowerOwnPlain`
  (`compileFirToMutable_checked`).
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCC.Fir (Var FunId JoinId Arg Rhs)
open IxCC.Key (CtorKey)

/-! ## Primitive Dispatch -/

/-- Supported `Nat` primitives mapped to `(helperName, arity, isBoolResult)`. -/
def primInfo : IxCC.Lam.Prim → Except String (String × Nat × Bool)
  | .natAdd => pure ("p_add", 2, false)
  | .natSub => pure ("p_sub", 2, false)
  | .natMul => pure ("p_mul", 2, false)
  | .natPred => pure ("p_pred", 1, false)
  | .natDiv => pure ("p_div", 2, false)
  | .natMod => pure ("p_mod", 2, false)
  | .natBeq => pure ("p_beq", 2, true)
  | .natBle => pure ("p_ble", 2, true)
  | .natBlt => pure ("p_blt", 2, true)
  | p => throw s!"primitive {p.name}: not supported"

/-! ## Lowering Context, Variable Maps, and Join-Point Lifting State -/

structure Cx where
  F : IxCC.Fir.Program

def Cx.ctorEntry? (cx : Cx) (k : CtorKey) : Option (Nat × IxCC.Lam.CtorInfo) :=
  IxCCAiur.Mutable.ctorEntry? cx.F.ctors k

/-- Constructor table indices `(trueIdx, falseIdx)` for pinned nullary `Bool` constructors. -/
def Cx.boolIndices (cx : Cx) : Option (Nat × Nat) := do
  let tt ← cx.F.known.boolTrue
  let ff ← cx.F.known.boolFalse
  let (it, et) ← cx.ctorEntry? tt
  let (if_, ef) ← cx.ctorEntry? ff
  if et.arity == 0 && ef.arity == 0 then some (it, if_) else none

/-- Map from Fir variables to fresh Mutable Aiur local names `l<n>`. -/
abbrev VarMap := List (Var × String)

/-- Descriptor of a lifted join point in lexical scope. -/
structure JEntryL where
  id : JoinId
  fnName : String
  capNames : List String
  paramCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All Aiur local names currently live (in `vm` or captured by enclosing join points). -/
def liveNames (vm : VarMap) (jenv : List JEntryL) : List String :=
  (vm.map Prod.snd ++ jenv.flatMap (·.capNames)).eraseDups

/-- Extend `vm` with parameters pairwise left-to-right (matching `Own.bindAll`). -/
def bindVm (vm : VarMap) : List Var → List String → VarMap
  | x :: xs, nm :: nms => bindVm ((x, nm) :: vm) xs nms
  | _, _ => vm

/-- Lowering state within a single function. -/
structure LowerState where
  nextLocal : Nat := 0
  nextJp : Nat := 0
  lifted : List (MutFunction Nat) := []

abbrev LowerM := StateT LowerState (Except String)

def liftExcept {α : Type} (r : Except String α) : LowerM α := fun st =>
  match r with
  | .ok a => .ok (a, st)
  | .error e => .error e

def freshLocal : LowerM String := fun st =>
  .ok (localName st.nextLocal, { st with nextLocal := st.nextLocal + 1 })

def freshLocals : Nat → LowerM (List String)
  | 0 => pure []
  | n + 1 => do
    let h ← freshLocal
    let t ← freshLocals n
    return h :: t

def freshJp : LowerM Nat := fun st =>
  .ok (st.nextJp, { st with nextJp := st.nextJp + 1 })

def emitLifted (f : MutFunction Nat) : LowerM Unit := fun st =>
  .ok ((), { st with lifted := st.lifted ++ [f] })

/-! ## Lowering Arguments, Projections, Primitives, RHS, Reset/Reuse, and Case -/

def argE (vm : VarMap) : Arg → Except String (MutExpr Nat)
  | .var x =>
    match vm.lookup x with
    | some nx => pure (varE nx)
    | none => throw s!"unbound variable {x}"
  | .lit (.nat n) =>
    if n < natLimit then pure (valNE (litE n))
    else throw s!"literal {n} >= 2^31"
  | .lit (.str _) => throw "string literals are not supported in Mutable backend"
  | .erased => pure valEE

def argsE (vm : VarMap) (as : List Arg) : Except String (List (MutExpr Nat)) :=
  as.mapM (argE vm)

def projE (cx : Cx) (ny : String) (key : CtorKey) (i : Nat) : MutExpr Nat :=
  let natArm : List (MutPattern Nat × MutExpr Nat) :=
    if cx.F.known.natSucc == some key && i == 0 then
      [(pValN (.bind "_n"),
        .matchValue (varE "_n") [
          (.literal 0, trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard, valNE (.call "p_pred" [varE "_n"]))
        ])]
    else []
  let tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        [(pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyCtor idx pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFree .wildcard, trapValE "proj: freed cell")
          ])]
      else []
    | none => []
  let arms := natArm ++ tableArm
  if arms.isEmpty then trapValE "proj: missing field"
  else .matchValue (varE ny) (arms ++ [(.wildcard, trapValE "proj: invalid value")])

def primE (cx : Cx) (vm : VarMap) (op : IxCC.Lam.Prim) (args : List Arg) :
    Except String (MutExpr Nat) := do
  let (fnName, arity, isBool) ← primInfo op
  unless args.length == arity do
    throw s!"primitive {op.name}: expected {arity} args, got {args.length}"
  let argEs ← argsE vm args
  match arity, isBool, argEs with
  | 1, false, [ae] =>
    return .matchValue ae [
      (pValN (.bind "_a"), valNE (.call fnName [varE "_a"])),
      (.wildcard, trapValE "prim: expected Nat")
    ]
  | 2, false, [ae, be] =>
    return .matchValue (.tuple [ae, be]) [
      (.tuple [pValN (.bind "_a"), pValN (.bind "_b")],
        valNE (.call fnName [varE "_a", varE "_b"])),
      (.wildcard, trapValE "prim: expected Nat pair")
    ]
  | 2, true, [ae, be] =>
    let some (trueIdx, falseIdx) := cx.boolIndices
      | throw s!"primitive {op.name}: Bool pins missing or non-nullary"
    return .matchValue (.tuple [ae, be]) [
      (.tuple [pValN (.bind "_a"), pValN (.bind "_b")],
        .matchValue (.call fnName [varE "_a", varE "_b"]) [
          (.literal 0, valC0E (litE falseIdx)),
          (.literal 1, valC0E (litE trueIdx)),
          (.wildcard, trapValE "prim: invalid boolean result")
        ]),
      (.wildcard, trapValE "prim: expected Nat pair")
    ]
  | _, _, _ => throw s!"primitive {op.name}: internal arity mismatch"

def rhsE (cx : Cx) (vm : VarMap) : Rhs → Except String (MutExpr Nat)
  | .arg a => argE vm a
  | .ctor c as => do
    let some (idx, entry) := cx.ctorEntry? c.key
      | throw "ctor: constructor not in constructor table"
    unless as.length == entry.arity && c.arity == entry.arity do
      throw s!"ctor {bodyCtorName idx}: arity mismatch"
    if c.fieldless then
      return valC0E (litE idx)
    else
      let aes ← argsE vm as
      return .call rtAllocCellName [varE flParamName, bodyCtorE idx aes]
  | .proj y key i => do
    let some ny := vm.lookup y | throw s!"proj: unbound variable {y}"
    return projE cx ny key i
  | .prim op as => primE cx vm op as
  | .call g as => do
    let some fd := cx.F.fun? g | throw s!"call: unknown function {g}"
    unless g < cx.F.size do throw s!"call: function {g} outside program size"
    unless as.length == fd.params.length do throw s!"call: function {g} arity mismatch"
    let aes ← argsE vm as
    return .call (funName g) (varE flParamName :: aes)

/-- Lower `.reset s x ctor fields uniq`, matching `HeapModel.PhysState.resetCell` and
`IxCC.Own.Plain.evalResetMask`:
- When `uniq = true` (static FBIP): verifies `rc == 1` and constructor tag `idx`, writes
  the placeholder reset shell in place, decrements dead fields (`fields[j] == none`), and
  returns `OptCell::Some(p)`.
- When `uniq = false` (dynamic FBIP): matches constructor tag `idx`, traps on `rc == 0`;
  if `rc == 1`, writes the placeholder reset shell, decrements dead fields, and returns
  `OptCell::Some(p)`; if `rc > 1`, increments live fields (`fields[j] == some _`), re-reads
  cell `p`, traps if freed or `rc1 ≤ 1`, decrements `rc1` in place, and returns
  `OptCell::None`. -/
def resetE (cx : Cx) (nx : String) (ctor : IxCC.Fir.CtorInfo)
    (fields : List (Option Var)) (uniq : Bool) : Except String (MutExpr Nat) := do
  let some (idx, entry) := cx.ctorEntry? ctor.key
    | throw "reset: constructor not in constructor table"
  unless entry.arity > 0 && ctor.arity == entry.arity && fields.length == entry.arity do
    throw s!"reset {bodyCtorName idx}: arity mismatch"
  let fNames := fieldPatNames entry.arity
  let shellBody := bodyCtorE idx (List.replicate entry.arity valEE)
  let deadDecs := (fNames.zip fields).filterMap fun (fnm, opt) =>
    if opt.isNone then some (.call rtRcDecName [varE flParamName, varE fnm]) else none
  let liveIncs := (fNames.zip fields).filterMap fun (fnm, opt) =>
    if opt.isSome then some (.call rtRcIncName [varE fnm, litE 1]) else none
  if uniq then
    let onUnique :=
      .matchValue (varE "_body") [
        (pBodyCtor idx (fieldPats entry.arity),
          seqE (.write (varE "_p") (cellLiveE (litE 1) shellBody)) <|
          seqExprs deadDecs (optSomeE (varE "_p"))),
        (.wildcard, trapOptCellE "reset: constructor mismatch")
      ]
    return .matchValue (varE nx) [
      (pValP (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLive (.bind "_rc") (.bind "_body"),
            .matchValue (varE "_rc") [
              (.literal 1, onUnique),
              (.wildcard, trapOptCellE "reset: non-unique cell on static unique reset")
            ]),
          (pCellFree .wildcard, trapOptCellE "reset: freed cell")
        ]),
      (.wildcard, trapOptCellE "reset: non-pointer on static unique reset")
    ]
  else
    let onLive :=
      .matchValue (varE "_body") [
        (pBodyCtor idx (fieldPats entry.arity),
          .matchValue (varE "_rc") [
            (.literal 0, trapOptCellE "reset: zero rc"),
            (.literal 1,
              seqE (.write (varE "_p") (cellLiveE (litE 1) shellBody)) <|
              seqExprs deadDecs (optSomeE (varE "_p"))),
            (.wildcard,
              seqExprs liveIncs <|
              .matchValue (.read (varE "_p")) [
                (pCellLive (.bind "_rc1") (.bind "_body1"),
                  .matchValue (varE "_rc1") [
                    (.literal 0, trapOptCellE "reset: zero rc1"),
                    (.literal 1, trapOptCellE "reset: rc1 dropped to 1"),
                    (.wildcard,
                      seqE (.write (varE "_p")
                        (cellLiveE (subE (varE "_rc1") (litE 1)) (varE "_body1"))) <|
                      optNoneE)
                  ]),
                (pCellFree .wildcard, trapOptCellE "reset: freed cell after inc")
              ])
          ]),
        (.wildcard, trapOptCellE "reset: constructor mismatch")
      ]
    let nonPtrArm :=
      if IxCC.Own.Plain.fieldsMask fields == 0 then optNoneE
      else trapOptCellE "reset: non-pointer with live fields"
    return .matchValue (varE nx) [
      (pValP (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLive (.bind "_rc") (.bind "_body"), onLive),
          (pCellFree .wildcard, trapOptCellE "reset: freed cell")
        ]),
      (.wildcard, nonPtrArm)
    ]

/-- Lower `.reuse x s ctor args uniq`:
- When `uniq = true` (static FBIP): overwrites the cell in `slot_s` directly with 1 write
  and zero allocation / free-list operations.
- When `uniq = false` (dynamic FBIP): overwrites `p` if `OptCell::Some(p)`, otherwise
  allocates via `rt_alloc_cell(fl, body)`. -/
def reuseE (cx : Cx) (vm : VarMap) (s : Nat) (ctor : IxCC.Fir.CtorInfo)
    (args : List Arg) (uniq : Bool) : Except String (MutExpr Nat) := do
  let some (idx, entry) := cx.ctorEntry? ctor.key
    | throw "reuse: constructor not in constructor table"
  unless entry.arity > 0 && ctor.arity == entry.arity && args.length == entry.arity do
    throw s!"reuse {bodyCtorName idx}: arity mismatch"
  let aes ← argsE vm args
  let noneArm :=
    if uniq then trapValE "reuse: empty static unique slot"
    else .call rtAllocCellName [varE flParamName, varE "_body"]
  return letE "_body" (bodyCtorE idx aes) <|
    .matchValue (varE (slotName s)) [
      (pOptSome (.bind "_p"),
        seqE (.write (varE "_p") (cellLiveE (litE 1) (varE "_body"))) <|
        valPE (varE "_p")),
      (pOptNone, noneArm)
    ]

/-- Keep only the first alternative of each constructor key (matching `Own.Plain.evalAlts`). -/
def firstPerKey : List (CtorKey × MutExpr Nat) → List (CtorKey × MutExpr Nat) →
    List (CtorKey × MutExpr Nat)
  | acc, [] => acc.reverse
  | acc, (k, e) :: rest =>
    if acc.any (·.1 == k) then firstPerKey acc rest else firstPerKey ((k, e) :: acc) rest

/-- Fieldless constructor match arms `idx => body` for `Val::C0(tag)`. -/
def c0Arms (cx : Cx) : List (CtorKey × MutExpr Nat) → List (MutPattern Nat × MutExpr Nat)
  | [] => []
  | (k, body) :: rest =>
    let tail := c0Arms cx rest
    match cx.ctorEntry? k with
    | some (idx, entry) =>
      if entry.arity == 0 then (.literal idx, body) :: tail else tail
    | none => tail

/-- Payload constructor match arms `ObjBody::B<idx>(_, ..., _) => body` for `Val::P(p)`. -/
def bodyArms (cx : Cx) : List (CtorKey × MutExpr Nat) → List (MutPattern Nat × MutExpr Nat)
  | [] => []
  | (k, body) :: rest =>
    let tail := bodyArms cx rest
    match cx.ctorEntry? k with
    | some (idx, entry) =>
      if entry.arity > 0 then
        (pBodyCtor idx (List.replicate entry.arity .wildcard), body) :: tail
      else tail
    | none => tail

/-- Lower `.case x alts dflt` dispatching over `Val::N`, `Val::C0`, `Val::P`, and `Val::E`. -/
def caseE (cx : Cx) (nx : String) (alts : List (CtorKey × MutExpr Nat))
    (dflt : Option (MutExpr Nat)) : MutExpr Nat :=
  let firsts := firstPerKey [] alts
  let fallback := dflt.getD (trapValE "case: no matching alternative")
  let pickNat : Option CtorKey → MutExpr Nat
    | some k => ((firsts.find? (·.1 == k)).map Prod.snd).getD fallback
    | none => trapValE "case: unpinned Nat literal"
  .matchValue (varE nx) [
    (pValN (.bind "_n"),
      .matchValue (varE "_n") [
        (.literal 0, pickNat cx.F.known.natZero),
        (.wildcard, pickNat cx.F.known.natSucc)
      ]),
    (pValC0 (.bind "_t"),
      .matchValue (varE "_t") (c0Arms cx firsts ++ [(.wildcard, fallback)])),
    (pValP (.bind "_p"),
      .matchValue (.read (varE "_p")) [
        (pCellLive .wildcard (.bind "_body"),
          .matchValue (varE "_body") (bodyArms cx firsts ++ [(.wildcard, fallback)])),
        (pCellFree .wildcard, trapValE "case: freed cell")
      ]),
    (pValE, trapValE "case: erased value")
  ]

/-! ## Lowering `Own.Plain.Code` -/

mutual

def codeE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List Nat) : IxCC.Own.Plain.Code → LowerM (MutExpr Nat)
  | .act (.inc x n) k => do
    let some nx := vm.lookup x | liftExcept (throw s!"inc: unbound variable {x}")
    unless n < natLimit do liftExcept (throw s!"inc: count {n} >= 2^31")
    let ke ← codeE cx fid vm jenv activeSlots k
    return seqE (.call rtRcIncName [varE nx, litE n]) ke
  | .act (.dec x) k => do
    let some nx := vm.lookup x | liftExcept (throw s!"dec: unbound variable {x}")
    let ke ← codeE cx fid vm jenv activeSlots k
    return seqE (.call rtRcDecName [varE flParamName, varE nx]) ke
  | .bind x r k => do
    let re ← liftExcept (rhsE cx vm r)
    let nx ← freshLocal
    let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots k
    return letE nx re ke
  | .reset s x ctor fields uniq k => do
    let some nx := vm.lookup x | liftExcept (throw s!"reset: unbound variable {x}")
    let re ← liftExcept (resetE cx nx ctor fields uniq)
    let ke ← codeE cx fid vm jenv (s :: activeSlots) k
    return letE (slotName s) re ke
  | .reuse x s ctor args uniq k => do
    unless activeSlots.contains s do
      liftExcept (throw s!"reuse: slot {s} is not active")
    let re ← liftExcept (reuseE cx vm s ctor args uniq)
    let nx ← freshLocal
    let ke ← codeE cx fid ((x, nx) :: vm) jenv (activeSlots.erase s) k
    return letE nx re ke
  | .dropSlot s k => do
    unless activeSlots.contains s do
      liftExcept (throw s!"dropSlot: slot {s} is not active")
    let ke ← codeE cx fid vm jenv (activeSlots.erase s) k
    return seqE (.call rtDropSlotName [varE flParamName, varE (slotName s)]) ke
  | .ensureUnique dst src k => do
    let some nsrc := vm.lookup src | liftExcept (throw s!"ensureUnique: unbound variable {src}")
    let ndst ← freshLocal
    let ke ← codeE cx fid ((dst, ndst) :: vm) jenv activeSlots k
    return letE ndst (.call rtEnsureUniqueName [varE flParamName, varE nsrc]) ke
  | .jp j ps _captured isRec body k => do
    let capNames := liveNames vm jenv
    let uid ← freshJp
    let jpName := jpFunName fid uid
    let paramNames ← freshLocals ps.length
    let ji : JEntryL := ⟨j, jpName, capNames, ps.length⟩
    let bodyVm := bindVm vm ps paramNames
    let bodyJenv := if isRec then ji :: jenv else jenv
    let bodyExpr ← codeE cx fid bodyVm bodyJenv [] body
    emitLifted {
      name := jpName
      params := (flParamName, mutOptCellTy) :: (capNames ++ paramNames).map (·, valTy)
      result := valTy
      body := bodyExpr
      isMutable := true
      noMemoize := false
    }
    codeE cx fid vm (ji :: jenv) activeSlots k
  | .jmp j as => do
    let some ji := jenv.find? (·.id == j) | liftExcept (throw s!"jmp: unbound join point {j}")
    unless as.length == ji.paramCount do
      liftExcept (throw s!"jmp: join point {j} arity mismatch")
    let argExprs ← liftExcept (argsE vm as)
    return .call ji.fnName (varE flParamName :: ji.capNames.map varE ++ argExprs)
  | .case x alts d => do
    let some nx := vm.lookup x | liftExcept (throw s!"case: unbound variable {x}")
    let altExprs ← altsE cx fid vm jenv activeSlots alts
    let dExpr ← optE cx fid vm jenv activeSlots d
    return caseE cx nx altExprs dExpr
  | .ret a => liftExcept (argE vm a)
  | .tcall g as => do
    let some fd := cx.F.fun? g | liftExcept (throw s!"tcall: unknown function {g}")
    unless g < cx.F.size do liftExcept (throw s!"tcall: function {g} outside program size")
    unless as.length == fd.params.length do
      liftExcept (throw s!"tcall: function {g} arity mismatch")
    let argExprs ← liftExcept (argsE vm as)
    return .call (funName g) (varE flParamName :: argExprs)
  | .trap => pure (trapValE "trap")

def altsE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List Nat) : List IxCC.Own.Plain.Alt → LowerM (List (CtorKey × MutExpr Nat))
  | [] => pure []
  | .mk k b :: rest => do
    let be ← codeE cx fid vm jenv activeSlots b
    let re ← altsE cx fid vm jenv activeSlots rest
    return (k, be) :: re

def optE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List Nat) : Option IxCC.Own.Plain.Code → LowerM (Option (MutExpr Nat))
  | none => pure none
  | some c => do return some (← codeE cx fid vm jenv activeSlots c)

end

/-! ## Functions, Entries, Program Assembly, and Full Perceus Pipeline -/

/-- Lower one `Own.Plain` function `fid`, returning `[f<fid>] ++ liftedJoinPointFns`. -/
def funE (cx : Cx) (fid : FunId) (fd : IxCC.Fir.Fun) (body : IxCC.Own.Plain.Code) :
    Except String (List (MutFunction Nat)) := do
  let ((paramNames, bodyExpr), st) ← (do
    let paramNames ← freshLocals fd.params.length
    let vm := bindVm [] (fd.params.map Prod.fst) paramNames
    let bodyExpr ← codeE cx fid vm [] [] body
    return (paramNames, bodyExpr)).run {}
  let mainFn : MutFunction Nat := {
    name := funName fid
    params := (flParamName, mutOptCellTy) :: paramNames.map (·, valTy)
    result := valTy
    body := bodyExpr
    isMutable := true
    noMemoize := false
  }
  return mainFn :: st.lifted

/-- Entry wrapper `main<i>(x0: Field, ...) -> Field` allocating the root free-list head,
calling `f<exp>(fl, Val::N(x0), ...)`, and unwrapping `Val::N` / `Val::C0`. -/
def entryE (F : IxCC.Fir.Program) (i : Nat) (exp : FunId) : Except String (MutFunction Nat) := do
  let some fd := F.fun? exp | throw s!"export {i}: function {exp} is missing"
  unless exp < F.size do throw s!"export {i}: function {exp} outside program size"
  let n := fd.params.length
  return {
    name := entryName i
    params := (List.range n).map fun j => (entryParamName j, .field)
    result := .field
    isMutable := true
    noMemoize := false
    body :=
      letE flParamName (.alloc optNoneE) <|
      .matchValue
        (.call (funName exp)
          (varE flParamName :: (List.range n).map fun j => valNE (varE (entryParamName j))))
        [ (pValN (.bind "_r"), varE "_r"),
          (pValC0 (.bind "_r"), varE "_r"),
          (.wildcard, trapFieldE "entry: non-scalar result") ]
  }

/-- Lower a complete `IxCC.Own.Plain.Program` to `Aiur.Mutable.MutProgram Nat`,
plugging in the supplied `primFns`, `primTables`, and `primMaps` (defaulting to `PrimSpec`). -/
def lowerOwnPlain (P : IxCC.Own.Plain.Program)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) : Except String (MutProgram Nat) := do
  unless allDistinct (P.source.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless P.source.ctors.length < natLimit do
    throw "too many constructors"
  let cx : Cx := ⟨P.source⟩
  let fnGroups ← P.source.funList.mapM fun (f, fd) => do
    let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
    funE cx f fd body
  let fns := fnGroups.flatten
  let entries ← ((List.range P.source.exports.length).zip P.source.exports).mapM
    fun (i, exp) => entryE P.source i exp
  return {
    functions := entries ++ fns ++ runtimeFunctions P.source.ctors ++ primFns
    enums := repEnums P.source.ctors
    tables := primTables
    maps := primMaps
  }

abbrev lowerProgramWithPrims := lowerOwnPlain

/-- Full Perceus/FBIP compiler pipeline: runs `Own.Plain.Live.liveMapDeep`, verifies ownership
fail-closed with `Own.Plain.checkOwnedAuto`, and lowers to `Aiur.Mutable.MutProgram Nat`. -/
def compileFirToMutable (F : IxCC.Fir.Program)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat) := do
  let (bodies, borrows, uniqs, _, _, _) := IxCC.Own.Plain.Live.liveMapDeep F
  unless IxCC.Own.Plain.checkOwnedAuto F bodies borrows uniqs do
    throw "Perceus ownership check failed"
  let P : IxCC.Own.Plain.Program := { source := F, bodies, borrows, uniqs }
  let prog ← lowerOwnPlain P primFns primTables primMaps
  return (P, prog)

/-! ## Structural Proofs (`allPushLog`, `noImmutablePtrs`, `HasPrims`, `compileFirToMutable_checked`) -/

private theorem mapM_ok_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst ys
    simp at hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨v, hv, rest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨vs, hvs, hdone⟩ := Aiur.except_bind_ok.mp rest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨x, List.mem_cons_self, hv⟩
    · obtain ⟨x', hx', hfx'⟩ := mapM_ok_mem hvs y hmem
      exact ⟨x', List.mem_cons_of_mem x hx', hfx'⟩

private theorem mapM_ok_of_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    obtain ⟨v, hv, rest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨vs, hvs, hdone⟩ := Aiur.except_bind_ok.mp rest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨v, List.mem_cons_self, hv⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_ok_of_mem hvs x hmem
      exact ⟨y, List.mem_cons_of_mem v hy, hfy⟩

private theorem noImmutablePtrs_trapValE (msg : String) :
    noImmutablePtrs (trapValE msg) = true := by
  simp [trapValE, trapAssert, seqE, litE, valEE]

private theorem noImmutablePtrs_trapOptCellE (msg : String) :
    noImmutablePtrs (trapOptCellE msg) = true := by
  simp [trapOptCellE, trapAssert, seqE, litE, optNoneE]

private theorem noImmutablePtrs_trapFieldE (msg : String) :
    noImmutablePtrs (trapFieldE msg) = true := by
  simp [trapFieldE, trapAssert, seqE, litE]

private theorem noImmutablePtrs_argE {vm : VarMap} {a : Arg} {e : MutExpr Nat}
    (h : argE vm a = .ok e) : noImmutablePtrs e = true := by
  cases a with
  | var x =>
    simp only [argE] at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp [varE]
  | lit l =>
    cases l with
    | nat n =>
      simp only [argE] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [valNE, litE]
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    | str _ => simp [argE, throw, throwThe, MonadExceptOf.throw] at h
  | erased =>
    simp only [argE, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [valEE]

private theorem noImmutablePtrs_argsE {vm : VarMap} {as : List Arg} {es : List (MutExpr Nat)}
    (h : argsE vm as = .ok es) : ∀ e ∈ es, noImmutablePtrs e = true := by
  intro e he
  obtain ⟨a, _, ha⟩ := mapM_ok_mem h e he
  exact noImmutablePtrs_argE ha

private theorem noImmutablePtrs_projE (cx : Cx) (ny : String) (key : CtorKey) (i : Nat) :
    noImmutablePtrs (projE cx ny key i) = true := by
  unfold projE
  set natArm : List (MutPattern Nat × MutExpr Nat) :=
    if cx.F.known.natSucc == some key && i == 0 then
      [(pValN (.bind "_n"),
        .matchValue (varE "_n") [
          (.literal 0, trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard, valNE (.call "p_pred" [varE "_n"]))
        ])]
    else []
  set tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        [(pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyCtor idx pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFree .wildcard, trapValE "proj: freed cell")
          ])]
      else []
    | none => []
  have hnat : ∀ arm ∈ natArm, noImmutablePtrs arm.2 = true := by
    intro arm harm
    simp only [natArm] at harm
    split at harm
    · simp only [List.mem_singleton] at harm
      subst harm
      simp [varE, valNE, noImmutablePtrs_trapValE]
    · simp at harm
  have htab : ∀ arm ∈ tableArm, noImmutablePtrs arm.2 = true := by
    intro arm harm
    simp only [tableArm] at harm
    cases hce : cx.ctorEntry? key with
    | none => simp [hce] at harm
    | some p =>
      simp only [hce] at harm
      split at harm
      · simp only [List.mem_singleton] at harm
        subst harm
        simp [varE, noImmutablePtrs_trapValE]
      · simp at harm
  cases hempty : (natArm ++ tableArm).isEmpty with
  | true =>
    simp only [hempty, ↓reduceIte]
    exact noImmutablePtrs_trapValE _
  | false =>
    simp only [hempty, Bool.false_eq_true, ↓reduceIte, noImmutablePtrs_matchValue,
      varE, noImmutablePtrs_var, true_and]
    intro arm harm
    simp only [List.mem_append, List.mem_singleton] at harm
    rcases harm with (hn | ht) | rfl
    · exact hnat arm hn
    · exact htab arm ht
    · exact noImmutablePtrs_trapValE _

private theorem noImmutablePtrs_primE {cx : Cx} {vm : VarMap} {op : IxCC.Lam.Prim}
    {args : List Arg} {e : MutExpr Nat} (h : primE cx vm op args = .ok e) :
    noImmutablePtrs e = true := by
  unfold primE at h
  obtain ⟨⟨fnName, arity, isBool⟩, _, hrest⟩ := Aiur.except_bind_ok.mp h
  by_cases hlen : (args.length == arity) = true
  · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrest
    cases hargs : argsE vm args with
    | error err => simp [hargs] at hrest
    | ok argEs =>
      simp only [hargs] at hrest
      have haes := noImmutablePtrs_argsE hargs
      cases arity with
      | zero => simp [throw, throwThe, MonadExceptOf.throw] at hrest
      | succ a1 =>
        cases a1 with
        | zero =>
          cases isBool with
          | true => simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | false =>
            cases argEs with
            | nil => simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | cons ae tl =>
              cases tl with
              | nil =>
                simp only [Except.ok.injEq] at hrest
                subst hrest
                have hae := haes ae List.mem_cons_self
                simp [hae, valNE, varE, noImmutablePtrs_trapValE]
              | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest
        | succ a2 =>
          cases a2 with
          | zero =>
            cases argEs with
            | nil => simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | cons ae tl1 =>
              cases tl1 with
              | nil => simp [throw, throwThe, MonadExceptOf.throw] at hrest
              | cons be tl2 =>
                cases tl2 with
                | nil =>
                  have hae := haes ae List.mem_cons_self
                  have hbe := haes be (List.mem_cons_of_mem ae List.mem_cons_self)
                  cases isBool with
                  | false =>
                    simp only [Except.ok.injEq] at hrest
                    subst hrest
                    simp [hae, hbe, valNE, varE, noImmutablePtrs_trapValE]
                  | true =>
                    cases hbi : cx.boolIndices with
                    | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at hrest
                    | some idxPair =>
                      simp only [hbi, Except.ok.injEq] at hrest
                      subst hrest
                      simp [hae, hbe, valC0E, litE, varE, noImmutablePtrs_trapValE]
                | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | succ _ => simp [throw, throwThe, MonadExceptOf.throw] at hrest
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest

private theorem noImmutablePtrs_rhsE {cx : Cx} {vm : VarMap} {r : Rhs} {e : MutExpr Nat}
    (h : rhsE cx vm r = .ok e) : noImmutablePtrs e = true := by
  cases r with
  | arg a => exact noImmutablePtrs_argE h
  | ctor c as =>
    unfold rhsE at h
    cases hce : cx.ctorEntry? c.key with
    | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      simp only [hce] at h
      split at h
      · simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          simp [valC0E, litE]
        · cases haes : argsE vm as with
          | error err => simp [haes] at h
          | ok aes =>
            simp only [haes, Except.ok.injEq] at h
            subst h
            have harg := noImmutablePtrs_argsE haes
            simp only [noImmutablePtrs_call, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, varE, noImmutablePtrs_var, true_and,
              bodyCtorE, noImmutablePtrs_construct]
            exact harg
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | proj y key i =>
    unfold rhsE at h
    cases hlu : vm.lookup y with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some ny =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact noImmutablePtrs_projE cx ny key i
  | prim op as => exact noImmutablePtrs_primE h
  | call g as =>
    unfold rhsE at h
    cases hf : cx.F.fun? g with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hf] at h
      split at h
      · simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases haes : argsE vm as with
          | error err => simp [haes] at h
          | ok aes =>
            simp only [haes, Except.ok.injEq] at h
            subst h
            have harg := noImmutablePtrs_argsE haes
            simp only [noImmutablePtrs_call, List.mem_cons, forall_eq_or_imp, varE,
              noImmutablePtrs_var, true_and]
            exact harg
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem noImmutablePtrs_resetE {cx : Cx} {nx : String} {ctor : IxCC.Fir.CtorInfo}
    {fields : List (Option Var)} {uniq : Bool} {e : MutExpr Nat}
    (h : resetE cx nx ctor fields uniq = .ok e) : noImmutablePtrs e = true := by
  unfold resetE at h
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    simp only [hce] at h
    split at h
    · simp only [pure, Except.pure] at h
      have hshell : noImmutablePtrs (bodyCtorE p.1 (List.replicate p.2.arity valEE)) = true := by
        simp only [bodyCtorE, noImmutablePtrs_construct]
        intro x hx
        rw [List.eq_of_mem_replicate hx]
        simp [valEE]
      have hdead : ∀ op ∈ ((fieldPatNames p.2.arity).zip fields).filterMap
          (fun x => if x.2.isNone then some (.call rtRcDecName [varE flParamName, varE x.1]) else none),
          noImmutablePtrs op = true := by
        intro op hop
        rw [List.mem_filterMap] at hop
        obtain ⟨⟨fnm, opt⟩, _, hopt⟩ := hop
        split at hopt
        · simp only [Option.some.injEq] at hopt
          subst hopt
          simp [varE]
        · simp at hopt
      have hlive : ∀ op ∈ ((fieldPatNames p.2.arity).zip fields).filterMap
          (fun x => if x.2.isSome then some (.call rtRcIncName [varE x.1, litE 1]) else none),
          noImmutablePtrs op = true := by
        intro op hop
        rw [List.mem_filterMap] at hop
        obtain ⟨⟨fnm, opt⟩, _, hopt⟩ := hop
        split at hopt
        · simp only [Option.some.injEq] at hopt
          subst hopt
          simp [varE, litE]
        · simp at hopt
      have hwriteShell : noImmutablePtrs
          (.write (varE "_p") (cellLiveE (litE 1) (bodyCtorE p.1 (List.replicate p.2.arity valEE)))) =
          true := by
        simp [varE, cellLiveE, litE, hshell]
      have hdeadSeq : noImmutablePtrs
          (seqE (.write (varE "_p") (cellLiveE (litE 1) (bodyCtorE p.1 (List.replicate p.2.arity valEE))))
            (seqExprs (((fieldPatNames p.2.arity).zip fields).filterMap
              (fun x => if x.2.isNone then some (.call rtRcDecName [varE flParamName, varE x.1]) else none))
              (optSomeE (varE "_p")))) = true := by
        simp only [seqE, noImmutablePtrs_letValue, hwriteShell, Bool.true_and]
        exact noImmutablePtrs_seqExprs _ _ hdead (by simp [optSomeE, varE])
      cases uniq with
      | true =>
        simp only [↓reduceIte, Except.ok.injEq] at h
        subst h
        simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          noImmutablePtrs_trapOptCellE, hdeadSeq, and_true]
        simp [varE]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        have hnonptr : noImmutablePtrs
            (if IxCC.Own.Plain.fieldsMask fields == 0 then optNoneE
             else trapOptCellE "reset: non-pointer with live fields") = true := by
          split <;> simp [optNoneE, noImmutablePtrs_trapOptCellE]
        have hliveCont : noImmutablePtrs
            (.matchValue (.read (varE "_p")) [
              (pCellLive (.bind "_rc1") (.bind "_body1"),
                .matchValue (varE "_rc1") [
                  (.literal 0, trapOptCellE "reset: zero rc1"),
                  (.literal 1, trapOptCellE "reset: rc1 dropped to 1"),
                  (.wildcard,
                    seqE (.write (varE "_p")
                      (cellLiveE (subE (varE "_rc1") (litE 1)) (varE "_body1"))) <|
                    optNoneE)
                ]),
              (pCellFree .wildcard, trapOptCellE "reset: freed cell after inc")
            ]) = true := by
          simp [seqE, cellLiveE, subE, varE, litE, optNoneE, noImmutablePtrs_trapOptCellE]
        have hliveSeq := noImmutablePtrs_seqExprs _ _ hlive hliveCont
        simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          noImmutablePtrs_trapOptCellE, hnonptr, hdeadSeq, hliveSeq, and_true]
        simp [varE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem noImmutablePtrs_reuseE {cx : Cx} {vm : VarMap} {s : Nat}
    {ctor : IxCC.Fir.CtorInfo} {args : List Arg} {uniq : Bool} {e : MutExpr Nat}
    (h : reuseE cx vm s ctor args uniq = .ok e) : noImmutablePtrs e = true := by
  unfold reuseE at h
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    simp only [hce] at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨aes, haes, hdone⟩ := Aiur.except_bind_ok.mp h
      obtain rfl := Aiur.except_pure_ok.mp hdone
      have harg := noImmutablePtrs_argsE haes
      have hnone : noImmutablePtrs
          (if uniq then trapValE "reuse: empty static unique slot"
           else .call rtAllocCellName [varE flParamName, varE "_body"]) = true := by
        cases uniq <;> simp [noImmutablePtrs_trapValE, varE]
      simp only [letE, bodyCtorE, seqE, cellLiveE, valPE, varE, litE,
        noImmutablePtrs_letValue, noImmutablePtrs_construct, noImmutablePtrs_matchValue,
        noImmutablePtrs_var, noImmutablePtrs_write, noImmutablePtrs_literal,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Bool.and_eq_true, true_and, and_true]
      exact ⟨harg, hnone⟩
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem firstPerKey_mem :
    ∀ (acc xs : List (CtorKey × MutExpr Nat)) (p : CtorKey × MutExpr Nat),
      p ∈ firstPerKey acc xs → p ∈ acc ∨ p ∈ xs
  | acc, [], p, hp => by
    simp only [firstPerKey, List.mem_reverse] at hp
    exact Or.inl hp
  | acc, x :: xs, p, hp => by
    unfold firstPerKey at hp
    split at hp
    · rcases firstPerKey_mem acc xs p hp with hacc | hxs
      · exact Or.inl hacc
      · exact Or.inr (List.mem_cons_of_mem x hxs)
    · rcases firstPerKey_mem (x :: acc) xs p hp with hacc | hxs
      · rcases List.mem_cons.mp hacc with rfl | hacc'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc'
      · exact Or.inr (List.mem_cons_of_mem x hxs)

private theorem noImmutablePtrs_c0Arms (cx : Cx) :
    ∀ (xs : List (CtorKey × MutExpr Nat)),
      (∀ p ∈ xs, noImmutablePtrs p.2 = true) →
      ∀ arm ∈ c0Arms cx xs, noImmutablePtrs arm.2 = true
  | [], _, _, h => by simp [c0Arms] at h
  | (k, b) :: rest, hall, arm, harm => by
    unfold c0Arms at harm
    cases hce : cx.ctorEntry? k with
    | none =>
      simp only [hce] at harm
      exact noImmutablePtrs_c0Arms cx rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) arm harm
    | some p =>
      simp only [hce] at harm
      split at harm
      · rcases List.mem_cons.mp harm with rfl | hrest
        · exact hall (k, b) List.mem_cons_self
        · exact noImmutablePtrs_c0Arms cx rest
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) arm hrest
      · exact noImmutablePtrs_c0Arms cx rest
          (fun q hq => hall q (List.mem_cons_of_mem _ hq)) arm harm

private theorem noImmutablePtrs_bodyArms (cx : Cx) :
    ∀ (xs : List (CtorKey × MutExpr Nat)),
      (∀ p ∈ xs, noImmutablePtrs p.2 = true) →
      ∀ arm ∈ bodyArms cx xs, noImmutablePtrs arm.2 = true
  | [], _, _, h => by simp [bodyArms] at h
  | (k, b) :: rest, hall, arm, harm => by
    unfold bodyArms at harm
    cases hce : cx.ctorEntry? k with
    | none =>
      simp only [hce] at harm
      exact noImmutablePtrs_bodyArms cx rest
        (fun p hp => hall p (List.mem_cons_of_mem _ hp)) arm harm
    | some p =>
      simp only [hce] at harm
      split at harm
      · rcases List.mem_cons.mp harm with rfl | hrest
        · exact hall (k, b) List.mem_cons_self
        · exact noImmutablePtrs_bodyArms cx rest
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) arm hrest
      · exact noImmutablePtrs_bodyArms cx rest
          (fun q hq => hall q (List.mem_cons_of_mem _ hq)) arm harm

private theorem noImmutablePtrs_caseE (cx : Cx) (nx : String)
    (alts : List (CtorKey × MutExpr Nat)) (dflt : Option (MutExpr Nat))
    (halts : ∀ p ∈ alts, noImmutablePtrs p.2 = true)
    (hdflt : ∀ d, dflt = some d → noImmutablePtrs d = true) :
    noImmutablePtrs (caseE cx nx alts dflt) = true := by
  have hfirsts : ∀ p ∈ firstPerKey [] alts, noImmutablePtrs p.2 = true := by
    intro p hp
    rcases firstPerKey_mem [] alts p hp with hnil | hin
    · simp at hnil
    · exact halts p hin
  have hfb : noImmutablePtrs (dflt.getD (trapValE "case: no matching alternative")) = true := by
    cases dflt with
    | none => exact noImmutablePtrs_trapValE _
    | some d => exact hdflt d rfl
  have hpick : ∀ ok : Option CtorKey,
      noImmutablePtrs (match ok with
        | some k => ((firstPerKey [] alts).find? (·.1 == k)).map Prod.snd
            |>.getD (dflt.getD (trapValE "case: no matching alternative"))
        | none => trapValE "case: unpinned Nat literal") = true := by
    intro ok
    cases ok with
    | none => exact noImmutablePtrs_trapValE _
    | some k =>
      cases hf : (firstPerKey [] alts).find? (·.1 == k) with
      | none =>
        simp only [hf, Option.map_none, Option.getD_none]
        exact hfb
      | some p =>
        simp only [hf, Option.map_some, Option.getD_some]
        exact hfirsts p (List.mem_of_find?_eq_some hf)
  unfold caseE
  simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    noImmutablePtrs_read, noImmutablePtrs_trapValE, and_true]
  refine ⟨⟨hpick cx.F.known.natZero, hpick cx.F.known.natSucc⟩, ?_, ?_⟩
  · intro arm harm
    rw [List.mem_append, List.mem_singleton] at harm
    rcases harm with hin | rfl
    · exact noImmutablePtrs_c0Arms cx (firstPerKey [] alts) hfirsts arm hin
    · exact hfb
  · intro arm harm
    rw [List.mem_append, List.mem_singleton] at harm
    rcases harm with hin | rfl
    · exact noImmutablePtrs_bodyArms cx (firstPerKey [] alts) hfirsts arm hin
    · exact hfb

/-- State invariant preserved across `codeE` / `altsE` / `optE`: every lifted join-point
function is mutable (`isMutable = true`) and contains no immutable `.store`/`.load` pointers. -/
private def LiftedOk (st : LowerState) : Prop :=
  ∀ func ∈ st.lifted, func.isMutable = true ∧ noImmutablePtrs func.body = true

private theorem freshLocals_lifted :
    ∀ (m : Nat) (st st' : LowerState) (names : List String),
      freshLocals m st = .ok (names, st') → st'.lifted = st.lifted
  | 0, st, st', _, h => by
    simp only [freshLocals, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact congrArg LowerState.lifted h.2.symm
  | m + 1, st, st', names, h => by
    simp only [freshLocals, bind, StateT.bind, freshLocal, Except.bind] at h
    cases ht : freshLocals m { st with nextLocal := st.nextLocal + 1 } with
    | error e => simp [ht] at h
    | ok res =>
      simp only [ht, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      have hl := freshLocals_lifted m _ _ _ ht
      rw [← h.2, hl]

mutual

private theorem codeE_invariants (cx : Cx) (fid : FunId) :
    ∀ (c : IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL) (activeSlots : List Nat)
      (st st' : LowerState) (e : MutExpr Nat),
      LiftedOk st →
      codeE cx fid vm jenv activeSlots c st = .ok (e, st') →
      noImmutablePtrs e = true ∧ LiftedOk st'
  | .act (.inc x n) k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases hk : codeE cx fid vm jenv activeSlots k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv activeSlots st res.2 res.1 hok hk
          exact ⟨by simp [seqE, varE, litE, hke], hst'⟩
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .act (.dec x) k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid vm jenv activeSlots k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv activeSlots st res.2 res.1 hok hk
        exact ⟨by simp [seqE, varE, hke], hst'⟩
  | .bind x r k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hr : rhsE cx vm r with
    | error err => simp [hr, liftExcept, bind, StateT.bind, Except.bind] at h
    | ok re =>
      simp only [hr, liftExcept, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        rcases res with ⟨ke, st''⟩
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hre := noImmutablePtrs_rhsE hr
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hk
        exact ⟨by simp [letE, hre, hke], hst'⟩
  | .reset s x ctor fields uniq k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hr : resetE cx nx ctor fields uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept] at h
        cases hk : codeE cx fid vm jenv (s :: activeSlots) k st with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hre := noImmutablePtrs_resetE hr
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv (s :: activeSlots)
            st st'' ke hok hk
          exact ⟨by simp [letE, hre, hke], hst'⟩
  | .reuse x s ctor args uniq k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hact : activeSlots.contains s with
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hr : reuseE cx vm s ctor args uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept, freshLocal] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv (activeSlots.erase s) k
            { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hre := noImmutablePtrs_reuseE hr
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv (activeSlots.erase s)
            { st with nextLocal := st.nextLocal + 1 } st'' ke hok hk
          exact ⟨by simp [letE, hre, hke], hst'⟩
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
  | .dropSlot s k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hact : activeSlots.contains s with
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hk : codeE cx fid vm jenv (activeSlots.erase s) k st with
      | error err => simp [hk] at h
      | ok res =>
        rcases res with ⟨ke, st''⟩
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv (activeSlots.erase s)
          st st'' ke hok hk
        exact ⟨by simp [seqE, varE, hke], hst'⟩
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
  | .ensureUnique dst src k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nsrc =>
      simp only [hlu, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((dst, localName st.nextLocal) :: vm) jenv activeSlots k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        rcases res with ⟨ke, st''⟩
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hk
        exact ⟨by simp [letE, varE, hke], hst'⟩
  | .jp j ps _captured isRec body k, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    simp only [freshJp, emitLifted, bind, StateT.bind, Except.bind] at h
    cases hp : freshLocals ps.length { st with nextJp := st.nextJp + 1 } with
    | error err => simp [hp] at h
    | ok pres =>
      rcases pres with ⟨paramNames, st1⟩
      simp only [hp] at h
      have hst1 : LiftedOk st1 := by
        intro func hfn
        rw [freshLocals_lifted _ _ _ _ hp] at hfn
        exact hok func hfn
      cases hb : codeE cx fid (bindVm vm ps paramNames)
          (if isRec then ⟨j, jpFunName fid st.nextJp, liveNames vm jenv, ps.length⟩ :: jenv
           else jenv) [] body st1 with
      | error err => simp [hb] at h
      | ok bres =>
        rcases bres with ⟨bodyExpr, st2⟩
        simp only [hb] at h
        obtain ⟨hbody, hst2⟩ := codeE_invariants cx fid body _ _ [] st1 st2 bodyExpr hst1 hb
        have hst3 : LiftedOk { st2 with lifted := st2.lifted ++ [{
            name := jpFunName fid st.nextJp
            params := (flParamName, mutOptCellTy) ::
              (liveNames vm jenv ++ paramNames).map (·, valTy)
            result := valTy
            body := bodyExpr
            isMutable := true
            noMemoize := false }] } := by
          intro func hfn
          rw [List.mem_append, List.mem_singleton] at hfn
          rcases hfn with hin | rfl
          · exact hst2 func hin
          · exact ⟨rfl, hbody⟩
        exact codeE_invariants cx fid k vm _ activeSlots _ st' e hst3 h
  | .jmp j as, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hj : jenv.find? (·.id == j) with
    | none => simp [hj, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some ji =>
      simp only [hj] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases ha : argsE vm as with
        | error err => simp [ha, liftExcept] at h
        | ok argEs =>
          simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have harg := noImmutablePtrs_argsE ha
          refine ⟨?_, hok⟩
          simp only [noImmutablePtrs_call]
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with hcap | hin
          · rw [List.mem_cons] at hcap
            rcases hcap with rfl | hmap
            · simp [varE]
            · rw [List.mem_map] at hmap
              obtain ⟨nm, _, rfl⟩ := hmap
              simp [varE]
          · exact harg x hin
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .case x alts d, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases halts : altsE cx fid vm jenv activeSlots alts st with
      | error err => simp [halts] at h
      | ok ares =>
        rcases ares with ⟨altEs, st1⟩
        simp only [halts] at h
        cases hd : optE cx fid vm jenv activeSlots d st1 with
        | error err => simp [hd] at h
        | ok dres =>
          rcases dres with ⟨dE, st2⟩
          simp only [hd, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨haltOk, hst1⟩ := altsE_invariants cx fid alts vm jenv activeSlots st st1 altEs
            hok halts
          obtain ⟨hdOk, hst2⟩ := optE_invariants cx fid d vm jenv activeSlots st1 st2 dE hst1 hd
          exact ⟨noImmutablePtrs_caseE cx nx altEs dE haltOk hdOk, hst2⟩
  | .ret a, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases ha : argE vm a with
    | error err => simp [ha, liftExcept] at h
    | ok ae =>
      simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨noImmutablePtrs_argE ha, hok⟩
  | .tcall g as, vm, jenv, activeSlots, st, st', e, hok, h => by
    unfold codeE at h
    cases hf : cx.F.fun? g with
    | none => simp [hf, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hf] at h
      split at h
      · simp only [bind, pure] at h
        split at h
        · cases ha : argsE vm as with
          | error err =>
            simp [ha, liftExcept, bind, StateT.bind, Except.bind] at h
          | ok argEs =>
            simp only [ha, liftExcept, bind, pure, StateT.bind, StateT.pure,
              Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have harg := noImmutablePtrs_argsE ha
            refine ⟨?_, hok⟩
            simp only [noImmutablePtrs_call, List.mem_cons, forall_eq_or_imp, varE,
              noImmutablePtrs_var, true_and]
            exact harg
        · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .trap, _, _, _, st, st', e, hok, h => by
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨noImmutablePtrs_trapValE _, hok⟩

private theorem altsE_invariants (cx : Cx) (fid : FunId) :
    ∀ (alts : List IxCC.Own.Plain.Alt) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List Nat) (st st' : LowerState) (res : List (CtorKey × MutExpr Nat)),
      LiftedOk st →
      altsE cx fid vm jenv activeSlots alts st = .ok (res, st') →
      (∀ p ∈ res, noImmutablePtrs p.2 = true) ∧ LiftedOk st'
  | [], _, _, _, st, st', res, hok, h => by
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, hok⟩
  | .mk k b :: rest, vm, jenv, activeSlots, st, st', res, hok, h => by
    unfold altsE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hb : codeE cx fid vm jenv activeSlots b st with
    | error err => simp [hb] at h
    | ok bres =>
      rcases bres with ⟨be, st1⟩
      simp only [hb] at h
      cases hr : altsE cx fid vm jenv activeSlots rest st1 with
      | error err => simp [hr] at h
      | ok rres =>
        rcases rres with ⟨re, st2⟩
        simp only [hr, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbe, hst1⟩ := codeE_invariants cx fid b vm jenv activeSlots st st1 be hok hb
        obtain ⟨hre, hst2⟩ := altsE_invariants cx fid rest vm jenv activeSlots st1 st2 re hst1 hr
        refine ⟨?_, hst2⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hin
        · exact hbe
        · exact hre p hin

private theorem optE_invariants (cx : Cx) (fid : FunId) :
    ∀ (d : Option IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List Nat) (st st' : LowerState) (res : Option (MutExpr Nat)),
      LiftedOk st →
      optE cx fid vm jenv activeSlots d st = .ok (res, st') →
      (∀ e, res = some e → noImmutablePtrs e = true) ∧ LiftedOk st'
  | none, _, _, _, st, st', res, hok, h => by
    simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ he => by cases he), hok⟩
  | some c, vm, jenv, activeSlots, st, st', res, hok, h => by
    unfold optE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : codeE cx fid vm jenv activeSlots c st with
    | error err => simp [hc] at h
    | ok cres =>
      rcases cres with ⟨ce, st1⟩
      simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hce, hst1⟩ := codeE_invariants cx fid c vm jenv activeSlots st st1 ce hok hc
      exact ⟨(fun _ he => by cases he; exact hce), hst1⟩

end

private theorem funE_invariants {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
    {body : IxCC.Own.Plain.Code} {fns : List (MutFunction Nat)}
    (h : funE cx fid fd body = .ok fns) :
    ∀ func ∈ fns, func.isMutable = true ∧ noImmutablePtrs func.body = true := by
  unfold funE at h
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  cases hp : freshLocals fd.params.length {} with
  | error err => simp [hp] at h
  | ok pres =>
    rcases pres with ⟨paramNames, st1⟩
    simp only [hp] at h
    have hst1 : LiftedOk st1 := by
      intro func hfn
      rw [freshLocals_lifted _ _ _ _ hp] at hfn
      simp at hfn
    cases hb : codeE cx fid (bindVm [] (fd.params.map Prod.fst) paramNames) [] [] body st1 with
    | error err => simp [hb] at h
    | ok bres =>
      rcases bres with ⟨bodyExpr, st2⟩
      simp only [hb, pure, StateT.pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hbody, hst2⟩ := codeE_invariants cx fid body _ [] [] st1 st2 bodyExpr hst1 hb
      intro func hfn
      rcases List.mem_cons.mp hfn with rfl | hin
      · exact ⟨rfl, hbody⟩
      · exact hst2 func hin

private theorem entryE_invariants {F : IxCC.Fir.Program} {i : Nat} {exp : FunId}
    {func : MutFunction Nat} (h : entryE F i exp = .ok func) :
    func.isMutable = true ∧ noImmutablePtrs func.body = true := by
  unfold entryE at h
  cases hf : F.fun? exp with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some fd =>
    simp only [hf] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      simp [letE, optNoneE, varE, valNE, noImmutablePtrs_trapFieldE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem lowerOwnPlain_inv {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup ∧
    P.source.ctors.length < natLimit ∧
    ∃ fnGroups entries,
      P.source.funList.mapM (fun (f, fd) => do
        let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
        funE ⟨P.source⟩ f fd body) = .ok fnGroups ∧
      ((List.range P.source.exports.length).zip P.source.exports).mapM
        (fun (i, exp) => entryE P.source i exp) = .ok entries ∧
      prog = {
        functions := entries ++ fnGroups.flatten ++ runtimeFunctions P.source.ctors ++ primFns
        enums := repEnums P.source.ctors
        tables := primTables
        maps := primMaps
      } := by
  unfold lowerOwnPlain at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hlt : P.source.ctors.length < natLimit
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨fnGroups, hgroups, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨entries, hentries, hdone⟩ := Aiur.except_bind_ok.mp hrest
      obtain rfl := Aiur.except_pure_ok.mp hdone
      exact ⟨(allDistinct_iff_nodup _).mp hdist, hlt, fnGroups, entries, hgroups, hentries, rfl⟩
    · simp [hlt, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Lowering enforces distinct constructor keys in `P.source.ctors`. -/
theorem lowerOwnPlain_ctors_nodup {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup :=
  (lowerOwnPlain_inv h).1

/-- Lowering enforces `P.source.ctors.length < natLimit`, so every `Val::C0(idx)` tag fits
strictly below `2^31`. -/
theorem lowerOwnPlain_ctors_lt_natLimit {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < natLimit :=
  (lowerOwnPlain_inv h).2.1

/-- Lowering always sets `prog.enums = repEnums P.source.ctors`. -/
theorem lowerOwnPlain_enums {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.enums = repEnums P.source.ctors := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  rfl

/-- Every Perceus runtime helper is present in `prog.functions`. -/
theorem lowerOwnPlain_runtime_mem {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    ∀ func ∈ runtimeFunctions P.source.ctors, func ∈ prog.functions := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  intro func hfn
  simp [hfn]

/-- Every supplied primitive helper is present in `prog.functions`. -/
theorem lowerOwnPlain_prim_mem {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    ∀ func ∈ primFns, func ∈ prog.functions := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  intro func hfn
  simp [hfn]

/-- Every function `(f, fd)` in `P.source.funList` lowers cleanly and all of its emitted
functions (`f<fid>` and lifted join points) belong to `prog.functions`. -/
theorem lowerOwnPlain_fun_mem {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    {f : FunId} {fd : IxCC.Fir.Fun} (hf : (f, fd) ∈ P.source.funList) :
    ∃ body fns, P.bodies.get? f = some body ∧
      funE ⟨P.source⟩ f fd body = .ok fns ∧
      ∀ func ∈ fns, func ∈ prog.functions := by
  obtain ⟨_, _, fnGroups, entries, hgroups, _, rfl⟩ := lowerOwnPlain_inv h
  obtain ⟨grp, hgrp, hfg⟩ := mapM_ok_of_mem hgroups (f, fd) hf
  cases hb : P.bodies.get? f with
  | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hfg
  | some body =>
    simp only [hb] at hfg
    refine ⟨body, grp, rfl, hfg, fun func hfn => ?_⟩
    simp only [List.mem_append, List.mem_flatten]
    exact Or.inl (Or.inl (Or.inr ⟨grp, hgrp, hfn⟩))

/-- Every exported entry `i` in `P.source.exports` lowers cleanly and belongs to `prog.functions`. -/
theorem lowerOwnPlain_entry_mem {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    {i : Nat} {exp : FunId} (hexp : P.source.exports[i]? = some exp) :
    ∃ func, entryE P.source i exp = .ok func ∧ func ∈ prog.functions := by
  obtain ⟨_, _, fnGroups, entries, _, hentries, rfl⟩ := lowerOwnPlain_inv h
  have hlt : i < P.source.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
  have hpair : (i, exp) ∈ (List.range P.source.exports.length).zip P.source.exports := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [hlt], ?_⟩
    have hget := (List.getElem?_eq_some_iff.mp hexp).2
    simp [hget]
  obtain ⟨func, hfn, hok⟩ := mapM_ok_of_mem hentries (i, exp) hpair
  refine ⟨func, hok, ?_⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl hfn))

private theorem findDuplicate_none_nodup {names seen : List String}
    (h : findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [findDuplicate] at h
    split at h
    · cases h
    · rename_i hnot
      obtain ⟨hnd, habs⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨fun hx => habs x hx (by simp), hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hnot
      · intro hseen
        exact habs y hy (by simp [hseen])

private theorem find?_eq_some_of_mem_nodup {α : Type} {key : α → String} {l : List α} {x : α}
    (hnd : (l.map key).Nodup) (hmem : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · have hne : key a ≠ key x := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨x, hmem, rfl⟩
      simp [List.find?, beq_false_of_ne hne, ih hnd.2 hmem]

/-- In any typechecked field-instantiated program, membership in `prog.functions` yields exact
function lookup `(prog.toField F).findFunction? func.name = some (func.map Nat.cast)`. -/
theorem findFunction?_toField_of_mem_typecheck {F : Type} [NatCast F] [DecidableEq F]
    {prog : MutProgram Nat} {func : MutFunction Nat}
    (htc : typecheck (prog.toField F) = .ok ())
    (hmem : func ∈ prog.functions) :
    (prog.toField F).findFunction? func.name = some (func.map Nat.cast) := by
  unfold typecheck at htc
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp htc
  cases hdup : findDuplicate
      ((prog.toField F).functions.map (·.name) ++ (prog.toField F).maps.map (·.name)) [] with
  | some _ => simp [hdup, bind, Except.bind] at rest
  | none =>
    have hnd := (List.nodup_append.mp (findDuplicate_none_nodup hdup).1).1
    have hmemF : func.map (Nat.cast : Nat → F) ∈ (prog.toField F).functions :=
      List.mem_map.mpr ⟨func, hmem, rfl⟩
    unfold MutProgram.findFunction?
    have h := find?_eq_some_of_mem_nodup (key := fun f : MutFunction F => f.name) hnd hmemF
    simpa [MutFunction.map] using h

/-- Any typechecked default-lowered program satisfies `PrimSpec.HasPrims (prog.toField F)`. -/
theorem lowerOwnPlain_hasPrims {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    PrimSpec.HasPrims (prog.toField F) := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  refine PrimSpec.HasPrims.of_typecheck htc ?_ ?_ ?_
  · intro t ht
    simp only [MutProgram.toField, MutProgram.map, defaultPrimTables]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  · intro m hm
    exact hm
  · intro func hfunc
    simp only [MutProgram.toField, MutProgram.map, defaultPrimFns]
    exact List.mem_map.mpr ⟨func, by simp [hfunc], rfl⟩

/-- Every function in a lowered Mutable Aiur program uses the append-only push log
(`isMutable = true` or `noMemoize = true`), eliminating all memoized hashmap queries. -/
theorem lowerOwnPlain_allPushLog {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    (hprims : ∀ p ∈ primFns, p.isMutable = true ∨ p.noMemoize = true) :
    ∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true := by
  obtain ⟨_, _, fnGroups, entries, hgroups, hentries, rfl⟩ := lowerOwnPlain_inv h
  intro func hfn
  simp only [List.mem_append] at hfn
  rcases hfn with ((hent | huser) | hrt) | hprim
  · obtain ⟨⟨i, exp⟩, _, hok⟩ := mapM_ok_mem hentries func hent
    exact Or.inl (entryE_invariants hok).1
  · rw [List.mem_flatten] at huser
    obtain ⟨grp, hgrp, hmem⟩ := huser
    obtain ⟨⟨f, fd⟩, _, hfg⟩ := mapM_ok_mem hgroups grp hgrp
    cases hb : P.bodies.get? f with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hfg
    | some body =>
      simp only [hb] at hfg
      exact Or.inl (funE_invariants hfg func hmem).1
  · exact runtimeFunctions_allPushLog P.source.ctors func hrt
  · exact hprims func hprim

/-- No expression anywhere in a lowered Mutable Aiur program uses immutable `.store` or `.load`
pointers — 100% of heap cells are mutable `MutPtr` allocations. -/
theorem lowerOwnPlain_noImmutablePtrs {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    (hprims : ∀ p ∈ primFns, noImmutablePtrs p.body = true) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true := by
  obtain ⟨_, _, fnGroups, entries, hgroups, hentries, rfl⟩ := lowerOwnPlain_inv h
  intro func hfn
  simp only [List.mem_append] at hfn
  rcases hfn with ((hent | huser) | hrt) | hprim
  · obtain ⟨⟨i, exp⟩, _, hok⟩ := mapM_ok_mem hentries func hent
    exact (entryE_invariants hok).2
  · rw [List.mem_flatten] at huser
    obtain ⟨grp, hgrp, hmem⟩ := huser
    obtain ⟨⟨f, fd⟩, _, hfg⟩ := mapM_ok_mem hgroups grp hgrp
    cases hb : P.bodies.get? f with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hfg
    | some body =>
      simp only [hb] at hfg
      exact (funE_invariants hfg func hmem).2
  · exact runtimeFunctions_noImmutablePtrs P.source.ctors func hrt
  · exact hprims func hprim

/-- Lowering always emits valid enum declarations (`checkMutDeclarations prog.enums = .ok ()`). -/
theorem lowerOwnPlain_enums_valid {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    checkMutDeclarations prog.enums = .ok () := by
  rw [lowerOwnPlain_enums h]
  exact repEnums_valid P.source.ctors

/-- Unconditional push-log guarantee when using `defaultPrimFns`. -/
theorem lowerOwnPlain_default_allPushLog {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog) :
    ∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true :=
  lowerOwnPlain_allPushLog h primFunctions_allPushLog

/-- Unconditional mutable-only heap guarantee when using `defaultPrimFns`. -/
theorem lowerOwnPlain_default_noImmutablePtrs {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlain_noImmutablePtrs h primFunctions_noImmutablePtrs

/-- Fail-closed Perceus pipeline certificate: every accepted program passed
`IxCC.Own.Plain.checkOwnedAuto` and lowered via `lowerOwnPlain`. -/
theorem compileFirToMutable_checked {F : IxCC.Fir.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F primFns primTables primMaps = .ok (P, prog)) :
    IxCC.Own.Plain.checkOwnedAuto F P.bodies P.borrows P.uniqs = true ∧
      lowerOwnPlain P primFns primTables primMaps = .ok prog := by
  unfold compileFirToMutable at h
  dsimp only at h
  cases hchk : IxCC.Own.Plain.checkOwnedAuto F
      (IxCC.Own.Plain.Live.liveMapDeep F).1
      (IxCC.Own.Plain.Live.liveMapDeep F).2.1
      (IxCC.Own.Plain.Live.liveMapDeep F).2.2.1 with
  | false =>
    simp [hchk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hchk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hlow : lowerOwnPlain
        { source := F
          bodies := (IxCC.Own.Plain.Live.liveMapDeep F).1
          borrows := (IxCC.Own.Plain.Live.liveMapDeep F).2.1
          uniqs := (IxCC.Own.Plain.Live.liveMapDeep F).2.2.1 } primFns primTables primMaps with
    | error err => simp [hlow] at h
    | ok pr =>
      simp only [hlow, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hchk, hlow⟩

/-! ## End-to-End Concrete Perceus/FBIP Smoke Test -/

namespace SmokeTest

open IxCC.Fir

private def kNatZero : CtorKey := .src 0
private def kNatSucc : CtorKey := .src 1
private def kBoolFalse : CtorKey := .src 2
private def kBoolTrue : CtorKey := .src 3
private def kListNil : CtorKey := .src 4
private def kListCons : CtorKey := .src 5

private def smokeCtors : List IxCC.Lam.CtorInfo := [
  { key := kNatZero, tag := 0, arity := 0 },
  { key := kNatSucc, tag := 1, arity := 1 },
  { key := kBoolFalse, tag := 0, arity := 0 },
  { key := kBoolTrue, tag := 1, arity := 0 },
  { key := kListNil, tag := 0, arity := 0 },
  { key := kListCons, tag := 1, arity := 2 }
]

private def smokeKnown : IxCC.Lam.Known := {
  natZero := some kNatZero
  natSucc := some kNatSucc
  boolFalse := some kBoolFalse
  boolTrue := some kBoolTrue
  listNil := some kListNil
  listCons := some kListCons
}

private def cNil : CtorInfo :=
  { key := kListNil, tag := 0, nobj := 0, fieldKinds := [] }

private def cCons : CtorInfo :=
  { key := kListCons, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

/-- `f0(n) = if n = 0 then [] else n :: f0(n - 1)` -/
private def fnMkList : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 5
    joins := 0
    body :=
      .case 0 [
        .mk kNatZero (.bind 1 (.ctor cNil []) (.ret (.var 1))),
        .mk kNatSucc
          (.bind 2 (.proj 0 kNatSucc 0)
            (.bind 3 (.call 0 [.var 2])
              (.bind 4 (.ctor cCons [.var 0, .var 3])
                (.ret (.var 4)))))
      ] none }

/-- `f1(xs) = match xs with | [] => [] | h :: t => (h + 1) :: f1(t)` (Perceus FBIP reuse!) -/
private def fnIncList : Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    vars := 7
    joins := 0
    body :=
      .case 0 [
        .mk kListNil (.bind 1 (.ctor cNil []) (.ret (.var 1))),
        .mk kListCons
          (.bind 2 (.proj 0 kListCons 0)
            (.bind 3 (.proj 0 kListCons 1)
              (.bind 4 (.prim .natAdd [.var 2, .lit (.nat 1)])
                (.bind 5 (.call 1 [.var 3])
                  (.bind 6 (.ctor cCons [.var 4, .var 5])
                    (.ret (.var 6)))))))
      ] none }

/-- `f2(xs) = sumList xs` via a recursive join point accumulating into `acc`. -/
private def fnSumList : Fun :=
  { key := .const 2 []
    params := [(0, .tobj)]
    vars := 7
    joins := 1
    body :=
      .jp 0 [1, 2] true
        (.case 1 [
          .mk kListNil (.ret (.var 2)),
          .mk kListCons
            (.bind 3 (.proj 1 kListCons 0)
              (.bind 4 (.proj 1 kListCons 1)
                (.bind 5 (.prim .natAdd [.var 2, .var 3])
                  (.jmp 0 [.var 4, .var 5]))))
        ] none)
        (.jmp 0 [.var 0, .lit (.nat 0)]) }

/-- `f3(n) = sumList (incList (mkList n))` — allocates, mutates in-place (FBIP), sums & frees. -/
private def fnMain : Fun :=
  { key := .const 3 []
    params := [(0, .tobj)]
    vars := 4
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.tcall 2 [.var 2])) }

/-- `f4(n)`: shared list (`rc = 2`), dynamic `reset`/`reuse` fallback, free-list recycling
(`mkList 3` pops recycled cells freed by `sumList xs`), and `natBeq` boolean dispatch! -/
private def fnShared : Fun :=
  { key := .const 4 []
    params := [(0, .tobj)]
    vars := 12
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.bind 3 (.call 2 [.var 1])
            (.bind 4 (.call 2 [.var 2])
              (.bind 5 (.call 0 [.lit (.nat 3)])
                (.bind 6 (.call 2 [.var 5])
                  (.bind 7 (.prim .natAdd [.var 3, .var 4])
                    (.bind 8 (.prim .natAdd [.var 7, .var 6])
                      (.bind 9 (.prim .natBeq [.var 8, .lit (.nat 30)])
                        (.case 9 [
                          .mk kBoolTrue (.ret (.var 8)),
                          .mk kBoolFalse (.ret (.lit (.nat 0)))
                        ] none))))))))) }

private def smokeFir : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, fnMkList), (1, fnIncList), (2, fnSumList), (3, fnMain), (4, fnShared)]
    size := 5
    exports := [3, 4]
    ctors := smokeCtors
    known := smokeKnown }

mutual
private def hasResetReuse : IxCC.Own.Plain.Code → Bool
  | .reset _ _ _ _ _ _ | .reuse _ _ _ _ _ _ => true
  | .act _ k | .bind _ _ k | .dropSlot _ k | .ensureUnique _ _ k => hasResetReuse k
  | .jp _ _ _ _ b k => hasResetReuse b || hasResetReuse k
  | .case _ alts d => hasResetReuseAlts alts || hasResetReuseOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

private def hasResetReuseAlts : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasResetReuse b || hasResetReuseAlts rest

private def hasResetReuseOpt : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => hasResetReuse c
end

private def smokeCheck : Except String Bool := do
  let (P, prog) ← compileFirToMutable smokeFir
  match Aiur.Mutable.typecheck prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  match Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  match Aiur.Mutable.checkEntry prog (entryName 0) with
  | .error e => throw s!"checkEntry 0 failed: {e}"
  | .ok () => pure ()
  match Aiur.Mutable.checkEntry prog (entryName 1) with
  | .error e => throw s!"checkEntry 1 failed: {e}"
  | .ok () => pure ()
  let fbipFired := match P.bodies.get? 1 with
    | some body => hasResetReuse body
    | none => false
  return fbipFired

#guard smokeCheck == .ok true

private def smokeEval : Except String (Nat × Nat) := do
  let (_, prog) ← compileFirToMutable smokeFir
  let fp := prog.toField PrimSpec.GF
  let hints := PrimSpec.primHints prog.enums
  let r0 ← match Aiur.Mutable.run fp (entryName 0) [.field (4 : PrimSpec.GF)] 5000 hints with
    | .error e => throw s!"eval main0 failed: {repr e}"
    | .ok (.field v, _) =>
      if v == (14 : PrimSpec.GF) then pure 14 else throw s!"unexpected main0 result: {repr v}"
    | .ok (other, _) => throw s!"unexpected non-field main0 result: {repr other}"
  let r1 ← match Aiur.Mutable.run fp (entryName 1) [.field (4 : PrimSpec.GF)] 8000 hints with
    | .error e => throw s!"eval main1 failed: {repr e}"
    | .ok (.field v, _) =>
      if v == (30 : PrimSpec.GF) then pure 30 else throw s!"unexpected main1 result: {repr v}"
    | .ok (other, _) => throw s!"unexpected non-field main1 result: {repr other}"
  return (r0, r1)

#guard smokeEval == .ok (14, 30)

/-- Direct `Own.Plain` test exercising `.ensureUnique` (on a shared cell `rc = 2`),
`.reset` (both static and dynamic), and `.dropSlot`. -/
private def smokeDropAndEnsureUnique : Except String Nat := do
  let body0 : IxCC.Own.Plain.Code :=
    -- Build cell c = Cons(x, Nil), inc c (rc = 2), ensureUnique u c (clones c, drops 1 ref on c),
    -- reset slot 0 on u (static unique, drops dead field 1), dropSlot 0,
    -- then reset slot 1 on c (dynamic, rc = 1), reuse slot 1 for Cons(x+1, Nil), project & dec!
    .bind 1 (.ctor cNil []) <|
    .bind 2 (.ctor cCons [.var 0, .var 1]) <|
    .act (.inc 2 1) <|
    .ensureUnique 3 2 <|
    .bind 4 (.proj 3 kListCons 0) <|
    .reset 0 3 cCons [some 4, none] true <|
    .dropSlot 0 <|
    .bind 5 (.proj 2 kListCons 0) <|
    .reset 1 2 cCons [some 5, none] false <|
    .bind 6 (.prim .natAdd [.var 4, .var 5]) <|
    .reuse 7 1 cCons [.var 6, .var 1] false <|
    .bind 8 (.proj 7 kListCons 0) <|
    .act (.dec 7) <|
    .ret (.var 8)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], body := .ret (.var 0) }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := smokeCtors, known := smokeKnown }
  let P : IxCC.Own.Plain.Program :=
    { source := fir, bodies := IxCC.Src.NatMap.ofList [(0, body0)] }
  let prog ← lowerOwnPlain P
  match Aiur.Mutable.typecheck prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  let fp := prog.toField PrimSpec.GF
  let hints := PrimSpec.primHints prog.enums
  match Aiur.Mutable.run fp (entryName 0) [.field (7 : PrimSpec.GF)] 5000 hints with
  | .error e => throw s!"eval failed: {repr e}"
  | .ok (.field v, _) =>
    if v == (14 : PrimSpec.GF) then pure 14 else throw s!"unexpected result: {repr v}"
  | .ok (other, _) => throw s!"unexpected non-field result: {repr other}"

#guard smokeDropAndEnsureUnique == .ok 14

end SmokeTest

end IxCCAiur.Mutable
