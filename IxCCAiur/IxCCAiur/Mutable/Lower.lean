import IxCCAiur.Mutable.Runtime
import IxCCAiur.Mutable.StarkFirOpt
import IxCC.Own.Plain.Program
import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Live
import Aiur.Mutable.Typecheck
import Aiur.Mutable.Eval

set_option autoImplicit false

/-! # Size-Class Perceus/FBIP `IxCC.Own.Plain → Aiur.Mutable` Lowering (`IxCCAiur.Mutable.Lower`)

Lowers a certified Perceus/FBIP ownership program (`IxCC.Own.Plain.Program`) into a
Mutable Aiur program (`Aiur.Mutable.MutProgram Nat`) with:
- **100% mutable heap pointers and slices (`MutPtr` / `MutSlice`)** — zero immutable `.store`
  or `.load` operations (`lowerOwnPlain_noImmutablePtrs`);
- **3-bucket size-class + arity-bucketed heap cells (`CellS/M/L`, `ObjBodyS/M/L`)** —
  small (arrays + arity 1..2), medium (arity 3..5), and large (arity ≥ 6) over a 3-bucket
  intrusive free list `fl : &mut (OptCellS, OptCellM, OptCellL)`;
- **Global zero-memoization (`noMemoize := true`)** — zero `QueryMap` hashmaps and zero
  timestamps for pure primitives (`lowerOwnPlain_noMemoize`), enabling recursive pure helpers
  (`p_gcd`, `p_pow`) alongside all 47 certified `PrimSpec` helpers (`lowerOwnPlain_hasPrims`);
- **Inlined hot 0-hint primitives & fast 32-bit bitwise ops** — inline `natBeq` (0 hints),
  inline `UInt32` masking (`(lo, 0)`), identity widening & `UInt64.ofNat`, and direct
  `p_land32`/`p_lor32`/`p_xor32` for `UInt8`/`UInt16`/`UInt32`;
- **In-place Perceus FBIP `reset`/`reuse` with cross-class fallback** — same-class reuse
  overwrites the cell in place (0 allocs, 0 free-list traffic); cross-class reuse returns the
  old cell to its own size-class free list and allocates in the target bucket without trapping;
- **Non-recursive join-point elimination, inlining & exact capture** — dead non-recursive JPs
  are dropped, single-use and small leaf multi-use non-recursive JPs are inlined directly at
  `.jmp` sites, and recursive / large JPs are lifted to top-level `mut fn j<fid>_<uid>` passing
  only the exact syntactically needed captured locals (`neededCapNames`, `filterVm`, `filterJenv`);
- **Certified DCE + Fail-closed Perceus producer cascade** (`compileFirToMutable`) — runs
  certified `dcePurePrimFir` before `Own.Plain.firHasArrPrim` and `checkOwnedAuto`, then lowers
  via `lowerOwnPlain` (`compileFirToMutable_checked`).
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCC.Fir (Var FunId JoinId Arg Rhs)
open IxCC.Key (CtorKey)

/-! ## Primitive Dispatch -/

/-- Supported 64-bit `Nat` primitives mapped to `(helperName, arity, isBoolResult)`. -/
def primInfo : IxCC.Lam.Prim → Except String (String × Nat × Bool)
  | .natAdd => pure ("p_add", 2, false)
  | .natSub => pure ("p_sub", 2, false)
  | .natMul => pure ("p_mul", 2, false)
  | .natPred => pure ("p_pred", 1, false)
  | .natDiv => pure ("p_div", 2, false)
  | .natMod => pure ("p_mod", 2, false)
  | .natPow => pure ("p_pow", 2, false)
  | .natGcd => pure ("p_gcd", 2, false)
  | .natBeq => pure ("p_beq", 2, true)
  | .natBle => pure ("p_ble", 2, true)
  | .natBlt => pure ("p_blt", 2, true)
  | .natLand => pure ("p_land", 2, false)
  | .natLor => pure ("p_lor", 2, false)
  | .natXor => pure ("p_xor", 2, false)
  | .natShl => pure ("p_shl", 2, false)
  | .natShr => pure ("p_shr", 2, false)
  | p => throw s!"primitive {p.name}: not supported"

/-- Supported list-model `ArrOp` primitives mapped to `(helperName, arity, needsFl)`. -/
def arrPrimInfo : IxCC.Src.ArrOp → Except String (String × Nat × Bool)
  | .empty => pure (rtArrEmptyName, 1, false)
  | .replicate => pure (rtArrReplicateName, 2, true)
  | .size => pure (rtArrSizeName, 1, false)
  | .get => pure (rtArrGetName, 2, false)
  | .set => pure (rtArrSetName, 3, true)
  | .push => pure (rtArrPushName, 2, true)
  | .pop => pure (rtArrPopName, 1, true)
  | .append => pure (rtArrAppendName, 2, true)
  | .extract => pure (rtArrExtractName, 3, true)
  | .copySlice => pure (rtArrCopySliceName, 5, true)
  | .ofList => pure (rtArrOfListName, 1, true)
  | .toList => pure (rtArrToListName, 1, true)
  | .toLimbs => throw "primitive natToLimbs: not supported"
  | .ofLimbs => throw "primitive natOfLimbs: not supported"

/-- Enforce `IxCC.Lam.wordSem` input range `< w.size` on limb pair `(loVar, hiVar)`. -/
def checkWidthE (w : IxCC.Src.Width) (loVar hiVar : String) (cont : MutExpr Nat) : MutExpr Nat :=
  match w with
  | .w8 => seqE (.call "p_check_w8" [varE loVar, varE hiVar]) cont
  | .w16 => seqE (.call "p_check_w16" [varE loVar, varE hiVar]) cont
  | .w32 => seqE (.call "p_check_w32" [varE loVar, varE hiVar]) cont
  | .w64 => cont

/-- Mask a 64-bit `(loExpr, hiExpr)` result modulo `w.size` and wrap into `Val::N`.
For `.w32`, drops `hiExpr` directly (`valNE loExpr (litE 0)`, 0 calls, 0 hints);
for `.w64`, wraps `(loExpr, hiExpr)` directly (0 calls, 0 hints). -/
def maskWidthE (w : IxCC.Src.Width) (loExpr hiExpr : MutExpr Nat) : MutExpr Nat :=
  match w with
  | .w8 =>
    .letValue (.tuple [.bind "_mlo", .bind "_mhi"])
      (.call "p_mask8" [loExpr, hiExpr]) (valNE (varE "_mlo") (varE "_mhi"))
  | .w16 =>
    .letValue (.tuple [.bind "_mlo", .bind "_mhi"])
      (.call "p_mask16" [loExpr, hiExpr]) (valNE (varE "_mlo") (varE "_mhi"))
  | .w32 => valNE loExpr (litE 0)
  | .w64 => valNE loExpr hiExpr

/-- Binary Stage-W1 word operation body over bound 64-bit limb variables `_alo`, `_ahi`,
`_blo`, `_bhi` (already verified `< w.size`, so `_ahi = _bhi = 0` when `w ≠ .w64`).
Uses fast single-limb `p_land32`/`p_lor32`/`p_xor32` for `UInt8`/`UInt16`/`UInt32`. -/
def wordBinBody (w : IxCC.Src.Width) : IxCC.Src.WordOp → Except String (MutExpr Nat)
  | .add =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_u64_add_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
      (maskWidthE w (varE "_rlo") (varE "_rhi"))
  | .sub =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_u64_sub_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
      (maskWidthE w (varE "_rlo") (varE "_rhi"))
  | .mul =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_u64_mul_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
      (maskWidthE w (varE "_rlo") (varE "_rhi"))
  | .div =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_div" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
      (valNE (varE "_rlo") (varE "_rhi"))
  | .mod =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_mod" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
      (valNE (varE "_rlo") (varE "_rhi"))
  | .land =>
    if w == .w64 then
      pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
        (.call "p_land" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
        (valNE (varE "_rlo") (varE "_rhi"))
    else
      pure <| letE "_rlo" (.call "p_land32" [varE "_alo", varE "_blo"])
        (valNE (varE "_rlo") (litE 0))
  | .lor =>
    if w == .w64 then
      pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
        (.call "p_lor" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
        (valNE (varE "_rlo") (varE "_rhi"))
    else
      pure <| letE "_rlo" (.call "p_lor32" [varE "_alo", varE "_blo"])
        (valNE (varE "_rlo") (litE 0))
  | .xor =>
    if w == .w64 then
      pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
        (.call "p_xor" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
        (valNE (varE "_rlo") (varE "_rhi"))
    else
      pure <| letE "_rlo" (.call "p_xor32" [varE "_alo", varE "_blo"])
        (valNE (varE "_rlo") (litE 0))
  | .shiftLeft =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_u64_shl_wrap"
        [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi", litE (w.bits - 1)])
      (maskWidthE w (varE "_rlo") (varE "_rhi"))
  | .shiftRight =>
    pure <| .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
      (.call "p_u64_shr_wrap"
        [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi", litE (w.bits - 1)])
      (valNE (varE "_rlo") (varE "_rhi"))
  | op => throw s!"primitive {op.leanName w}: not a supported binary word op"

/-! ## Lowering Context, Variable Maps, and Join-Point Analysis/State -/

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

/-- Constructor table indices `(nilIdx, consIdx)` for pinned `List.nil` (arity 0) and
`List.cons` (arity 2), excluding the reserved array key `.arr` (matching `IxCC.Fir.listCtors`). -/
def Cx.listIndices (cx : Cx) : Option (Nat × Nat) := do
  let nilK ← cx.F.known.listNil
  let consK ← cx.F.known.listCons
  if nilK == .arr || consK == .arr then none
  let (iNil, eNil) ← cx.ctorEntry? nilK
  let (iCons, eCons) ← cx.ctorEntry? consK
  if eNil.arity == 0 && eCons.arity == 2 then some (iNil, iCons) else none

/-- Map from Fir variables to fresh Mutable Aiur local names `l<n>`. -/
abbrev VarMap := List (Var × String)

/-- Map from `(x, key)` to the already-unpacked fresh Aiur field local names
`[f0, ..., f_{arity-1}]` bound by an enclosing `case x` or hoisted `.proj x key _`. -/
abbrev LoadedMap := List (Var × CtorKey × List String)

/-- Look up the cached unpacked field local name for `(x, key, i)` in `loaded`. -/
def lookupLoadedField (loaded : LoadedMap) (x : Var) (key : CtorKey) (i : Nat) : Option String :=
  match loaded.find? (fun e => e.1 == x && e.2.1 == key) with
  | some (_, _, fNames) => fNames[i]?
  | none => none

/-- Descriptor of a join point in lexical scope:
- `lifted`: lowered to top-level `mut fn j<fid>_<uid>(fl, capNames..., params...)`;
- `inlined`: non-recursive JP inlined at `.jmp` sites (`capNames` is retained so any nested
  lifted JP inside `k` still captures every local referenced by `bodyExpr`);
- `dead`: unreachable non-recursive JP (0 jump sites in `k`). -/
inductive JEntryL where
  | lifted (id : JoinId) (fnName : String) (capNames : List String) (paramCount : Nat)
  | inlined (id : JoinId) (capNames : List String) (paramNames : List String)
      (bodyExpr : MutExpr Nat)
  | dead (id : JoinId)
  deriving Repr, Inhabited

def JEntryL.id : JEntryL → JoinId
  | .lifted id _ _ _ => id
  | .inlined id _ _ _ => id
  | .dead id => id

def JEntryL.capNames : JEntryL → List String
  | .lifted _ _ cs _ => cs
  | .inlined _ cs _ _ => cs
  | .dead _ => []

/-- All Aiur local names currently live (in `vm` or captured by enclosing lifted/inlined JPs). -/
def liveNames (vm : VarMap) (jenv : List JEntryL) : List String :=
  (vm.map Prod.snd ++ jenv.flatMap JEntryL.capNames).eraseDups

/-- Extend `vm` with parameters pairwise left-to-right (matching `Own.bindAll`). -/
def bindVm (vm : VarMap) : List Var → List String → VarMap
  | x :: xs, nm :: nms => bindVm ((x, nm) :: vm) xs nms
  | _, _ => vm

/-- Bind freshly allocated join-point parameter names to jump argument expressions left-to-right. -/
def bindLets : List String → List (MutExpr Nat) → MutExpr Nat → MutExpr Nat
  | p :: ps, a :: as, body => letE p a (bindLets ps as body)
  | _, _, body => body

mutual

/-- Count free occurrences of `.jmp j _` inside `Own.Plain.Code`, respecting shadowing on inner
`.jp j' ...` (when `j' == j`, `j` is shadowed in `k`, and also in `body` when `isRec`). -/
def countJmp (j : JoinId) : IxCC.Own.Plain.Code → Nat
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k
  | .reuse _ _ _ _ _ k | .dropSlot _ k | .ensureUnique _ _ k => countJmp j k
  | .jp j' _ _ isRec body k =>
    if j' == j then
      if isRec then 0 else countJmp j body
    else
      countJmp j body + countJmp j k
  | .jmp j' _ => if j' == j then 1 else 0
  | .case _ alts d => countJmpAlts j alts + countJmpOpt j d
  | .ret _ | .tcall _ _ | .trap => 0

def countJmpAlts (j : JoinId) : List IxCC.Own.Plain.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countJmp j b + countJmpAlts j rest

def countJmpOpt (j : JoinId) : Option IxCC.Own.Plain.Code → Nat
  | none => 0
  | some c => countJmp j c

end

/-- True iff `c` is a small leaf continuation with no `.jp` or `.case` (allowing `act`,
`dropSlot`, `ret`, `tcall`, `jmp`, `trap`, and at most 3 `bind`/`ensureUnique`/`reset`/`reuse`
steps within `fuel`), safe to consider for multi-use inlining. -/
def isTinyLeafCode (fuel : Nat := 6) : IxCC.Own.Plain.Code → Bool
  | .ret _ | .tcall _ _ | .jmp _ _ | .trap => true
  | .act _ k | .dropSlot _ k =>
    match fuel with
    | 0 => false
    | f + 1 => isTinyLeafCode f k
  | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .ensureUnique _ _ k =>
    match fuel with
    | 0 | 1 => false
    | f + 2 => isTinyLeafCode f k
  | .jp .. | .case .. => false

mutual

/-- True iff `c` contains a nested `.jp` declaration. -/
def codeHasJp : IxCC.Own.Plain.Code → Bool
  | .jp .. => true
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k
  | .reuse _ _ _ _ _ k | .dropSlot _ k | .ensureUnique _ _ k => codeHasJp k
  | .case _ alts d => altsHasJp alts || optHasJp d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHasJp : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasJp b || altsHasJp rest

def optHasJp : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => codeHasJp c

end

mutual

/-- True iff `c` contains a `.proj z key _` reachable along the same `LoadedMap`-preserving
path (before `z` is shadowed or any mutating / clearing operation resets `loaded`). -/
def codeProjectsKeyBeforeMut (z : Var) (key : CtorKey) : IxCC.Own.Plain.Code → Bool
  | .act (.inc _ _) k => codeProjectsKeyBeforeMut z key k
  | .act (.dec _) _ => false
  | .bind x r k =>
    match r with
    | .proj y k' _ =>
      (y == z && k' == key) || (x != z && codeProjectsKeyBeforeMut z key k)
    | .arg _ | .ctor _ _ =>
      x != z && codeProjectsKeyBeforeMut z key k
    | .prim (.arr _) _ | .call _ _ => false
    | .prim _ _ =>
      x != z && codeProjectsKeyBeforeMut z key k
  | .jp _ _ _ _ _ k => codeProjectsKeyBeforeMut z key k
  | .case _ alts d =>
    altsProjectsKeyBeforeMut z key alts || optProjectsKeyBeforeMut z key d
  | .reset .. | .reuse .. | .dropSlot .. | .ensureUnique ..
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsProjectsKeyBeforeMut (z : Var) (key : CtorKey) : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest =>
    codeProjectsKeyBeforeMut z key b || altsProjectsKeyBeforeMut z key rest

def optProjectsKeyBeforeMut (z : Var) (key : CtorKey) : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => codeProjectsKeyBeforeMut z key c

end

/-- Variables referenced by a single Fir argument. -/
def argUsedVars : Arg → List Var
  | .var x => [x]
  | .lit _ | .erased => []

/-- Variables referenced by a Fir RHS expression. -/
def rhsUsedVars : Rhs → List Var
  | .arg a => argUsedVars a
  | .ctor _ as | .prim _ as | .call _ as => as.flatMap argUsedVars
  | .proj x _ _ => [x]

/-- Variables referenced by an `Own.Plain` ownership action. -/
def actUsedVars : IxCC.Own.Plain.Action → List Var
  | .inc x _ | .dec x => [x]

private def addNeededVar (vm : VarMap) (boundVars : List Var) (x : Var) : List String :=
  if boundVars.contains x then []
  else match vm.lookup x with
    | some nm => [nm]
    | none => []

mutual

/-- Collect every local name from outer `vm` / `jenv` syntactically needed free in `Code`,
respecting variable/join-point shadowing and skipping dead non-recursive inner join points. -/
def codeNeededNames (vm : VarMap) (jenv : List JEntryL)
    (boundVars : List Var) (boundJps : List JoinId) : IxCC.Own.Plain.Code → List String
  | .act a k =>
    (actUsedVars a |>.flatMap (addNeededVar vm boundVars)) ++
      codeNeededNames vm jenv boundVars boundJps k
  | .bind x r k =>
    (rhsUsedVars r |>.flatMap (addNeededVar vm boundVars)) ++
      codeNeededNames vm jenv (x :: boundVars) boundJps k
  | .reset _ x _ _ _ k =>
    addNeededVar vm boundVars x ++
      codeNeededNames vm jenv boundVars boundJps k
  | .reuse x _ _ as _ k =>
    (as.flatMap argUsedVars |>.flatMap (addNeededVar vm boundVars)) ++
      codeNeededNames vm jenv (x :: boundVars) boundJps k
  | .dropSlot _ k =>
    codeNeededNames vm jenv boundVars boundJps k
  | .ensureUnique dst src k =>
    addNeededVar vm boundVars src ++
      codeNeededNames vm jenv (dst :: boundVars) boundJps k
  | .jp j' ps' _ isRec' b' k' =>
    if !isRec' && countJmp j' k' == 0 then
      codeNeededNames vm jenv boundVars (j' :: boundJps) k'
    else
      codeNeededNames vm jenv (ps' ++ boundVars)
        (if isRec' then j' :: boundJps else boundJps) b' ++
        codeNeededNames vm jenv boundVars (j' :: boundJps) k'
  | .jmp j' as =>
    (as.flatMap argUsedVars |>.flatMap (addNeededVar vm boundVars)) ++
      (if boundJps.contains j' then []
       else match jenv.find? (·.id == j') with
         | some ji => ji.capNames
         | none => [])
  | .case x alts d =>
    addNeededVar vm boundVars x ++
      altsNeededNames vm jenv boundVars boundJps alts ++
      optNeededNames vm jenv boundVars boundJps d
  | .ret a => argUsedVars a |>.flatMap (addNeededVar vm boundVars)
  | .tcall _ as => as.flatMap argUsedVars |>.flatMap (addNeededVar vm boundVars)
  | .trap => []

def altsNeededNames (vm : VarMap) (jenv : List JEntryL)
    (boundVars : List Var) (boundJps : List JoinId) : List IxCC.Own.Plain.Alt → List String
  | [] => []
  | .mk _ b :: rest =>
    codeNeededNames vm jenv boundVars boundJps b ++
      altsNeededNames vm jenv boundVars boundJps rest

def optNeededNames (vm : VarMap) (jenv : List JEntryL)
    (boundVars : List Var) (boundJps : List JoinId) : Option IxCC.Own.Plain.Code → List String
  | none => []
  | some c => codeNeededNames vm jenv boundVars boundJps c

end

/-- Exact duplicate-free list of outer local names from `liveNames vm jenv` actually needed by
a join point `j` with parameters `ps` and body `body`. -/
def neededCapNames (vm : VarMap) (jenv : List JEntryL) (ps : List Var) (j : JoinId)
    (isRec : Bool) (body : IxCC.Own.Plain.Code) : List String :=
  let used := (codeNeededNames vm jenv ps (if isRec then [j] else []) body).eraseDups
  (liveNames vm jenv).filter (used.contains ·)

/-- Fail-closed restriction of `vm`: keep only unshadowed bindings whose local name lies in
`capNames` (never uncovering an older shadowed binding). -/
def filterVm (vm : VarMap) (capNames : List String) : VarMap :=
  vm.filter fun (x, nm) => capNames.contains nm && vm.lookup x == some nm

/-- Fail-closed restriction of `jenv`: keep each entry whose captured names all lie in `capNames`
and replace every other entry with `.dead ji.id` (preserving lexical stack alignment and shadowing). -/
def filterJenv (jenv : List JEntryL) (capNames : List String) : List JEntryL :=
  jenv.map fun ji =>
    if ji.capNames.all (capNames.contains ·) then ji else .dead ji.id

mutual

/-- Structural AST node count of a `MutExpr Nat`, used to bound multi-use JP inlining against
exponential duplication through nested inlined `.jmp` chains. -/
def mutExprSize : MutExpr Nat → Nat
  | .literal _ | .var _ => 1
  | .tuple items | .construct _ _ items | .call _ items => 1 + mutExprListSize items
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v
  | .neg v | .hint _ v _ => 1 + mutExprSize v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      1 + mutExprSize v + mutExprSize b
  | .sliceWrite a b c | .sliceSub a b c =>
      1 + mutExprSize a + mutExprSize b + mutExprSize c
  | .matchValue s arms => 1 + mutExprSize s + mutArmListSize arms

def mutExprListSize : List (MutExpr Nat) → Nat
  | [] => 0
  | e :: es => mutExprSize e + mutExprListSize es

def mutArmListSize : List (MutPattern Nat × MutExpr Nat) → Nat
  | [] => 0
  | (_, e) :: rest => mutExprSize e + mutArmListSize rest

end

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

/-- Distinct non-zero payload arities among `alts` eligible for unpacked-field caching
(excluding `Nat.succ` and `Nat.zero`, whose values dispatch via `Val::N` rather than heap cells). -/
def collectAltArities (cx : Cx) (alts : List IxCC.Own.Plain.Alt) : List Nat :=
  (alts.filterMap fun (.mk k _) =>
    if cx.F.known.natSucc == some k || cx.F.known.natZero == some k then none
    else match cx.ctorEntry? k with
      | some (_, entry) => if entry.arity > 0 then some entry.arity else none
      | none => none).eraseDups

/-- Allocate one shared list of `a` fresh locals for each distinct payload arity `a` in `case`. -/
def allocArityLocals : List Nat → LowerM (List (Nat × List String))
  | [] => pure []
  | a :: rest => do
    let fNames ← freshLocals a
    let tail ← allocArityLocals rest
    return (a, fNames) :: tail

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
    if n < natLimit then pure (litU64E n)
    else throw s!"literal {n} >= 2^64"
  | .lit (.str _) => throw "string literals are not supported in Mutable backend"
  | .erased => pure valEE

def argsE (vm : VarMap) (as : List Arg) : Except String (List (MutExpr Nat)) :=
  as.mapM (argE vm)

def projE (cx : Cx) (ny : String) (key : CtorKey) (i : Nat) : MutExpr Nat :=
  let natArm : List (MutPattern Nat × MutExpr Nat) :=
    if cx.F.known.natSucc == some key && i == 0 then
      [(pValN (.bind "_lo") (.bind "_hi"),
        .matchValue (.tuple [varE "_lo", varE "_hi"]) [
          (.tuple [.literal 0, .literal 0], trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard,
            .letValue (.tuple [.bind "_plo", .bind "_phi"])
              (.call "p_pred" [varE "_lo", varE "_hi"])
              (valNE (varE "_plo") (varE "_phi")))
        ])]
    else []
  let tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        let sc := sizeClassOfArity entry.arity
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        [(pValPtrOf sc (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf sc .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFreeOf sc .wildcard, trapValE "proj: freed cell")
          ])]
      else []
    | none => []
  let arms := natArm ++ tableArm
  if arms.isEmpty then trapValE "proj: missing field"
  else .matchValue (varE ny) (arms ++ [(.wildcard, trapValE "proj: invalid value")])

/-- Lower a Stage-W1 fixed-width word primitive (`.word w op`), rejecting decisions and
limb ops fail-closed, enforcing `IxCC.Lam.wordSem` width bounds, and masking outputs. -/
def wordPrimE (vm : VarMap) (w : IxCC.Src.Width) (op : IxCC.Src.WordOp) (args : List Arg) :
    Except String (MutExpr Nat) := do
  if op.isDecision || op.isLimb then
    throw s!"primitive {op.leanName w}: not supported"
  unless args.length == op.arity do
    throw s!"primitive {op.leanName w}: expected {op.arity} args, got {args.length}"
  let argEs ← argsE vm args
  match op, argEs with
  | .ofNat, [ae] =>
    return .matchValue ae [
      (pValN (.bind "_alo") (.bind "_ahi"), maskWidthE w (varE "_alo") (varE "_ahi")),
      (.wildcard, trapValE "word: expected Nat")
    ]
  | .toNat, [ae] =>
    return .matchValue ae [
      (pValN (.bind "_alo") (.bind "_ahi"),
        checkWidthE w "_alo" "_ahi" (valNE (varE "_alo") (varE "_ahi"))),
      (.wildcard, trapValE "word: expected Nat")
    ]
  | .convert w', [ae] =>
    let body :=
      if w.bits ≤ w'.bits then valNE (varE "_alo") (varE "_ahi")
      else maskWidthE w' (varE "_alo") (varE "_ahi")
    return .matchValue ae [
      (pValN (.bind "_alo") (.bind "_ahi"), checkWidthE w "_alo" "_ahi" body),
      (.wildcard, trapValE "word: expected Nat")
    ]
  | .complement, [ae] =>
    let maskLo := (w.size - 1) % limbLimit
    let maskHi := (w.size - 1) / limbLimit
    return .matchValue ae [
      (pValN (.bind "_alo") (.bind "_ahi"),
        checkWidthE w "_alo" "_ahi" <|
        .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
          (.call "p_xor" [varE "_alo", varE "_ahi", litE maskLo, litE maskHi])
          (valNE (varE "_rlo") (varE "_rhi"))),
      (.wildcard, trapValE "word: expected Nat")
    ]
  | .neg, [ae] =>
    return .matchValue ae [
      (pValN (.bind "_alo") (.bind "_ahi"),
        checkWidthE w "_alo" "_ahi" <|
        .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
          (.call "p_u64_sub_wrap" [litE 0, litE 0, varE "_alo", varE "_ahi"])
          (maskWidthE w (varE "_rlo") (varE "_rhi"))),
      (.wildcard, trapValE "word: expected Nat")
    ]
  | op, [ae, be] =>
    let body ← wordBinBody w op
    return .matchValue (.tuple [ae, be]) [
      (.tuple [pValN (.bind "_alo") (.bind "_ahi"), pValN (.bind "_blo") (.bind "_bhi")],
        checkWidthE w "_alo" "_ahi" (checkWidthE w "_blo" "_bhi" body)),
      (.wildcard, trapValE "word: expected Nat pair")
    ]
  | _, _ => throw s!"primitive {op.leanName w}: internal arity mismatch"

def primE (cx : Cx) (vm : VarMap) (op : IxCC.Lam.Prim) (args : List Arg) :
    Except String (MutExpr Nat) :=
  match op with
  | .word w wop => wordPrimE vm w wop args
  | .arr aop => do
    let (fnName, arity, needsFl) ← arrPrimInfo aop
    unless args.length == arity do
      throw s!"primitive {aop.name}: expected {arity} args, got {args.length}"
    let argEs ← argsE vm args
    return .call fnName (if needsFl then varE flParamName :: argEs else argEs)
  | .natBeq => do
    unless args.length == 2 do
      throw s!"primitive {op.name}: expected 2 args, got {args.length}"
    let some (trueIdx, falseIdx) := cx.boolIndices
      | throw s!"primitive {op.name}: Bool pins missing or non-nullary"
    let argEs ← argsE vm args
    match argEs with
    | [ae, be] =>
      return .matchValue (.tuple [ae, be]) [
        (.tuple [pValN (.bind "_alo") (.bind "_ahi"),
                 pValN (.bind "_blo") (.bind "_bhi")],
          .matchValue (.tuple [subE (varE "_alo") (varE "_blo"),
                               subE (varE "_ahi") (varE "_bhi")]) [
            (.tuple [.literal 0, .literal 0], valC0E (litE trueIdx)),
            (.wildcard, valC0E (litE falseIdx))
          ]),
        (.wildcard, trapValE "prim: expected Nat pair")
      ]
    | _ => throw s!"primitive {op.name}: internal arity mismatch"
  | _ => do
    let (fnName, arity, isBool) ← primInfo op
    unless args.length == arity do
      throw s!"primitive {op.name}: expected {arity} args, got {args.length}"
    let argEs ← argsE vm args
    match arity, isBool, argEs with
    | 1, false, [ae] =>
      return .matchValue ae [
        (pValN (.bind "_alo") (.bind "_ahi"),
          .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
            (.call fnName [varE "_alo", varE "_ahi"])
            (valNE (varE "_rlo") (varE "_rhi"))),
        (.wildcard, trapValE "prim: expected Nat")
      ]
    | 2, false, [ae, be] =>
      return .matchValue (.tuple [ae, be]) [
        (.tuple [pValN (.bind "_alo") (.bind "_ahi"), pValN (.bind "_blo") (.bind "_bhi")],
          .letValue (.tuple [.bind "_rlo", .bind "_rhi"])
            (.call fnName [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])
            (valNE (varE "_rlo") (varE "_rhi"))),
        (.wildcard, trapValE "prim: expected Nat pair")
      ]
    | 2, true, [ae, be] =>
      let some (trueIdx, falseIdx) := cx.boolIndices
        | throw s!"primitive {op.name}: Bool pins missing or non-nullary"
      return .matchValue (.tuple [ae, be]) [
        (.tuple [pValN (.bind "_alo") (.bind "_ahi"), pValN (.bind "_blo") (.bind "_bhi")],
          .matchValue (.call fnName [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"]) [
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
    unless as.length == entry.arity && c.arity == entry.arity &&
        IxCC.Fir.CtorInfo.ofKey cx.F.ctors c.key == some c do
      throw s!"ctor {bodyCtorName idx}: arity or constructor metadata mismatch"
    if c.fieldless then
      return valC0E (litE idx)
    else
      let aes ← argsE vm as
      let sc := sizeClassOfArity entry.arity
      return valPtrOfE sc (.call (rtAllocCellNameOf sc)
        [varE flParamName, bodyArityE sc entry.arity (litE idx) aes])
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
`IxCC.Own.Plain.evalResetMask`. Writes `Cell<sc>::Live(1, ObjBody<sc>::Shell)` before dropping
dead fields and returns `OptCell::Some<sc>(_p)` on the unique path. -/
def resetE (cx : Cx) (nx : String) (ctor : IxCC.Fir.CtorInfo)
    (fields : List (Option Var)) (uniq : Bool) : Except String (MutExpr Nat) := do
  let some (idx, entry) := cx.ctorEntry? ctor.key
    | throw "reset: constructor not in constructor table"
  unless entry.arity > 0 && ctor.arity == entry.arity && fields.length == entry.arity &&
      IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key == some ctor do
    throw s!"reset {bodyCtorName idx}: arity or constructor metadata mismatch"
  let sc := sizeClassOfArity entry.arity
  let fNames := fieldPatNames entry.arity
  let shellBody := bodyShellOfE sc
  let deadDecs := (fNames.zip fields).filterMap fun (fnm, opt) =>
    if opt.isNone then some (.call rtRcDecName [varE flParamName, varE fnm]) else none
  let liveIncs := (fNames.zip fields).filterMap fun (fnm, opt) =>
    if opt.isSome then some (.call rtRcIncName [varE fnm, litE 1]) else none
  if uniq then
    let onUnique :=
      .matchValue (varE "_body") [
        (pBodyArity sc entry.arity (.literal idx) (fieldPats entry.arity),
          seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) shellBody)) <|
          seqExprs deadDecs (optSomeSlotOfE sc (varE "_p"))),
        (.wildcard, trapOptCellE "reset: constructor mismatch")
      ]
    return .matchValue (varE nx) [
      (pValPtrOf sc (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLiveOf sc (.bind "_rc") (.bind "_body"),
            .matchValue (varE "_rc") [
              (.literal 1, onUnique),
              (.wildcard, trapOptCellE "reset: non-unique cell on static unique reset")
            ]),
          (pCellFreeOf sc .wildcard, trapOptCellE "reset: freed cell")
        ]),
      (.wildcard, trapOptCellE "reset: non-pointer on static unique reset")
    ]
  else
    let onLive :=
      .matchValue (varE "_body") [
        (pBodyArity sc entry.arity (.literal idx) (fieldPats entry.arity),
          .matchValue (varE "_rc") [
            (.literal 0, trapOptCellE "reset: zero rc"),
            (.literal 1,
              seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) shellBody)) <|
              seqExprs deadDecs (optSomeSlotOfE sc (varE "_p"))),
            (.wildcard,
              seqExprs liveIncs <|
              .matchValue (.read (varE "_p")) [
                (pCellLiveOf sc (.bind "_rc1") (.bind "_body1"),
                  .matchValue (varE "_rc1") [
                    (.literal 0, trapOptCellE "reset: zero rc1"),
                    (.literal 1, trapOptCellE "reset: rc1 dropped to 1"),
                    (.wildcard,
                      seqE (.write (varE "_p")
                        (cellLiveOfE sc (subE (varE "_rc1") (litE 1)) (varE "_body1"))) <|
                      optNoneE)
                  ]),
                (pCellFreeOf sc .wildcard, trapOptCellE "reset: freed cell after inc")
              ])
          ]),
        (.wildcard, trapOptCellE "reset: constructor mismatch")
      ]
    let nonPtrArm :=
      if IxCC.Own.Plain.fieldsMask fields == 0 then optNoneE
      else trapOptCellE "reset: non-pointer with live fields"
    return .matchValue (varE nx) [
      (pValPtrOf sc (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLiveOf sc (.bind "_rc") (.bind "_body"), onLive),
          (pCellFreeOf sc .wildcard, trapOptCellE "reset: freed cell")
        ]),
      (.wildcard, nonPtrArm)
    ]

/-- Single `OptCell` arm for `reuseE` when the target cell has size class `sc`. -/
def reuseSlotClassArm (sc other : SizeClass) : MutPattern Nat × MutExpr Nat :=
  if other == sc then
    (pOptSomeSlotOf sc (.bind "_p"),
      seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) (varE "_body"))) <|
      valPtrOfE sc (varE "_p"))
  else
    (pOptSomeSlotOf other (.bind "_p"),
      seqE (.call (rtFreePushNameOf other) [varE flParamName, varE "_p"]) <|
      valPtrOfE sc (.call (rtAllocCellNameOf sc) [varE flParamName, varE "_body"]))

/-- Lower `.reuse x s ctor args uniq` specialized to the statically known size class `scReset`
of reset slot `s`, matching `HeapModel.PhysState.reuseSlot`: emits ONLY the single reachable
`OptCell::Some<scReset>` arm (in-place overwrite when `scReset == sc`, or `rt_free_push` +
`rt_alloc_cell` when `scReset ≠ sc`), the `OptCell::None` arm, and a fail-closed trap wildcard
for the two unreachable size-class variants. -/
def reuseE (cx : Cx) (vm : VarMap) (s : Nat) (scReset : SizeClass) (ctor : IxCC.Fir.CtorInfo)
    (args : List Arg) (uniq : Bool) : Except String (MutExpr Nat) := do
  let some (idx, entry) := cx.ctorEntry? ctor.key
    | throw "reuse: constructor not in constructor table"
  unless entry.arity > 0 && ctor.arity == entry.arity && args.length == entry.arity &&
      IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key == some ctor do
    throw s!"reuse {bodyCtorName idx}: arity or constructor metadata mismatch"
  let aes ← argsE vm args
  let sc := sizeClassOfArity entry.arity
  let noneArm :=
    if uniq then trapValE "reuse: empty static unique slot"
    else valPtrOfE sc (.call (rtAllocCellNameOf sc) [varE flParamName, varE "_body"])
  return letE "_body" (bodyArityE sc entry.arity (litE idx) aes) <|
    .matchValue (varE (slotName s)) [
      reuseSlotClassArm sc scReset,
      (pOptNone, noneArm),
      (.wildcard, trapValE "reuse: unexpected slot class")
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

/-- Payload constructor entries `(arity, idx, body)` for size class `sc` in source order. -/
def bodyEntriesFor (cx : Cx) (sc : SizeClass) :
    List (CtorKey × MutExpr Nat) → List (Nat × Nat × MutExpr Nat)
  | [] => []
  | (k, body) :: rest =>
    let tail := bodyEntriesFor cx sc rest
    match cx.ctorEntry? k with
    | some (idx, entry) =>
      if entry.arity > 0 && sizeClassOfArity entry.arity == sc then
        (entry.arity, idx, body) :: tail
      else tail
    | none => tail

/-- Arity-grouped payload constructor match arms for size class `sc`: each distinct arity `a`
emits one outer 1-test `ObjBody<sc>::A<a>(_cidx, f0, ..., f_{a-1})` pattern binding the shared
unpacked field locals from `arityNames` (or wildcards if absent), dispatching to an inner
1-test `_cidx` switch over all constructors of arity `a` (eliminating 2-test `BranchMulti`
chains). -/
def bodyArmsFor (cx : Cx) (sc : SizeClass) (arityNames : List (Nat × List String))
    (fallback : MutExpr Nat) (xs : List (CtorKey × MutExpr Nat)) :
    List (MutPattern Nat × MutExpr Nat) :=
  let entries := bodyEntriesFor cx sc xs
  let arities := (entries.map Prod.fst).eraseDups
  arities.map fun a =>
    let group := entries.filter (·.1 == a)
    let fieldPats : List (MutPattern Nat) :=
      match arityNames.lookup a with
      | some fNames =>
        if fNames.length == a then fNames.map .bind
        else List.replicate a .wildcard
      | none => List.replicate a .wildcard
    let cidxArms :=
      group.map (fun (_, idx, body) => (MutPattern.literal idx, body)) ++
        [(.wildcard, fallback)]
    (pBodyArity sc a (.bind "_cidx") fieldPats,
      .matchValue (varE "_cidx") cidxArms)

/-- Lower `.case x alts dflt` dispatching over `Val::N`, `Val::C0`, `Val::Arr0`, `Val::PS`,
`Val::PM`, `Val::PL`, and `Val::E`. Omits unused size-class RAM reads, groups payload arms
by arity into nested 1-test switches binding shared unpacked field locals (`arityNames`), and
collapses inactive `Val` variants into a single trailing wildcard fallback arm while preserving
`Val::E` traps. -/
def caseE (cx : Cx) (nx : String) (arityNames : List (Nat × List String))
    (alts : List (CtorKey × MutExpr Nat)) (dflt : Option (MutExpr Nat)) : MutExpr Nat :=
  let firsts := firstPerKey [] alts
  let fallback := dflt.getD (trapValE "case: no matching alternative")
  let pickNat : Option CtorKey → MutExpr Nat
    | some k => ((firsts.find? (·.1 == k)).map Prod.snd).getD fallback
    | none => trapValE "case: unpinned Nat literal"
  let hasArrAlt : Bool := firsts.any (·.1 == .arr)
  let arrArm : MutExpr Nat :=
    ((firsts.find? (·.1 == .arr)).map Prod.snd).getD fallback
  let needNatArm : Bool :=
    match cx.F.known.natZero, cx.F.known.natSucc with
    | some kz, some ks => firsts.any (·.1 == kz) || firsts.any (·.1 == ks)
    | _, _ => true
  let natArms : List (MutPattern Nat × MutExpr Nat) :=
    if needNatArm then
      [(pValN (.bind "_lo") (.bind "_hi"),
        .matchValue (.tuple [varE "_lo", varE "_hi"]) [
          (.tuple [.literal 0, .literal 0], pickNat cx.F.known.natZero),
          (.wildcard, pickNat cx.F.known.natSucc)
        ])]
    else []
  let c0s := c0Arms cx firsts
  let c0ArmList : List (MutPattern Nat × MutExpr Nat) :=
    if c0s.isEmpty then []
    else [(pValC0 (.bind "_t"), .matchValue (varE "_t") (c0s ++ [(.wildcard, fallback)]))]
  let arr0ArmList : List (MutPattern Nat × MutExpr Nat) :=
    if hasArrAlt then [(pValArr0, arrArm)] else []
  let sArms := bodyArmsFor cx .small arityNames fallback firsts
  let psArmList : List (MutPattern Nat × MutExpr Nat) :=
    if sArms.isEmpty && !hasArrAlt then []
    else
      let arrTail : List (MutPattern Nat × MutExpr Nat) :=
        if hasArrAlt then [(pBodyArr .wildcard .wildcard, arrArm)] else []
      [(pValPS (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLiveOf .small .wildcard (.bind "_body"),
            .matchValue (varE "_body")
              (sArms ++ arrTail ++
                [(pBodyShellOf .small, trapValE "case: reset shell"),
                 (.wildcard, fallback)])),
          (pCellFreeOf .small .wildcard, trapValE "case: freed cell")
        ])]
  let mArms := bodyArmsFor cx .medium arityNames fallback firsts
  let pmArmList : List (MutPattern Nat × MutExpr Nat) :=
    if mArms.isEmpty then []
    else
      [(pValPM (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLiveOf .medium .wildcard (.bind "_body"),
            .matchValue (varE "_body")
              (mArms ++
                [(pBodyShellOf .medium, trapValE "case: reset shell"),
                 (.wildcard, fallback)])),
          (pCellFreeOf .medium .wildcard, trapValE "case: freed cell")
        ])]
  let lArms := bodyArmsFor cx .large arityNames fallback firsts
  let plArmList : List (MutPattern Nat × MutExpr Nat) :=
    if lArms.isEmpty then []
    else
      [(pValPL (.bind "_p"),
        .matchValue (.read (varE "_p")) [
          (pCellLiveOf .large .wildcard (.bind "_body"),
            .matchValue (varE "_body")
              (lArms ++
                [(pBodyShellOf .large, trapValE "case: reset shell"),
                 (.wildcard, fallback)])),
          (pCellFreeOf .large .wildcard, trapValE "case: freed cell")
        ])]
  .matchValue (varE nx)
    ((pValE, trapValE "case: erased value") ::
      natArms ++ c0ArmList ++ arr0ArmList ++ psArmList ++ pmArmList ++ plArmList ++
      [(.wildcard, fallback)])

/-! ## Lowering `Own.Plain.Code` -/

mutual

def codeE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) :
    IxCC.Own.Plain.Code → LowerM (MutExpr Nat)
  | .act (.inc x n) k => do
    let some nx := vm.lookup x | liftExcept (throw s!"inc: unbound variable {x}")
    unless n < rcLimit do liftExcept (throw s!"inc: count {n} >= 2^31")
    let ke ← codeE cx fid vm jenv activeSlots loaded k
    return seqE (.call rtRcIncName [varE nx, litE n]) ke
  | .act (.dec x) k => do
    let some nx := vm.lookup x | liftExcept (throw s!"dec: unbound variable {x}")
    let ke ← codeE cx fid vm jenv activeSlots [] k
    return seqE (.call rtRcDecName [varE flParamName, varE nx]) ke
  | .bind x r k => do
    match r with
    | .proj z key i =>
      match lookupLoadedField loaded z key i with
      | some fnm =>
        let nx ← freshLocal
        let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots (loaded.filter (·.1 != x)) k
        return letE nx (varE fnm) ke
      | none =>
        let some nz := vm.lookup z | liftExcept (throw s!"proj: unbound variable {z}")
        match cx.ctorEntry? key with
        | some (idx, entry) =>
          if x != z && cx.F.known.natSucc != some key &&
              entry.arity > 0 && i < entry.arity && codeProjectsKeyBeforeMut z key k then
            let sc := sizeClassOfArity entry.arity
            let fNames ← freshLocals entry.arity
            let nx ← freshLocal
            let loaded' := (z, key, fNames) :: loaded.filter (·.1 != x)
            let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots loaded' k
            let fi := fNames[i]?.getD "_v"
            return .matchValue (varE nz) [
              (pValPtrOf sc (.bind "_p"),
                .matchValue (.read (varE "_p")) [
                  (pCellLiveOf sc .wildcard (.bind "_body"),
                    .matchValue (varE "_body") [
                      (pBodyArity sc entry.arity (.literal idx) (fNames.map .bind),
                        letE nx (varE fi) ke),
                      (.wildcard, trapValE "proj: constructor mismatch")
                    ]),
                  (pCellFreeOf sc .wildcard, trapValE "proj: freed cell")
                ]),
              (.wildcard, trapValE "proj: invalid value")
            ]
          else
            let nx ← freshLocal
            let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots (loaded.filter (·.1 != x)) k
            return letE nx (projE cx nz key i) ke
        | none =>
          let nx ← freshLocal
          let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots (loaded.filter (·.1 != x)) k
          return letE nx (projE cx nz key i) ke
    | _ =>
      let re ← liftExcept (rhsE cx vm r)
      let nx ← freshLocal
      let loaded' : LoadedMap :=
        match r with
        | .call _ _ | .prim (.arr _) _ => []
        | _ => loaded.filter (·.1 != x)
      let ke ← codeE cx fid ((x, nx) :: vm) jenv activeSlots loaded' k
      return letE nx re ke
  | .reset s x ctor fields uniq k => do
    let some nx := vm.lookup x | liftExcept (throw s!"reset: unbound variable {x}")
    let re ← liftExcept (resetE cx nx ctor fields uniq)
    let ke ← codeE cx fid vm jenv ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] k
    return letE (slotName s) re ke
  | .reuse x s ctor args uniq k => do
    let some scReset := activeSlots.lookup s
      | liftExcept (throw s!"reuse: slot {s} is not active")
    let re ← liftExcept (reuseE cx vm s scReset ctor args uniq)
    let nx ← freshLocal
    let ke ← codeE cx fid ((x, nx) :: vm) jenv (activeSlots.filter (·.1 != s)) [] k
    return letE nx re ke
  | .dropSlot s k => do
    unless (activeSlots.lookup s).isSome do
      liftExcept (throw s!"dropSlot: slot {s} is not active")
    let ke ← codeE cx fid vm jenv (activeSlots.filter (·.1 != s)) [] k
    return seqE (.call rtDropSlotName [varE flParamName, varE (slotName s)]) ke
  | .ensureUnique dst src k => do
    let some nsrc := vm.lookup src | liftExcept (throw s!"ensureUnique: unbound variable {src}")
    let ndst ← freshLocal
    let ke ← codeE cx fid ((dst, ndst) :: vm) jenv activeSlots [] k
    return letE ndst (.call rtEnsureUniqueName [varE flParamName, varE nsrc]) ke
  | .jp j ps _captured isRec body k => do
    let uses := if isRec then 999 else countJmp j k
    if !isRec && uses == 0 then
      codeE cx fid vm (.dead j :: jenv) activeSlots loaded k
    else
      let capNames := neededCapNames vm jenv ps j isRec body
      if !isRec && (uses == 1 || (uses ≤ 2 && !codeHasJp body) ||
          (uses ≤ 4 && isTinyLeafCode 6 body)) then
        let paramNames ← freshLocals ps.length
        let bodyVm := bindVm (filterVm vm capNames) ps paramNames
        let bodyJenv := filterJenv jenv capNames
        let bodyExpr ← codeE cx fid bodyVm bodyJenv [] [] body
        let sizeLimit := if uses ≤ 2 && !codeHasJp body then 80 else 64
        if uses == 1 || mutExprSize bodyExpr ≤ sizeLimit then
          codeE cx fid vm (.inlined j capNames paramNames bodyExpr :: jenv) activeSlots loaded k
        else
          let uid ← freshJp
          let jpName := jpFunName fid uid
          let ji : JEntryL := .lifted j jpName capNames ps.length
          emitLifted {
            name := jpName
            params := (flParamName, mutFreeListsTy) :: (capNames ++ paramNames).map (·, valTy)
            result := valTy
            body := bodyExpr
            isMutable := true
          }
          codeE cx fid vm (ji :: jenv) activeSlots loaded k
      else
        let uid ← freshJp
        let jpName := jpFunName fid uid
        let paramNames ← freshLocals ps.length
        let ji : JEntryL := .lifted j jpName capNames ps.length
        let bodyVm := bindVm (filterVm vm capNames) ps paramNames
        let bodyJenv :=
          let base := filterJenv jenv capNames
          if isRec then ji :: base else base
        let bodyExpr ← codeE cx fid bodyVm bodyJenv [] [] body
        emitLifted {
          name := jpName
          params := (flParamName, mutFreeListsTy) :: (capNames ++ paramNames).map (·, valTy)
          result := valTy
          body := bodyExpr
          isMutable := true
        }
        codeE cx fid vm (ji :: jenv) activeSlots loaded k
  | .jmp j as => do
    let some ji := jenv.find? (·.id == j) | liftExcept (throw s!"jmp: unbound join point {j}")
    match ji with
    | .dead _ => liftExcept (throw s!"jmp: dead join point {j}")
    | .inlined _ _ paramNames bodyExpr =>
      unless as.length == paramNames.length do
        liftExcept (throw s!"jmp: join point {j} arity mismatch")
      let argExprs ← liftExcept (argsE vm as)
      return bindLets paramNames argExprs bodyExpr
    | .lifted _ fnName capNames paramCount =>
      unless as.length == paramCount do
        liftExcept (throw s!"jmp: join point {j} arity mismatch")
      let argExprs ← liftExcept (argsE vm as)
      return .call fnName (varE flParamName :: capNames.map varE ++ argExprs)
  | .case x alts d => do
    let some nx := vm.lookup x | liftExcept (throw s!"case: unbound variable {x}")
    let arityNames ← allocArityLocals (collectAltArities cx alts)
    let altExprs ← altsE cx fid vm jenv activeSlots loaded x arityNames alts
    let dExpr ← optE cx fid vm jenv activeSlots loaded d
    return caseE cx nx arityNames altExprs dExpr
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
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
    (scrutVar : Var) (arityNames : List (Nat × List String)) :
    List IxCC.Own.Plain.Alt → LowerM (List (CtorKey × MutExpr Nat))
  | [] => pure []
  | .mk k b :: rest => do
    let loadedArm : LoadedMap :=
      if cx.F.known.natSucc == some k || cx.F.known.natZero == some k then loaded
      else match cx.ctorEntry? k with
        | some (_, entry) =>
          if entry.arity > 0 then
            match arityNames.lookup entry.arity with
            | some fNames => (scrutVar, k, fNames) :: loaded
            | none => loaded
          else loaded
        | none => loaded
    let be ← codeE cx fid vm jenv activeSlots loadedArm b
    let re ← altsE cx fid vm jenv activeSlots loaded scrutVar arityNames rest
    return (k, be) :: re

def optE (cx : Cx) (fid : FunId) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) :
    Option IxCC.Own.Plain.Code → LowerM (Option (MutExpr Nat))
  | none => pure none
  | some c => do return some (← codeE cx fid vm jenv activeSlots loaded c)

end

/-! ## Functions, Entries, Program Assembly, and Full Perceus Pipeline -/

/-- Lower one `Own.Plain` function `fid`, returning `[f<fid>] ++ liftedJoinPointFns`. -/
def funE (cx : Cx) (fid : FunId) (fd : IxCC.Fir.Fun) (body : IxCC.Own.Plain.Code) :
    Except String (List (MutFunction Nat)) := do
  let ((paramNames, bodyExpr), st) ← (do
    let paramNames ← freshLocals fd.params.length
    let vm := bindVm [] (fd.params.map Prod.fst) paramNames
    let bodyExpr ← codeE cx fid vm [] [] [] body
    return (paramNames, bodyExpr)).run {}
  let mainFn : MutFunction Nat := {
    name := funName fid
    params := (flParamName, mutFreeListsTy) :: paramNames.map (·, valTy)
    result := valTy
    body := bodyExpr
    isMutable := true
  }
  return mainFn :: st.lifted

/-- Convert public `Field` entry parameters `x<j>` (`< 2^63`) into 64-bit `Val::N(lo, hi)`
locals `l<j>` via `p_u64_of_field`. -/
def entryWrapArgs : List Nat → MutExpr Nat → MutExpr Nat
  | [], body => body
  | j :: js, body =>
    .letValue (.tuple [.bind "_lo", .bind "_hi"])
      (.call "p_u64_of_field" [varE (entryParamName j)])
      (letE (localName j) (valNE (varE "_lo") (varE "_hi")) (entryWrapArgs js body))

/-- Entry wrapper `main<i>(x0: Field, ...) -> Field` allocating the 3-bucket free-list tuple,
converting public inputs via `p_u64_of_field`, calling `f<exp>(fl, l0, ...)`, and packing
scalar `Val::N` via `p_field_of_u64` or `Val::C0` tag directly. -/
def entryE (F : IxCC.Fir.Program) (i : Nat) (exp : FunId) : Except String (MutFunction Nat) := do
  let some fd := F.fun? exp | throw s!"export {i}: function {exp} is missing"
  unless exp < F.size do throw s!"export {i}: function {exp} outside program size"
  let n := fd.params.length
  let callAndUnwrap :=
    .matchValue
      (.call (funName exp)
        (varE flParamName :: (List.range n).map fun j => varE (localName j)))
      [ (pValN (.bind "_rlo") (.bind "_rhi"),
          .call "p_field_of_u64" [varE "_rlo", varE "_rhi"]),
        (pValC0 (.bind "_r"), varE "_r"),
        (.wildcard, trapFieldE "entry: non-scalar result") ]
  return {
    name := entryName i
    params := (List.range n).map fun j => (entryParamName j, .field)
    result := .field
    isMutable := true
    body :=
      letE flParamName (.alloc freeListsInitE) <|
      entryWrapArgs (List.range n) callAndUnwrap
  }

/-- Lower a complete `IxCC.Own.Plain.Program` to `Aiur.Mutable.MutProgram Nat` with global
`noMemoize := true`, plugging in the supplied `primFns`, `primTables`, and `primMaps`
(defaulting to `defaultPrimFns` = `PrimSpec.primFunctions ++ [fn_gcd, fn_pow]`). -/
def lowerOwnPlain (P : IxCC.Own.Plain.Program)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) : Except String (MutProgram Nat) := do
  unless allDistinct (P.source.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless P.source.ctors.all (·.key != .arr) do
    throw "reserved array key in constructor table"
  unless P.source.ctors.length < rcLimit do
    throw "too many constructors"
  let cx : Cx := ⟨P.source⟩
  let fnGroups ← P.source.funList.mapM fun (f, fd) => do
    let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
    funE cx f fd body
  let fns := fnGroups.flatten
  let entries ← ((List.range P.source.exports.length).zip P.source.exports).mapM
    fun (i, exp) => entryE P.source i exp
  return {
    functions := entries ++ fns ++ runtimeFunctions P.source.ctors cx.listIndices ++ primFns
    enums := repEnums P.source.ctors
    tables := primTables
    maps := primMaps
    noMemoize := true
  }

abbrev lowerProgramWithPrims := lowerOwnPlain

/-- Lazily evaluate an ordered cascade of untrusted Perceus producers, returning the first
candidate accepted by `IxCC.Own.Plain.checkOwnedAuto`. -/
def selectOwnedCandidate (F : IxCC.Fir.Program) :
    List (Unit → IxCC.Src.NatMap IxCC.Own.Plain.Code ×
      IxCC.Own.Plain.BorrowSigs × IxCC.Own.Plain.UniqSigs) →
    Option (IxCC.Src.NatMap IxCC.Own.Plain.Code ×
      IxCC.Own.Plain.BorrowSigs × IxCC.Own.Plain.UniqSigs)
  | [] => none
  | mk :: rest =>
    let cand := mk ()
    if IxCC.Own.Plain.checkOwnedAuto F cand.1 cand.2.1 cand.2.2 then some cand
    else selectOwnedCandidate F rest

/-- Full Perceus/FBIP compiler pipeline: runs certified STARK-friendly FIR optimization
(`starkFirOpt`: dead join-point erasure, copy/literal propagation, dominated `.proj` CSE,
ctor-proj deforestation, in-range word folding, `dcePurePrimFir`, total ctor sinking, and
`AlphaRename`), dispatches on `Own.Plain.firHasArrPrim` (`liveMapArr` → `liveMapWithArr` →
`liveMap` for array programs; `liveMapDeep` → `liveMapFull` → `liveMapWith` → `liveMap`
otherwise), verifies ownership fail-closed with `Own.Plain.checkOwnedAuto`, and lowers to
`Aiur.Mutable.MutProgram Nat`. -/
def compileFirToMutable (F : IxCC.Fir.Program)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat) := do
  let F' := starkFirOpt F
  let cands :=
    if IxCC.Own.Plain.firHasArrPrim F' then
      [ fun () => IxCC.Own.Plain.Live.liveMapArr F',
        fun () => let r := IxCC.Own.Plain.Live.liveMapWithArr F'; (r.1, r.2, .leaf),
        fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]
    else
      [ fun () => let r := IxCC.Own.Plain.Live.liveMapDeep F'; (r.1, r.2.1, r.2.2.1),
        fun () => IxCC.Own.Plain.Live.liveMapFull F',
        fun () => let r := IxCC.Own.Plain.Live.liveMapWith F'; (r.1, r.2, .leaf),
        fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]
  let some (bodies, borrows, uniqs) := selectOwnedCandidate F' cands
    | throw "Perceus ownership check failed"
  let P : IxCC.Own.Plain.Program := { source := F', bodies, borrows, uniqs }
  let prog ← lowerOwnPlain P primFns primTables primMaps
  return (P, prog)

/-! ## Structural Proofs (`noMemoize`, `noImmutablePtrs`, `HasPrims`, `compileFirToMutable_checked`) -/

theorem selectOwnedCandidate_sound {F : IxCC.Fir.Program}
    {cands : List (Unit → IxCC.Src.NatMap IxCC.Own.Plain.Code ×
      IxCC.Own.Plain.BorrowSigs × IxCC.Own.Plain.UniqSigs)}
    {bodies : IxCC.Src.NatMap IxCC.Own.Plain.Code}
    {borrows : IxCC.Own.Plain.BorrowSigs}
    {uniqs : IxCC.Own.Plain.UniqSigs}
    (h : selectOwnedCandidate F cands = some (bodies, borrows, uniqs)) :
    IxCC.Own.Plain.checkOwnedAuto F bodies borrows uniqs = true := by
  induction cands with
  | nil => simp [selectOwnedCandidate] at h
  | cons mk rest ih =>
    unfold selectOwnedCandidate at h
    dsimp only at h
    split at h
    · rename_i hchk
      simp only [Option.some.injEq] at h
      rw [h] at hchk
      exact hchk
    · exact ih h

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

private theorem noImmutablePtrs_bindLets :
    ∀ (ps : List String) (as : List (MutExpr Nat)) (body : MutExpr Nat),
      (∀ a ∈ as, noImmutablePtrs a = true) →
      noImmutablePtrs body = true →
      noImmutablePtrs (bindLets ps as body) = true
  | [], _, _, _, hb => hb
  | _ :: _, [], _, _, hb => hb
  | p :: ps, a :: as, body, has, hb => by
    simp only [bindLets, letE, noImmutablePtrs_letValue, Bool.and_eq_true]
    exact ⟨has a List.mem_cons_self,
      noImmutablePtrs_bindLets ps as body
        (fun x hx => has x (List.mem_cons_of_mem a hx)) hb⟩

private theorem noImmutablePtrs_checkWidthE (w : IxCC.Src.Width) (loVar hiVar : String)
    (cont : MutExpr Nat) :
    noImmutablePtrs (checkWidthE w loVar hiVar cont) = noImmutablePtrs cont := by
  cases w <;> simp [checkWidthE, seqE, varE]

private theorem noImmutablePtrs_maskWidthE_var (w : IxCC.Src.Width) (x y : String) :
    noImmutablePtrs (maskWidthE w (.var x) (.var y)) = true := by
  cases w <;> simp [maskWidthE, valNE, varE, litE]

private theorem noImmutablePtrs_wordBinBody {w : IxCC.Src.Width} {op : IxCC.Src.WordOp}
    {e : MutExpr Nat} (h : wordBinBody w op = .ok e) :
    noImmutablePtrs e = true := by
  cases op <;> simp only [wordBinBody, pure, Except.pure, Except.ok.injEq,
    throw, throwThe, MonadExceptOf.throw] at h
  all_goals first
    | (subst h; simp [valNE, varE, litE, noImmutablePtrs_maskWidthE_var])
    | (split at h <;> simp only [Except.ok.injEq] at h <;>
        (subst h; simp [letE, valNE, varE, litE]))
    | cases h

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
        simp [litU64E, valNE, litE]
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
      [(pValN (.bind "_lo") (.bind "_hi"),
        .matchValue (.tuple [varE "_lo", varE "_hi"]) [
          (.tuple [.literal 0, .literal 0], trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard,
            .letValue (.tuple [.bind "_plo", .bind "_phi"])
              (.call "p_pred" [varE "_lo", varE "_hi"])
              (valNE (varE "_plo") (varE "_phi")))
        ])]
    else []
  set tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        let sc := sizeClassOfArity entry.arity
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        [(pValPtrOf sc (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf sc .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFreeOf sc .wildcard, trapValE "proj: freed cell")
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

private theorem noImmutablePtrs_wordPrimE {vm : VarMap} {w : IxCC.Src.Width}
    {op : IxCC.Src.WordOp} {args : List Arg} {e : MutExpr Nat}
    (h : wordPrimE vm w op args = .ok e) : noImmutablePtrs e = true := by
  unfold wordPrimE at h
  by_cases hbad : (op.isDecision || op.isLimb) = true
  · simp [hbad, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hlen : (args.length == op.arity) = true
    · simp only [hlen, ↓reduceIte] at h
      cases hargs : argsE vm args with
      | error err => simp [hargs] at h
      | ok argEs =>
        simp only [hargs] at h
        have haes := noImmutablePtrs_argsE hargs
        cases argEs with
        | nil =>
          cases op <;> simp [throw, throwThe, MonadExceptOf.throw] at h
        | cons ae tl1 =>
          have hae := haes ae List.mem_cons_self
          cases tl1 with
          | nil =>
            cases op <;> simp only [Except.ok.injEq, throw, throwThe, MonadExceptOf.throw] at h
            all_goals first
              | (subst h
                 simp [hae, varE, litE, valNE, noImmutablePtrs_trapValE,
                   noImmutablePtrs_checkWidthE, noImmutablePtrs_maskWidthE_var]
                 try (split <;> simp [noImmutablePtrs_maskWidthE_var]))
              | cases h
          | cons be tl2 =>
            have hbe := haes be (List.mem_cons_of_mem ae List.mem_cons_self)
            cases tl2 with
            | nil =>
              cases hwb : wordBinBody w op with
              | error err =>
                cases op <;> simp [hwb] at h
              | ok body =>
                have hbok := noImmutablePtrs_wordBinBody hwb
                cases op <;> simp only [hwb, Except.ok.injEq] at h
                all_goals (subst h; simp [hae, hbe, noImmutablePtrs_checkWidthE, hbok,
                  noImmutablePtrs_trapValE])
            | cons _ _ =>
              cases op <;> simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at h

private theorem noImmutablePtrs_primE {cx : Cx} {vm : VarMap} {op : IxCC.Lam.Prim}
    {args : List Arg} {e : MutExpr Nat} (h : primE cx vm op args = .ok e) :
    noImmutablePtrs e = true := by
  cases op with
  | word w wop => exact noImmutablePtrs_wordPrimE h
  | arr aop =>
    simp only [primE] at h
    obtain ⟨⟨fnName, arity, needsFl⟩, _, hrest⟩ := Aiur.except_bind_ok.mp h
    by_cases hlen : (args.length == arity) = true
    · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrest
      cases hargs : argsE vm args with
      | error err => simp [hargs] at hrest
      | ok argEs =>
        simp only [hargs, Except.ok.injEq] at hrest
        subst hrest
        have haes := noImmutablePtrs_argsE hargs
        cases needsFl with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, noImmutablePtrs_call]
          exact haes
        | true =>
          simp only [↓reduceIte, noImmutablePtrs_call, List.mem_cons, forall_eq_or_imp,
            varE, noImmutablePtrs_var, true_and]
          exact haes
    · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
  | natBeq =>
    simp only [primE] at h
    by_cases hlen : (args.length == 2) = true
    · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      cases hbi : cx.boolIndices with
      | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at h
      | some idxPair =>
        simp only [hbi] at h
        cases hargs : argsE vm args with
        | error err => simp [hargs] at h
        | ok argEs =>
          simp only [hargs] at h
          have haes := noImmutablePtrs_argsE hargs
          match argEs, h with
          | [ae, be], h =>
            simp only [Except.ok.injEq] at h
            subst h
            have hae := haes ae List.mem_cons_self
            have hbe := haes be (List.mem_cons_of_mem ae List.mem_cons_self)
            simp [hae, hbe, subE, valC0E, litE, varE, noImmutablePtrs_trapValE]
          | [], h | [_], h | _ :: _ :: _ :: _, h =>
            simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | _ =>
    simp only [primE] at h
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
            simp only [valPtrOfE, noImmutablePtrs_construct, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq, noImmutablePtrs_call, forall_eq_or_imp, varE,
              noImmutablePtrs_var, true_and, bodyArityE, litE, noImmutablePtrs_literal]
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
      set sc := sizeClassOfArity p.2.arity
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
          (.write (varE "_p") (cellLiveOfE sc (litE 1) (bodyShellOfE sc))) = true := by
        simp [varE, cellLiveOfE, litE, bodyShellOfE]
      have hdeadSeq : noImmutablePtrs
          (seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) (bodyShellOfE sc)))
            (seqExprs (((fieldPatNames p.2.arity).zip fields).filterMap
              (fun x => if x.2.isNone then some (.call rtRcDecName [varE flParamName, varE x.1]) else none))
              (optSomeSlotOfE sc (varE "_p")))) = true := by
        simp only [seqE, noImmutablePtrs_letValue, hwriteShell, Bool.true_and]
        exact noImmutablePtrs_seqExprs _ _ hdead (by simp [optSomeSlotOfE, varE])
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
              (pCellLiveOf sc (.bind "_rc1") (.bind "_body1"),
                .matchValue (varE "_rc1") [
                  (.literal 0, trapOptCellE "reset: zero rc1"),
                  (.literal 1, trapOptCellE "reset: rc1 dropped to 1"),
                  (.wildcard,
                    seqE (.write (varE "_p")
                      (cellLiveOfE sc (subE (varE "_rc1") (litE 1)) (varE "_body1"))) <|
                    optNoneE)
                ]),
              (pCellFreeOf sc .wildcard, trapOptCellE "reset: freed cell after inc")
            ]) = true := by
          simp [seqE, cellLiveOfE, subE, varE, litE, optNoneE, noImmutablePtrs_trapOptCellE]
        have hliveSeq := noImmutablePtrs_seqExprs _ _ hlive hliveCont
        simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          noImmutablePtrs_trapOptCellE, hnonptr, hdeadSeq, hliveSeq, and_true]
        simp [varE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem noImmutablePtrs_reuseSlotClassArm (sc other : SizeClass) :
    noImmutablePtrs (reuseSlotClassArm sc other).2 = true := by
  unfold reuseSlotClassArm
  split <;> simp [seqE, cellLiveOfE, valPtrOfE, varE, litE]

private theorem noImmutablePtrs_reuseE {cx : Cx} {vm : VarMap} {s : Nat} {scReset : SizeClass}
    {ctor : IxCC.Fir.CtorInfo} {args : List Arg} {uniq : Bool} {e : MutExpr Nat}
    (h : reuseE cx vm s scReset ctor args uniq = .ok e) : noImmutablePtrs e = true := by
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
           else valPtrOfE (sizeClassOfArity p.2.arity)
             (.call (rtAllocCellNameOf (sizeClassOfArity p.2.arity))
               [varE flParamName, varE "_body"])) = true := by
        cases uniq <;> simp [noImmutablePtrs_trapValE, valPtrOfE, varE]
      simp only [letE, bodyArityE, varE, litE,
        noImmutablePtrs_letValue, noImmutablePtrs_construct, noImmutablePtrs_matchValue,
        noImmutablePtrs_var, noImmutablePtrs_literal,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Bool.and_eq_true, true_and, and_true, noImmutablePtrs_reuseSlotClassArm,
        noImmutablePtrs_trapValE]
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

private theorem noImmutablePtrs_bodyEntriesFor (cx : Cx) (sc : SizeClass) :
    ∀ (xs : List (CtorKey × MutExpr Nat)),
      (∀ p ∈ xs, noImmutablePtrs p.2 = true) →
      ∀ e ∈ bodyEntriesFor cx sc xs, noImmutablePtrs e.2.2 = true
  | [], _, _, h => by simp [bodyEntriesFor] at h
  | (k, b) :: rest, hall, e, he => by
    unfold bodyEntriesFor at he
    cases hce : cx.ctorEntry? k with
    | none =>
      simp only [hce] at he
      exact noImmutablePtrs_bodyEntriesFor cx sc rest
        (fun p hp => hall p (List.mem_cons_of_mem _ hp)) e he
    | some p =>
      simp only [hce] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | hrest
        · exact hall (k, b) List.mem_cons_self
        · exact noImmutablePtrs_bodyEntriesFor cx sc rest
            (fun q hq => hall q (List.mem_cons_of_mem _ hq)) e hrest
      · exact noImmutablePtrs_bodyEntriesFor cx sc rest
          (fun q hq => hall q (List.mem_cons_of_mem _ hq)) e he

private theorem noImmutablePtrs_bodyArmsFor (cx : Cx) (sc : SizeClass)
    (arityNames : List (Nat × List String)) (fallback : MutExpr Nat)
    (xs : List (CtorKey × MutExpr Nat))
    (hfb : noImmutablePtrs fallback = true)
    (hall : ∀ p ∈ xs, noImmutablePtrs p.2 = true) :
    ∀ arm ∈ bodyArmsFor cx sc arityNames fallback xs, noImmutablePtrs arm.2 = true := by
  intro arm harm
  unfold bodyArmsFor at harm
  rw [List.mem_map] at harm
  obtain ⟨a, _, rfl⟩ := harm
  simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
    List.mem_append, List.mem_map, List.mem_singleton]
  rintro c (⟨⟨_, idx, b⟩, hmem, rfl⟩ | rfl)
  · exact noImmutablePtrs_bodyEntriesFor cx sc xs hall _ (List.mem_filter.mp hmem).1
  · exact hfb

private theorem noImmutablePtrs_caseE (cx : Cx) (nx : String)
    (arityNames : List (Nat × List String))
    (alts : List (CtorKey × MutExpr Nat)) (dflt : Option (MutExpr Nat))
    (halts : ∀ p ∈ alts, noImmutablePtrs p.2 = true)
    (hdflt : ∀ d, dflt = some d → noImmutablePtrs d = true) :
    noImmutablePtrs (caseE cx nx arityNames alts dflt) = true := by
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
  have harr : noImmutablePtrs
      (((firstPerKey [] alts).find? (·.1 == .arr)).map Prod.snd
        |>.getD (dflt.getD (trapValE "case: no matching alternative"))) = true :=
    hpick (some .arr)
  unfold caseE
  dsimp only
  simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  rintro arm (((((((rfl | hnat) | hc0) | harr0) | hps) | hpm) | hpl) | rfl)
  · exact noImmutablePtrs_trapValE _
  · by_cases hneed :
        (match cx.F.known.natZero, cx.F.known.natSucc with
         | some kz, some ks =>
           ((firstPerKey [] alts).any (·.1 == kz)) || ((firstPerKey [] alts).any (·.1 == ks))
         | _, _ => true) = true
    · simp only [hneed, ↓reduceIte, List.mem_singleton] at hnat
      subst hnat
      simp [hpick]
    · simp [hneed] at hnat
  · split at hc0
    · simp at hc0
    · simp only [List.mem_singleton] at hc0
      subst hc0
      simp only [noImmutablePtrs_matchValue, noImmutablePtrs_var, true_and,
        List.mem_append, List.mem_singleton]
      rintro a (hin | rfl)
      · exact noImmutablePtrs_c0Arms cx (firstPerKey [] alts) hfirsts a hin
      · exact hfb
  · split at harr0
    · simp only [List.mem_singleton] at harr0
      subst harr0
      exact harr
    · simp at harr0
  · split at hps
    · simp at hps
    · simp only [List.mem_singleton] at hps
      subst hps
      simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read, noImmutablePtrs_var,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        noImmutablePtrs_trapValE, true_and, and_true, List.mem_append]
      rintro a ((hs | ha) | rfl | rfl)
      · exact noImmutablePtrs_bodyArmsFor cx .small arityNames _ (firstPerKey [] alts) hfb hfirsts a hs
      · split at ha
        · simp only [List.mem_singleton] at ha; subst ha; exact harr
        · simp at ha
      · exact noImmutablePtrs_trapValE _
      · exact hfb
  · split at hpm
    · simp at hpm
    · simp only [List.mem_singleton] at hpm
      subst hpm
      simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read, noImmutablePtrs_var,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        noImmutablePtrs_trapValE, true_and, and_true, List.mem_append]
      rintro a (hm | rfl | rfl)
      · exact noImmutablePtrs_bodyArmsFor cx .medium arityNames _ (firstPerKey [] alts) hfb hfirsts a hm
      · exact noImmutablePtrs_trapValE _
      · exact hfb
  · split at hpl
    · simp at hpl
    · simp only [List.mem_singleton] at hpl
      subst hpl
      simp only [noImmutablePtrs_matchValue, noImmutablePtrs_read, noImmutablePtrs_var,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        noImmutablePtrs_trapValE, true_and, and_true, List.mem_append]
      rintro a (hl | rfl | rfl)
      · exact noImmutablePtrs_bodyArmsFor cx .large arityNames _ (firstPerKey [] alts) hfb hfirsts a hl
      · exact noImmutablePtrs_trapValE _
      · exact hfb
  · exact hfb

/-- State invariant preserved across `codeE` / `altsE` / `optE`: every lifted join-point
function is mutable (`isMutable = true`) and contains no immutable `.store`/`.load` pointers. -/
private def LiftedOk (st : LowerState) : Prop :=
  ∀ func ∈ st.lifted, func.isMutable = true ∧ noImmutablePtrs func.body = true

/-- Environment invariant preserved across `codeE`: every inlined join-point body in `jenv`
contains no immutable `.store`/`.load` pointers. -/
private def JEnvOk (jenv : List JEntryL) : Prop :=
  ∀ ji ∈ jenv, match ji with
    | .inlined _ _ _ bodyExpr => noImmutablePtrs bodyExpr = true
    | _ => True

private theorem JEnvOk.of_filterJenv {jenv : List JEntryL} {capNames : List String}
    (h : JEnvOk jenv) : JEnvOk (filterJenv jenv capNames) := by
  intro ji hji
  simp only [filterJenv, List.mem_map] at hji
  obtain ⟨ji₀, hji₀, rfl⟩ := hji
  by_cases hcond : ji₀.capNames.all (capNames.contains ·) = true
  · simp only [hcond, ↓reduceIte]
    exact h ji₀ hji₀
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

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

private theorem allocArityLocals_lifted :
    ∀ (arities : List Nat) (st st' : LowerState) (res : List (Nat × List String)),
      allocArityLocals arities st = .ok (res, st') → st'.lifted = st.lifted
  | [], st, st', _, h => by
    simp only [allocArityLocals, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact congrArg LowerState.lifted h.2.symm
  | a :: rest, st, st', res, h => by
    simp only [allocArityLocals, bind, StateT.bind, Except.bind] at h
    cases hf : freshLocals a st with
    | error e => simp [hf] at h
    | ok fres =>
      rcases fres with ⟨fNames, st1⟩
      simp only [hf] at h
      cases ht : allocArityLocals rest st1 with
      | error e => simp [ht] at h
      | ok tres =>
        rcases tres with ⟨tail, st2⟩
        simp only [ht, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2, allocArityLocals_lifted rest st1 st2 tail ht, freshLocals_lifted a st st1 fNames hf]

mutual

private theorem codeE_invariants (cx : Cx) (fid : FunId) :
    ∀ (c : IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (st st' : LowerState) (e : MutExpr Nat),
      LiftedOk st →
      JEnvOk jenv →
      codeE cx fid vm jenv activeSlots loaded c st = .ok (e, st') →
      noImmutablePtrs e = true ∧ LiftedOk st'
  | .act (.inc x n) k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases hk : codeE cx fid vm jenv activeSlots loaded k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hke, hst'⟩ :=
            codeE_invariants cx fid k vm jenv activeSlots loaded st res.2 res.1 hok hjok hk
          exact ⟨by simp [seqE, varE, litE, hke], hst'⟩
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .act (.dec x) k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid vm jenv activeSlots [] k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ :=
          codeE_invariants cx fid k vm jenv activeSlots [] st res.2 res.1 hok hjok hk
        exact ⟨by simp [seqE, varE, hke], hst'⟩
  | .bind x r k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    cases r with
    | proj z key i =>
      unfold codeE at h
      dsimp only at h
      cases hhit : lookupLoadedField loaded z key i with
      | some fnm =>
        simp only [hhit, freshLocal, bind, StateT.bind, Except.bind] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
            (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots _
            { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
          exact ⟨by simp [letE, varE, hke], hst'⟩
      | none =>
        simp only [hhit] at h
        cases hlu : vm.lookup z with
        | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
        | some nz =>
          simp only [hlu] at h
          cases hce : cx.ctorEntry? key with
          | none =>
            simp only [hce, freshLocal, bind, StateT.bind, Except.bind] at h
            cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
                (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
            | error err => simp [hk] at h
            | ok res =>
              rcases res with ⟨ke, st''⟩
              simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots _
                { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
              exact ⟨by simp [letE, noImmutablePtrs_projE, hke], hst'⟩
          | some pair =>
            rcases pair with ⟨idx, entry⟩
            simp only [hce] at h
            by_cases hhoist : (x != z && cx.F.known.natSucc != some key &&
                entry.arity > 0 && i < entry.arity && codeProjectsKeyBeforeMut z key k) = true
            · simp only [hhoist, ↓reduceIte, bind, StateT.bind, Except.bind] at h
              cases hf : freshLocals entry.arity st with
              | error err => simp [hf] at h
              | ok fres =>
                rcases fres with ⟨fNames, st1⟩
                simp only [hf, freshLocal] at h
                have hst1 : LiftedOk st1 := fun func hfn => by
                  rw [freshLocals_lifted _ _ _ _ hf] at hfn
                  exact hok func hfn
                cases hk : codeE cx fid ((x, localName st1.nextLocal) :: vm) jenv activeSlots
                    ((z, key, fNames) :: loaded.filter (·.1 != x)) k
                    { st1 with nextLocal := st1.nextLocal + 1 } with
                | error err => simp [hk] at h
                | ok res =>
                  rcases res with ⟨ke, st''⟩
                  simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots _
                    { st1 with nextLocal := st1.nextLocal + 1 } st'' ke hst1 hjok hk
                  exact ⟨by simp [letE, varE, hke, noImmutablePtrs_trapValE], hst'⟩
            · simp only [hhoist, Bool.false_eq_true, ↓reduceIte, freshLocal, bind, StateT.bind,
                Except.bind] at h
              cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
                  (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
              | error err => simp [hk] at h
              | ok res =>
                rcases res with ⟨ke, st''⟩
                simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots _
                  { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
                exact ⟨by simp [letE, noImmutablePtrs_projE, hke], hst'⟩
    | arg a | ctor c as | prim op as | call g as =>
      have hliftOk : ∀ {α : Type} {ex : Except String α} {s1 s2 : LowerState} {v : α},
          liftExcept ex s1 = .ok (v, s2) → ex = .ok v ∧ s2 = s1 := by
        intro α ex s1 s2 v hl
        cases ex with
        | error e => simp [liftExcept] at hl
        | ok a =>
          simp only [liftExcept, Except.ok.injEq, Prod.mk.injEq] at hl
          exact ⟨congrArg Except.ok hl.1, hl.2.symm⟩
      unfold codeE at h
      simp only [bind, StateT.bind, pure, StateT.pure] at h
      obtain ⟨⟨re, stR⟩, hrL, hrest1⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨hr, hstR⟩ := hliftOk hrL
      subst stR
      obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp hrest2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
      obtain ⟨rfl, rfl⟩ := hfresh
      have hre := noImmutablePtrs_rhsE hr
      obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots _
        { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
      exact ⟨by simp [letE, hre, hke], hst'⟩
  | .reset s x ctor fields uniq k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hr : resetE cx nx ctor fields uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept] at h
        cases hk : codeE cx fid vm jenv ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] k st with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hre := noImmutablePtrs_resetE hr
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv
            ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] st st'' ke hok hjok hk
          exact ⟨by simp [letE, hre, hke], hst'⟩
  | .reuse x s ctor args uniq k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hact : activeSlots.lookup s with
    | some scReset =>
      simp only [hact, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
      cases hr : reuseE cx vm s scReset ctor args uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept, freshLocal] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv
            (activeSlots.filter (·.1 != s)) [] k { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hre := noImmutablePtrs_reuseE hr
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv
            (activeSlots.filter (·.1 != s)) [] { st with nextLocal := st.nextLocal + 1 }
            st'' ke hok hjok hk
          exact ⟨by simp [letE, hre, hke], hst'⟩
    | none =>
      simp [hact, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
  | .dropSlot s k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hact : (activeSlots.lookup s).isSome with
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hk : codeE cx fid vm jenv (activeSlots.filter (·.1 != s)) [] k st with
      | error err => simp [hk] at h
      | ok res =>
        rcases res with ⟨ke, st''⟩
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k vm jenv
          (activeSlots.filter (·.1 != s)) [] st st'' ke hok hjok hk
        exact ⟨by simp [seqE, varE, hke], hst'⟩
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
  | .ensureUnique dst src k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nsrc =>
      simp only [hlu, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((dst, localName st.nextLocal) :: vm) jenv activeSlots [] k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        rcases res with ⟨ke, st''⟩
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid k _ jenv activeSlots []
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
        exact ⟨by simp [letE, varE, hke], hst'⟩
  | .jp j ps _captured isRec body k, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    dsimp only at h
    set uses := if isRec then 999 else countJmp j k
    by_cases hdead : (!isRec && uses == 0) = true
    · simp only [hdead, ↓reduceIte] at h
      have hjok' : JEnvOk (.dead j :: jenv) := by
        intro ji hji
        rcases List.mem_cons.mp hji with rfl | hin
        · trivial
        · exact hjok ji hin
      exact codeE_invariants cx fid k vm (.dead j :: jenv) activeSlots loaded st st' e hok hjok' h
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte] at h
      set capNames := neededCapNames vm jenv ps j isRec body
      have hjokF : JEnvOk (filterJenv jenv capNames) := hjok.of_filterJenv
      by_cases hinl : (!isRec && (uses == 1 || (uses ≤ 2 && !codeHasJp body) ||
          (uses ≤ 4 && isTinyLeafCode 6 body))) = true
      · simp only [hinl, ↓reduceIte, bind, StateT.bind, Except.bind] at h
        cases hp : freshLocals ps.length st with
        | error err => simp [hp] at h
        | ok pres =>
          rcases pres with ⟨paramNames, st1⟩
          simp only [hp] at h
          have hst1 : LiftedOk st1 := by
            intro func hfn
            rw [freshLocals_lifted _ _ _ _ hp] at hfn
            exact hok func hfn
          cases hb : codeE cx fid (bindVm (filterVm vm capNames) ps paramNames)
              (filterJenv jenv capNames) [] [] body st1 with
          | error err => simp [hb] at h
          | ok bres =>
            rcases bres with ⟨bodyExpr, st2⟩
            simp only [hb] at h
            obtain ⟨hbody, hst2⟩ :=
              codeE_invariants cx fid body _ _ [] [] st1 st2 bodyExpr hst1 hjokF hb
            set sizeLimit := if uses ≤ 2 && !codeHasJp body then 80 else 64
            by_cases hsmallBody : (uses == 1 || mutExprSize bodyExpr ≤ sizeLimit) = true
            · simp only [hsmallBody, ↓reduceIte] at h
              have hjok' : JEnvOk
                  (.inlined j capNames paramNames bodyExpr :: jenv) := by
                intro ji hji
                rcases List.mem_cons.mp hji with rfl | hin
                · exact hbody
                · exact hjok ji hin
              exact codeE_invariants cx fid k vm _ activeSlots loaded st2 st' e hst2 hjok' h
            · simp only [hsmallBody, Bool.false_eq_true, ↓reduceIte, freshJp, emitLifted,
                bind, StateT.bind, Except.bind] at h
              have hst3 : LiftedOk { st2 with
                  nextJp := st2.nextJp + 1
                  lifted := st2.lifted ++ [{
                    name := jpFunName fid st2.nextJp
                    params := (flParamName, mutFreeListsTy) ::
                      (capNames ++ paramNames).map (·, valTy)
                    result := valTy
                    body := bodyExpr
                    isMutable := true }] } := by
                intro func hfn
                rw [List.mem_append, List.mem_singleton] at hfn
                rcases hfn with hin | rfl
                · exact hst2 func hin
                · exact ⟨rfl, hbody⟩
              have hjok' : JEnvOk
                  (.lifted j (jpFunName fid st2.nextJp) capNames ps.length :: jenv) := by
                intro ji hji
                rcases List.mem_cons.mp hji with rfl | hin
                · trivial
                · exact hjok ji hin
              exact codeE_invariants cx fid k vm _ activeSlots loaded _ st' e hst3 hjok' h
      · simp only [hinl, Bool.false_eq_true, ↓reduceIte, freshJp, emitLifted,
          bind, StateT.bind, Except.bind] at h
        cases hp : freshLocals ps.length { st with nextJp := st.nextJp + 1 } with
        | error err => simp [hp] at h
        | ok pres =>
          rcases pres with ⟨paramNames, st1⟩
          simp only [hp] at h
          have hst1 : LiftedOk st1 := by
            intro func hfn
            rw [freshLocals_lifted _ _ _ _ hp] at hfn
            exact hok func hfn
          have hjokL : JEnvOk
              (.lifted j (jpFunName fid st.nextJp) capNames ps.length :: jenv) := by
            intro ji hji
            rcases List.mem_cons.mp hji with rfl | hin
            · trivial
            · exact hjok ji hin
          have hjokBody : JEnvOk
              (if isRec then .lifted j (jpFunName fid st.nextJp) capNames ps.length ::
                  filterJenv jenv capNames
               else filterJenv jenv capNames) := by
            cases isRec
            · exact hjokF
            · intro ji hji
              rcases List.mem_cons.mp hji with rfl | hin
              · trivial
              · exact hjokF ji hin
          cases hb : codeE cx fid (bindVm (filterVm vm capNames) ps paramNames)
              (if isRec then .lifted j (jpFunName fid st.nextJp) capNames ps.length ::
                  filterJenv jenv capNames
               else filterJenv jenv capNames) [] [] body st1 with
          | error err => simp [hb] at h
          | ok bres =>
            rcases bres with ⟨bodyExpr, st2⟩
            simp only [hb] at h
            obtain ⟨hbody, hst2⟩ :=
              codeE_invariants cx fid body _ _ [] [] st1 st2 bodyExpr hst1 hjokBody hb
            have hst3 : LiftedOk { st2 with lifted := st2.lifted ++ [{
                name := jpFunName fid st.nextJp
                params := (flParamName, mutFreeListsTy) ::
                  (capNames ++ paramNames).map (·, valTy)
                result := valTy
                body := bodyExpr
                isMutable := true }] } := by
              intro func hfn
              rw [List.mem_append, List.mem_singleton] at hfn
              rcases hfn with hin | rfl
              · exact hst2 func hin
              · exact ⟨rfl, hbody⟩
            exact codeE_invariants cx fid k vm _ activeSlots loaded _ st' e hst3 hjokL h
  | .jmp j as, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hj : jenv.find? (·.id == j) with
    | none => simp [hj, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some ji =>
      simp only [hj] at h
      have hjiMem : ji ∈ jenv := List.mem_of_find?_eq_some hj
      cases ji with
      | dead _ =>
        simp [liftExcept, throw, throwThe, MonadExceptOf.throw] at h
      | inlined _ _ paramNames bodyExpr =>
        have hbody : noImmutablePtrs bodyExpr = true := hjok _ hjiMem
        dsimp only at h
        by_cases hlen : (as.length == paramNames.length) = true
        · simp only [hlen, ↓reduceIte, bind, StateT.bind, Except.bind,
            pure, StateT.pure, Except.pure] at h
          cases ha : argsE vm as with
          | error err => simp [ha, liftExcept] at h
          | ok argEs =>
            simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨noImmutablePtrs_bindLets paramNames argEs bodyExpr
              (noImmutablePtrs_argsE ha) hbody, hok⟩
        · simp [hlen, liftExcept, throw, throwThe, MonadExceptOf.throw,
            bind, StateT.bind, Except.bind] at h
      | lifted _ fnName capNames paramCount =>
        dsimp only at h
        by_cases hlen : (as.length == paramCount) = true
        · simp only [hlen, ↓reduceIte, bind, StateT.bind, Except.bind,
            pure, StateT.pure, Except.pure] at h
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
        · simp [hlen, liftExcept, throw, throwThe, MonadExceptOf.throw,
            bind, StateT.bind, Except.bind] at h
  | .case x alts d, vm, jenv, activeSlots, loaded, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases har : allocArityLocals (collectAltArities cx alts) st with
      | error err => simp [har] at h
      | ok arres =>
        rcases arres with ⟨arityNames, st0⟩
        simp only [har] at h
        have hst0 : LiftedOk st0 := fun func hfn => by
          rw [allocArityLocals_lifted _ _ _ _ har] at hfn
          exact hok func hfn
        cases halts : altsE cx fid vm jenv activeSlots loaded x arityNames alts st0 with
        | error err => simp [halts] at h
        | ok ares =>
          rcases ares with ⟨altEs, st1⟩
          simp only [halts] at h
          cases hd : optE cx fid vm jenv activeSlots loaded d st1 with
          | error err => simp [hd] at h
          | ok dres =>
            rcases dres with ⟨dE, st2⟩
            simp only [hd, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨haltOk, hst1⟩ :=
              altsE_invariants cx fid alts vm jenv activeSlots loaded x arityNames st0 st1 altEs
                hst0 hjok halts
            obtain ⟨hdOk, hst2⟩ :=
              optE_invariants cx fid d vm jenv activeSlots loaded st1 st2 dE hst1 hjok hd
            exact ⟨noImmutablePtrs_caseE cx nx arityNames altEs dE haltOk hdOk, hst2⟩
  | .ret a, vm, jenv, activeSlots, loaded, st, st', e, hok, _, h => by
    unfold codeE at h
    cases ha : argE vm a with
    | error err => simp [ha, liftExcept] at h
    | ok ae =>
      simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨noImmutablePtrs_argE ha, hok⟩
  | .tcall g as, vm, jenv, activeSlots, loaded, st, st', e, hok, _, h => by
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
  | .trap, _, _, _, _, st, st', e, hok, _, h => by
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨noImmutablePtrs_trapValE _, hok⟩

private theorem altsE_invariants (cx : Cx) (fid : FunId) :
    ∀ (alts : List IxCC.Own.Plain.Alt) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (scrutVar : Var) (arityNames : List (Nat × List String))
      (st st' : LowerState) (res : List (CtorKey × MutExpr Nat)),
      LiftedOk st →
      JEnvOk jenv →
      altsE cx fid vm jenv activeSlots loaded scrutVar arityNames alts st = .ok (res, st') →
      (∀ p ∈ res, noImmutablePtrs p.2 = true) ∧ LiftedOk st'
  | [], _, _, _, _, _, _, st, st', res, hok, _, h => by
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, hok⟩
  | .mk k b :: rest, vm, jenv, activeSlots, loaded, scrutVar, arityNames, st, st', res, hok, hjok, h => by
    unfold altsE at h
    simp only [bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨be, st1⟩, hb, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨⟨re, st2⟩, hr, hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    obtain ⟨hbe, hst1⟩ := codeE_invariants cx fid b vm jenv activeSlots _ st st1 be hok hjok hb
    obtain ⟨hre, hst2⟩ :=
      altsE_invariants cx fid rest vm jenv activeSlots loaded scrutVar arityNames
        st1 st2 re hst1 hjok hr
    refine ⟨?_, hst2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hin
    · exact hbe
    · exact hre p hin

private theorem optE_invariants (cx : Cx) (fid : FunId) :
    ∀ (d : Option IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (st st' : LowerState) (res : Option (MutExpr Nat)),
      LiftedOk st →
      JEnvOk jenv →
      optE cx fid vm jenv activeSlots loaded d st = .ok (res, st') →
      (∀ e, res = some e → noImmutablePtrs e = true) ∧ LiftedOk st'
  | none, _, _, _, _, st, st', res, hok, _, h => by
    simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ he => by cases he), hok⟩
  | some c, vm, jenv, activeSlots, loaded, st, st', res, hok, hjok, h => by
    unfold optE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : codeE cx fid vm jenv activeSlots loaded c st with
    | error err => simp [hc] at h
    | ok cres =>
      rcases cres with ⟨ce, st1⟩
      simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hce, hst1⟩ := codeE_invariants cx fid c vm jenv activeSlots loaded st st1 ce hok hjok hc
      exact ⟨(fun _ he => by cases he; exact hce), hst1⟩

end

theorem funE_invariants {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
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
    have hj0 : JEnvOk [] := fun _ h => by cases h
    cases hb : codeE cx fid (bindVm [] (fd.params.map Prod.fst) paramNames) [] [] [] body st1 with
    | error err => simp [hb] at h
    | ok bres =>
      rcases bres with ⟨bodyExpr, st2⟩
      simp only [hb, pure, StateT.pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hbody, hst2⟩ := codeE_invariants cx fid body _ [] [] [] st1 st2 bodyExpr hst1 hj0 hb
      intro func hfn
      rcases List.mem_cons.mp hfn with rfl | hin
      · exact ⟨rfl, hbody⟩
      · exact hst2 func hin

theorem funE_allMutable {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
    {body : IxCC.Own.Plain.Code} {fns : List (MutFunction Nat)}
    (h : funE cx fid fd body = .ok fns) :
    ∀ func ∈ fns, func.isMutable = true :=
  fun func hfn => (funE_invariants h func hfn).1

theorem funE_noImmutablePtrs {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
    {body : IxCC.Own.Plain.Code} {fns : List (MutFunction Nat)}
    (h : funE cx fid fd body = .ok fns) :
    ∀ func ∈ fns, noImmutablePtrs func.body = true :=
  fun func hfn => (funE_invariants h func hfn).2

private theorem noImmutablePtrs_entryWrapArgs (js : List Nat) (body : MutExpr Nat)
    (hb : noImmutablePtrs body = true) :
    noImmutablePtrs (entryWrapArgs js body) = true := by
  induction js with
  | nil => exact hb
  | cons j js ih => simp [entryWrapArgs, letE, valNE, varE, ih]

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
      simp only [letE, noImmutablePtrs_letValue, noImmutablePtrs_alloc, Bool.and_eq_true]
      refine ⟨by simp [freeListsInitE, optNoneOfE], ?_⟩
      apply noImmutablePtrs_entryWrapArgs
      simp [varE, noImmutablePtrs_trapFieldE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem lowerOwnPlain_inv {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup ∧
    P.source.ctors.length < rcLimit ∧
    ∃ fnGroups entries,
      P.source.funList.mapM (fun (f, fd) => do
        let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
        funE ⟨P.source⟩ f fd body) = .ok fnGroups ∧
      ((List.range P.source.exports.length).zip P.source.exports).mapM
        (fun (i, exp) => entryE P.source i exp) = .ok entries ∧
      prog = {
        functions := entries ++ fnGroups.flatten ++
          runtimeFunctions P.source.ctors (Cx.listIndices ⟨P.source⟩) ++ primFns
        enums := repEnums P.source.ctors
        tables := primTables
        maps := primMaps
        noMemoize := true
      } := by
  unfold lowerOwnPlain at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · simp only [hnoArr, ↓reduceIte] at h
      by_cases hlt : P.source.ctors.length < rcLimit
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨fnGroups, hgroups, hrest⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨entries, hentries, hdone⟩ := Aiur.except_bind_ok.mp hrest
        obtain rfl := Aiur.except_pure_ok.mp hdone
        exact ⟨(allDistinct_iff_nodup _).mp hdist, hlt, fnGroups, entries, hgroups, hentries, rfl⟩
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Lowering rejects the reserved `.arr` key in `P.source.ctors`. -/
theorem lowerOwnPlain_ctors_no_arr {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    ∀ e ∈ P.source.ctors, e.key ≠ .arr := by
  unfold lowerOwnPlain at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · intro e he
      have := List.all_eq_true.mp hnoArr e he
      simpa using this
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Any constructor resolved via `ctorEntry?` on a lowered program has key `≠ .arr`. -/
theorem lowerOwnPlain_ctorEntry_ne_arr {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    {k : CtorKey} {idx : Nat} {e : IxCC.Lam.CtorInfo}
    (he : ctorEntry? P.source.ctors k = some (idx, e)) :
    k ≠ .arr := by
  obtain ⟨hget, hkey⟩ := ctorEntry?_sound he
  rw [← hkey]
  exact lowerOwnPlain_ctors_no_arr h e (List.mem_of_getElem? hget)

/-- Lowering enforces distinct constructor keys in `P.source.ctors`. -/
theorem lowerOwnPlain_ctors_nodup {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup :=
  (lowerOwnPlain_inv h).1

/-- Lowering enforces `P.source.ctors.length < rcLimit` (`2^31`), so every `Val::C0(idx)` tag
fits strictly below `rcLimit` and `fieldEntryLimit`. -/
theorem lowerOwnPlain_ctors_lt_rcLimit {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < rcLimit :=
  (lowerOwnPlain_inv h).2.1

/-- Lowering implies `P.source.ctors.length < natLimit`. -/
theorem lowerOwnPlain_ctors_lt_natLimit {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < natLimit :=
  lt_trans (lowerOwnPlain_ctors_lt_rcLimit h) (by decide : rcLimit < natLimit)

/-- Lowering always sets global `prog.noMemoize = true`. -/
theorem lowerOwnPlain_noMemoize {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.noMemoize = true := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  rfl

/-- Lowering always sets `prog.enums = repEnums P.source.ctors`. -/
theorem lowerOwnPlain_enums {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.enums = repEnums P.source.ctors := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlain_inv h
  rfl

/-- Every Perceus & array runtime helper is present in `prog.functions`. -/
theorem lowerOwnPlain_runtime_mem {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    ∀ func ∈ runtimeFunctions P.source.ctors (Cx.listIndices ⟨P.source⟩), func ∈ prog.functions := by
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

/-- No expression anywhere in a lowered Mutable Aiur program uses immutable `.store` or `.load`
pointers — 100% of heap cells and arrays are mutable `MutPtr` / `MutSlice` allocations. -/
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
  · exact runtimeFunctions_noImmutablePtrs P.source.ctors (Cx.listIndices ⟨P.source⟩) func hrt
  · exact hprims func hprim

/-- Lowering always emits valid enum declarations (`checkMutDeclarations prog.enums = .ok ()`). -/
theorem lowerOwnPlain_enums_valid {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    checkMutDeclarations prog.enums = .ok () := by
  rw [lowerOwnPlain_enums h]
  exact repEnums_valid P.source.ctors

/-- Unconditional mutable-only heap guarantee when using `defaultPrimFns`. -/
theorem lowerOwnPlain_default_noImmutablePtrs {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlain_noImmutablePtrs h defaultPrimFns_noImmutablePtrs

/-- Fail-closed Perceus pipeline certificate: every accepted program satisfies
`P.source = starkFirOpt F`, passed `IxCC.Own.Plain.checkOwnedAuto`, and lowered via
`lowerOwnPlain`. -/
theorem compileFirToMutable_checked {F : IxCC.Fir.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F primFns primTables primMaps = .ok (P, prog)) :
    P.source = starkFirOpt F ∧
      IxCC.Own.Plain.checkOwnedAuto (starkFirOpt F) P.bodies P.borrows P.uniqs = true ∧
      lowerOwnPlain P primFns primTables primMaps = .ok prog := by
  unfold compileFirToMutable at h
  dsimp only at h
  set F' := starkFirOpt F
  cases hsel : selectOwnedCandidate F'
      (if IxCC.Own.Plain.firHasArrPrim F' then
        [ fun () => IxCC.Own.Plain.Live.liveMapArr F',
          fun () => let r := IxCC.Own.Plain.Live.liveMapWithArr F';
            (r.1, r.2, .leaf),
          fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]
       else
        [ fun () => let r := IxCC.Own.Plain.Live.liveMapDeep F';
            (r.1, r.2.1, r.2.2.1),
          fun () => IxCC.Own.Plain.Live.liveMapFull F',
          fun () => let r := IxCC.Own.Plain.Live.liveMapWith F';
            (r.1, r.2, .leaf),
          fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]) with
  | none =>
    simp [hsel, throw, throwThe, MonadExceptOf.throw] at h
  | some cand =>
    rcases cand with ⟨bodies, borrows, uniqs⟩
    simp only [hsel, bind, Except.bind, pure, Except.pure] at h
    cases hlow : lowerOwnPlain { source := F', bodies, borrows, uniqs }
        primFns primTables primMaps with
    | error err => simp [hlow] at h
    | ok pr =>
      simp only [hlow, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, selectOwnedCandidate_sound hsel, hlow⟩

/-- Fast typechecker for `MutProgram` instances sharing `PrimSpec`'s precommitted tables and maps:
checks `checkMutDeclarations`, function/map name distinctness, and `checkFunction` for every
function, skipping the redundant $O(N^2)$ `checkTables` re-verification on `PrimSpec.primTables`
(which is already certified by `PrimSpec.primTables_check` / `PrimSpec.primTables_check_toField`). -/
def typecheckWithoutTables {α : Type} [DecidableEq α] (program : MutProgram α) :
    Except MutCheckError Unit := do
  (checkMutDeclarations program.enums).mapError MutCheckError.invalidDeclarations
  if let some name :=
      findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] then
    throw (.duplicateFunction name)
  for func in program.functions do checkFunction program func

private theorem list_map_eq_self {α : Type} {f : α → α} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [h x List.mem_cons_self,
      list_map_eq_self xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem mutConstant_map_natCast :
    ∀ (c : MutConstant Nat), c.map (Nat.cast : Nat → Nat) = c
  | .field _ => by simp [MutConstant.map]
  | .tuple items => by
    rw [MutConstant.map]
    exact congrArg MutValue.tuple (list_map_eq_self items fun x hx => mutConstant_map_natCast x)
  | .construct name ctor args => by
    rw [MutConstant.map]
    exact congrArg (MutValue.construct name ctor)
      (list_map_eq_self args fun x hx => mutConstant_map_natCast x)
  | .ptr _ a => nomatch a
  | .mutPtr _ a => nomatch a
  | .mutSlice _ a _ => nomatch a
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hx; omega

/-- Certified bridge: whenever `prog` uses `defaultPrimTables` and `defaultPrimMaps`,
`typecheckWithoutTables (prog.toField F) = .ok ()` implies full `typecheck (prog.toField F) = .ok ()`
for any `SmallCast F` (including Goldilocks `PrimSpec.GF`). -/
theorem typecheck_toField_of_withoutTables {F : Type} [NatCast F] [DecidableEq F]
    (sc : PrimSpec.SmallCast F) {prog : MutProgram Nat}
    (htbls : prog.tables = defaultPrimTables)
    (hmaps : prog.maps = defaultPrimMaps)
    (h : typecheckWithoutTables (prog.toField F) = .ok ()) :
    typecheck (prog.toField F) = .ok () := by
  unfold typecheckWithoutTables at h
  unfold typecheck
  obtain ⟨_, hdecl, hrest⟩ := Aiur.except_bind_ok.mp h
  rw [hdecl]
  simp only [bind, Except.bind] at hrest ⊢
  cases hdup : findDuplicate
      ((prog.toField F).functions.map (·.name) ++ (prog.toField F).maps.map (·.name)) [] with
  | some name => simp [hdup] at hrest
  | none =>
    simp only [hdup] at hrest ⊢
    have hct : checkTables (prog.toField F) = .ok () := by
      rw [PrimSpec.primTables_check_eq
        (by simp [MutProgram.toField, MutProgram.map, htbls, defaultPrimTables,
          PrimSpec.primProgram])
        (by simp [MutProgram.toField, MutProgram.map, hmaps, defaultPrimMaps,
          PrimSpec.primProgram])]
      exact PrimSpec.primTables_check_toField sc
    rw [hct]
    exact hrest

/-- Certified bridge over `Nat`: whenever `prog` uses `defaultPrimTables` and `defaultPrimMaps`,
`typecheckWithoutTables prog = .ok ()` implies full `typecheck prog = .ok ()`. -/
theorem typecheck_of_withoutTables {prog : MutProgram Nat}
    (htbls : prog.tables = defaultPrimTables)
    (hmaps : prog.maps = defaultPrimMaps)
    (h : typecheckWithoutTables prog = .ok ()) :
    typecheck prog = .ok () := by
  unfold typecheckWithoutTables at h
  unfold typecheck
  obtain ⟨_, hdecl, hrest⟩ := Aiur.except_bind_ok.mp h
  rw [hdecl]
  simp only [bind, Except.bind] at hrest ⊢
  cases hdup : findDuplicate
      (prog.functions.map (·.name) ++ prog.maps.map (·.name)) [] with
  | some name => simp [hdup] at hrest
  | none =>
    simp only [hdup] at hrest ⊢
    have htblNat : prog.tables = (PrimSpec.primProgram.toField Nat).tables := by
      rw [htbls]
      simp only [MutProgram.toField, MutProgram.map, PrimSpec.primProgram, defaultPrimTables]
      refine (list_map_eq_self PrimSpec.primTables ?_).symm
      intro t _
      cases t with
      | mk nm rt rows =>
        simp only [MutTable.mk.injEq, true_and]
        exact list_map_eq_self rows fun r _ => mutConstant_map_natCast r
    have hct : checkTables prog = .ok () := by
      rw [PrimSpec.primTables_check_eq (F := Nat) htblNat
        (by simp [MutProgram.toField, MutProgram.map, hmaps, defaultPrimMaps,
          PrimSpec.primProgram])]
      exact PrimSpec.primTables_check_toField (PrimSpec.SmallCast.of_charZero Nat)
    rw [hct]
    exact hrest

/-! ## End-to-End Concrete Smoke Tests (Size Classes, JP Inlining, DCE, FBIP, 64-Bit `Nat`, Words, Arrays) -/

namespace SmokeTest

open IxCC.Fir

private def gfNatDec : Aiur.Mutable.MutNatDecoder PrimSpec.GF where
  toNat x := some (ZMod.val x)
  sound x n h := by
    simp only [Option.some.injEq] at h
    subst h
    exact (ZMod.natCast_zmod_val x).symm

/-- Execute a lowered Goldilocks program identically to `Aiur.Mutable.run`, using
`typecheckWithoutTables` (certified equivalent to `typecheck` via `typecheck_toField_of_withoutTables`
and `PrimSpec.primTables_check_toField`) so smoke tests avoid re-checking `u8_pair_in`'s 65,536-row
`Nodup` in the interpreter. -/
private def smokeRun (prog : MutProgram Nat) (name : String)
    (args : List (MutSourceValue PrimSpec.GF)) (fuel : Nat) :
    Except String (MutSourceValue PrimSpec.GF) := do
  let fp := prog.toField PrimSpec.GF
  match typecheckWithoutTables fp with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  match Aiur.Mutable.checkEntry fp name with
  | .error e => throw s!"checkEntry {name} failed: {e}"
  | .ok () => pure ()
  let (bindings, body) ← match Aiur.Mutable.prepareCall fp name args with
    | .error e => throw s!"prepareCall {name} failed: {repr e}"
    | .ok r => pure r
  let hints := PrimSpec.primHints prog.enums
  match Aiur.Mutable.evalExprWith fp hints gfNatDec bindings fuel body ([], []) with
  | .error e => throw s!"eval {name} failed: {repr e}"
  | .ok (res, _) => pure res

private def kNatZero : CtorKey := .src 0
private def kNatSucc : CtorKey := .src 1
private def kBoolFalse : CtorKey := .src 2
private def kBoolTrue : CtorKey := .src 3
private def kListNil : CtorKey := .src 4
private def kListCons : CtorKey := .src 5
private def kQuad : CtorKey := .src 6
private def kHex : CtorKey := .src 7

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

/-- `f4(n)`: shared list (`rc = 2`), dynamic `reset`/`reuse` fallback, free-list recycling,
and inline `natBeq` boolean dispatch! -/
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
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  match typecheckWithoutTables (prog.toField PrimSpec.GF) with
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
  return fbipFired && prog.noMemoize

#guard smokeCheck == .ok true

private def smokeEval : Except String (Nat × Nat) := do
  let (_, prog) ← compileFirToMutable smokeFir
  let r0 ← match smokeRun prog (entryName 0) [.field (4 : PrimSpec.GF)] 8000 with
    | .error e => throw e
    | .ok (.field v) =>
      if v == (14 : PrimSpec.GF) then pure 14 else throw s!"unexpected main0 result: {repr v}"
    | .ok other => throw s!"unexpected non-field main0 result: {repr other}"
  let r1 ← match smokeRun prog (entryName 1) [.field (4 : PrimSpec.GF)] 12000 with
    | .error e => throw e
    | .ok (.field v) =>
      if v == (30 : PrimSpec.GF) then pure 30 else throw s!"unexpected main1 result: {repr v}"
    | .ok other => throw s!"unexpected non-field main1 result: {repr other}"
  return (r0, r1)

#guard smokeEval == .ok (14, 30)

/-- Direct `Own.Plain` test exercising `.ensureUnique`, `.reset`, and `.dropSlot`. -/
private def smokeDropAndEnsureUnique : Except String Nat := do
  let body0 : IxCC.Own.Plain.Code :=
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
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  match smokeRun prog (entryName 0) [.field (7 : PrimSpec.GF)] 8000 with
  | .error e => throw e
  | .ok (.field v) =>
    if v == (14 : PrimSpec.GF) then pure 14 else throw s!"unexpected result: {repr v}"
  | .ok other => throw s!"unexpected non-field result: {repr other}"

#guard smokeDropAndEnsureUnique == .ok 14

/-- End-to-end test of 64-bit `Nat` (`> 2^32`, `gcd`, `pow`, bitwise/shifts) and Stage-W1
fixed-width word ops (`UInt8`/`UInt16`/`UInt32`/`UInt64`, including `p_land32`/`p_lor32`/
`p_xor32` and `UInt64.toUInt32`). -/
private def smokeNat64AndWords : Except String Nat := do
  -- f0(x):
  --   v1 = gcd(1071, 462) = 21
  --   v2 = pow(3, 5) = 243
  --   v3 = (x + 2^33) - 2^33 = x  (exercises > 2^32 limbs!)
  --   v4 = UInt8.add(250, 10) = 4
  --   v5 = UInt8.sub(3, 10) = 249
  --   v6 = UInt8.neg(1) = 255
  --   v7 = UInt8.complement(15) = 240
  --   v8 = UInt8.shiftLeft(1, 9) = 2
  --   v9 = UInt64.toUInt8(0x1234) = 0x34 = 52
  --   v10 = UInt32.xor(UInt32.lor(0xF0, 0x05), UInt32.land(0xFF, 0x0F)) = 0xF5 ^^^ 0x0F = 0xFA = 250
  --   v11 = UInt64.toUInt32(2^33 + 7) = 7
  --   return v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11
  --   for x = 10: 1076 + 250 + 7 = 1333
  let body0 : IxCC.Fir.Code :=
    .bind 1 (.prim .natGcd [.lit (.nat 1071), .lit (.nat 462)]) <|
    .bind 2 (.prim .natPow [.lit (.nat 3), .lit (.nat 5)]) <|
    .bind 3 (.prim .natAdd [.var 0, .lit (.nat (2 ^ 33))]) <|
    .bind 4 (.prim .natSub [.var 3, .lit (.nat (2 ^ 33))]) <|
    .bind 5 (.prim (.word .w8 .add) [.lit (.nat 250), .lit (.nat 10)]) <|
    .bind 6 (.prim (.word .w8 .sub) [.lit (.nat 3), .lit (.nat 10)]) <|
    .bind 7 (.prim (.word .w8 .neg) [.lit (.nat 1)]) <|
    .bind 8 (.prim (.word .w8 .complement) [.lit (.nat 15)]) <|
    .bind 9 (.prim (.word .w8 .shiftLeft) [.lit (.nat 1), .lit (.nat 9)]) <|
    .bind 10 (.prim (.word .w64 (.convert .w8)) [.lit (.nat 0x1234)]) <|
    .bind 11 (.prim (.word .w32 .lor) [.lit (.nat 0xF0), .lit (.nat 0x05)]) <|
    .bind 12 (.prim (.word .w32 .land) [.lit (.nat 0xFF), .lit (.nat 0x0F)]) <|
    .bind 13 (.prim (.word .w32 .xor) [.var 11, .var 12]) <|
    .bind 14 (.prim (.word .w64 (.convert .w32)) [.lit (.nat (2 ^ 33 + 7))]) <|
    .bind 15 (.prim .natAdd [.var 1, .var 2]) <|
    .bind 16 (.prim .natAdd [.var 15, .var 4]) <|
    .bind 17 (.prim .natAdd [.var 16, .var 5]) <|
    .bind 18 (.prim .natAdd [.var 17, .var 6]) <|
    .bind 19 (.prim .natAdd [.var 18, .var 7]) <|
    .bind 20 (.prim .natAdd [.var 19, .var 8]) <|
    .bind 21 (.prim .natAdd [.var 20, .var 9]) <|
    .bind 22 (.prim .natAdd [.var 21, .var 10]) <|
    .bind 23 (.prim .natAdd [.var 22, .var 13]) <|
    .bind 24 (.prim .natAdd [.var 23, .var 14]) <|
    .ret (.var 24)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], vars := 25, body := body0 }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := smokeCtors, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  match smokeRun prog (entryName 0) [.field (10 : PrimSpec.GF)] 25000 with
  | .error e => throw e
  | .ok (.field v) => pure (ZMod.val v)
  | .ok other => throw s!"unexpected non-field result: {repr other}"

#guard smokeNat64AndWords == .ok 1333

/-- End-to-end test of `compileFirToMutable` (`firHasArrPrim = true` → `liveMapArr`) exercising
all 12 dynamic `MutSlice<Val>` `Array` operations. -/
private def smokeArrays : Except String Nat := do
  let body0 : IxCC.Fir.Code :=
    .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
    .bind 2 (.prim (.arr .push) [.var 1, .lit (.nat 10)]) <|
    .bind 3 (.prim (.arr .push) [.var 2, .lit (.nat 20)]) <|
    .bind 4 (.prim (.arr .push) [.var 3, .lit (.nat 30)]) <|
    .bind 5 (.prim (.arr .push) [.var 4, .lit (.nat 40)]) <|
    .bind 6 (.prim (.arr .push) [.var 5, .lit (.nat 50)]) <|
    .bind 7 (.prim (.arr .set) [.var 6, .lit (.nat 1), .lit (.nat 25)]) <|
    .bind 8 (.prim (.arr .set) [.var 7, .lit (.nat 2), .lit (.nat 35)]) <|
    .bind 9 (.prim (.arr .get) [.var 7, .lit (.nat 2)]) <|
    .bind 10 (.prim (.arr .get) [.var 8, .lit (.nat 2)]) <|
    .bind 11 (.prim (.arr .pop) [.var 8]) <|
    .bind 12 (.prim (.arr .replicate) [.lit (.nat 0), .var 0]) <|
    .bind 13 (.prim (.arr .size) [.var 12]) <|
    .bind 14 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 7)]) <|
    .bind 15 (.prim (.arr .replicate) [.lit (.nat 3), .lit (.nat 2)]) <|
    .bind 16 (.prim (.arr .append) [.var 14, .var 15]) <|
    .bind 17 (.prim (.arr .extract) [.var 11, .lit (.nat 1), .lit (.nat 10)]) <|
    .bind 18 (.prim (.arr .copySlice)
      [.var 17, .lit (.nat 1), .var 16, .lit (.nat 3), .lit (.nat 2)]) <|
    .bind 19 (.prim (.arr .toList) [.var 18]) <|
    .bind 20 (.prim (.arr .ofList) [.var 19]) <|
    .bind 21 (.prim (.arr .size) [.var 20]) <|
    .bind 22 (.prim (.arr .get) [.var 20, .lit (.nat 0)]) <|
    .bind 23 (.prim (.arr .get) [.var 20, .lit (.nat 3)]) <|
    .bind 24 (.prim (.arr .get) [.var 20, .lit (.nat 4)]) <|
    .bind 25 (.prim .natAdd [.var 9, .var 10]) <|
    .bind 26 (.prim .natAdd [.var 25, .var 13]) <|
    .bind 27 (.prim .natAdd [.var 26, .var 21]) <|
    .bind 28 (.prim .natAdd [.var 27, .var 22]) <|
    .bind 29 (.prim .natAdd [.var 28, .var 23]) <|
    .bind 30 (.prim .natAdd [.var 29, .var 24]) <|
    .ret (.var 30)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], vars := 31, body := body0 }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := smokeCtors, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  match smokeRun prog (entryName 0) [.field (99 : PrimSpec.GF)] 30000 with
  | .error e => throw e
  | .ok (.field v) => pure (ZMod.val v)
  | .ok other => throw s!"unexpected non-field result: {repr other}"

#guard smokeArrays == .ok 152

/-- Direct `Own.Plain` test exercising `rt_ensure_unique` on a shared array (`rc = 2`),
`rt_arr_replicate` / `rt_arr_dec_range` on heap-allocated `List.cons` elements, CoW `push`/`pop`,
and `pop` to empty (`Arr0`). -/
private def smokeArrayEnsureUniqueAndHeapElems : Except String Nat := do
  let body0 : IxCC.Own.Plain.Code :=
    .bind 1 (.ctor cNil []) <|
    .bind 2 (.ctor cCons [.var 0, .var 1]) <|
    .bind 3 (.prim .natAdd [.var 0, .lit (.nat 10)]) <|
    .bind 4 (.ctor cCons [.var 3, .var 1]) <|
    .bind 5 (.prim (.arr .replicate) [.lit (.nat 3), .var 2]) <|
    .act (.inc 5 1) <|
    .ensureUnique 6 5 <|
    .act (.inc 4 1) <|
    .bind 7 (.prim (.arr .set) [.var 6, .lit (.nat 0), .var 4]) <|
    .act (.inc 7 1) <|
    .bind 8 (.prim (.arr .push) [.var 7, .var 4]) <|
    .bind 9 (.prim (.arr .pop) [.var 7]) <|
    .bind 10 (.prim (.arr .pop) [.var 9]) <|
    .bind 11 (.prim (.arr .pop) [.var 10]) <|
    .bind 12 (.prim (.arr .pop) [.var 11]) <|
    .bind 13 (.prim (.arr .get) [.var 5, .lit (.nat 0)]) <|
    .bind 14 (.proj 13 kListCons 0) <|
    .bind 15 (.prim (.arr .get) [.var 8, .lit (.nat 0)]) <|
    .bind 16 (.proj 15 kListCons 0) <|
    .bind 17 (.prim (.arr .get) [.var 8, .lit (.nat 3)]) <|
    .bind 18 (.proj 17 kListCons 0) <|
    .bind 19 (.prim (.arr .size) [.var 12]) <|
    .act (.dec 5) <|
    .act (.dec 8) <|
    .act (.dec 12) <|
    .bind 20 (.prim .natAdd [.var 14, .var 16]) <|
    .bind 21 (.prim .natAdd [.var 20, .var 18]) <|
    .bind 22 (.prim .natAdd [.var 21, .var 19]) <|
    .ret (.var 22)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], body := .ret (.var 0) }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := smokeCtors, known := smokeKnown }
  let P : IxCC.Own.Plain.Program :=
    { source := fir, bodies := IxCC.Src.NatMap.ofList [(0, body0)] }
  let prog ← lowerOwnPlain P
  match smokeRun prog (entryName 0) [.field (5 : PrimSpec.GF)] 30000 with
  | .error e => throw e
  | .ok (.field v) => pure (ZMod.val v)
  | .ok other => throw s!"unexpected non-field result: {repr other}"

#guard smokeArrayEnsureUniqueAndHeapElems == .ok 35

/-- End-to-end test of:
1. All 3 size-class buckets (`.small` arity 2, `.medium` arity 4, `.large` arity 6);
2. Cross-class `reset`/`reuse` (`.small` slot reused by `.medium`, `.medium` slot reused by `.large`,
   including static `uniq = true` cross-class reuse);
3. Certified `dcePurePrimFir` eliminating dead `let _ := Nat.pow 2 64` (which would otherwise
   trap strict 64-bit `p_pow`!);
4. Non-recursive JP elimination & inlining (dead JP, 1-use JP, tiny 2-use JP → ZERO lifted JP
   functions emitted!). -/
private def smokeSizeClassesDceAndJpInline : Except String (Nat × Bool) := do
  let ctors3 : List IxCC.Lam.CtorInfo :=
    smokeCtors ++ [
      { key := kQuad, tag := 0, arity := 4 },
      { key := kHex, tag := 0, arity := 6 }
    ]
  let cQuad : CtorInfo :=
    { key := kQuad, tag := 0, nobj := 4, fieldKinds := List.replicate 4 .shared }
  let cHex : CtorInfo :=
    { key := kHex, tag := 0, nobj := 6, fieldKinds := List.replicate 6 .shared }
  -- Part A: compileFirToMutable with dead `Nat.pow 2 64`, medium/large ctors, and 3 non-rec JPs:
  --   jp 0 (dead), jp 1 (2-use tiny leaf: returns p + x), jp 2 (1-use: constructs Hex & projects)
  let firBody : IxCC.Fir.Code :=
    .bind 1 (.prim .natPow [.lit (.nat 2), .lit (.nat 64)]) <|
    .jp 0 [2] false (.ret (.var 2)) <|
    .jp 1 [3] false (.bind 4 (.prim .natAdd [.var 3, .var 0]) (.ret (.var 4))) <|
    .jp 2 [5] false
      (.bind 6 (.ctor cQuad [.var 5, .lit (.nat 2), .lit (.nat 3), .lit (.nat 4)]) <|
       .bind 7 (.proj 6 kQuad 0) <|
       .bind 8 (.proj 6 kQuad 3) <|
       .bind 9 (.ctor cHex [.var 7, .var 8, .lit (.nat 1), .lit (.nat 1), .lit (.nat 1), .lit (.nat 1)]) <|
       .bind 10 (.proj 9 kHex 0) <|
       .bind 11 (.proj 9 kHex 1) <|
       .bind 12 (.prim .natAdd [.var 10, .var 11]) <|
       .jmp 1 [.var 12]) <|
    .bind 13 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
    .case 13 [
      .mk kBoolTrue (.jmp 1 [.lit (.nat 100)]),
      .mk kBoolFalse (.jmp 2 [.var 0])
    ] none
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], vars := 14, joins := 3, body := firBody }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := ctors3, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  let noLiftedJps := !(prog.functions.any fun f => f.name.startsWith "j0_")
  let rA ← match smokeRun prog (entryName 0) [.field (10 : PrimSpec.GF)] 25000 with
    | .error e => throw s!"Part A: {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"Part A non-field: {repr other}"
  -- Part B: Direct Own.Plain cross-class reset/reuse (Small -> Medium -> Large with uniq = true)
  let bodyB : IxCC.Own.Plain.Code :=
    .bind 1 (.ctor cCons [.var 0, .lit (.nat 1)]) <|
    .reset 0 1 cCons [none, none] true <|
    .reuse 2 0 cQuad [.var 0, .lit (.nat 2), .lit (.nat 3), .lit (.nat 4)] true <|
    .act (.inc 2 1) <|
    .ensureUnique 3 2 <|
    .act (.dec 2) <|
    .reset 1 3 cQuad [none, none, none, none] true <|
    .reuse 4 1 cHex [.var 0, .lit (.nat 5), .lit (.nat 6), .lit (.nat 7), .lit (.nat 8), .lit (.nat 9)] true <|
    .bind 5 (.proj 4 kHex 0) <|
    .bind 6 (.proj 4 kHex 5) <|
    .act (.dec 4) <|
    .bind 7 (.prim .natAdd [.var 5, .var 6]) <|
    .ret (.var 7)
  let fnB : Fun := { key := .const 0 [], params := [(0, .tobj)], body := .ret (.var 0) }
  let firB : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fnB)]
      size := 1, exports := [0], ctors := ctors3, known := smokeKnown }
  let PB : IxCC.Own.Plain.Program :=
    { source := firB, bodies := IxCC.Src.NatMap.ofList [(0, bodyB)] }
  let progB ← lowerOwnPlain PB
  let rB ← match smokeRun progB (entryName 0) [.field (10 : PrimSpec.GF)] 25000 with
    | .error e => throw s!"Part B: {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"Part B non-field: {repr other}"
  -- rA = (10 + 4) + 10 = 24; rB = 10 + 9 = 19; rA + rB = 43
  return (rA + rB, noLiftedJps)

#guard smokeSizeClassesDceAndJpInline == .ok (43, true)

/-- Concrete verification of exact join-point capture:
a multi-use lifted JP `j0_0` defined after 5 live preceding `let` bindings (`v1..v5`, all used in
`k` so `dcePurePrimFir` retains them in `vm`) captures ONLY the 1 variable (`x0`) actually used in
its body — yielding `params.length == 3` (`fl`, `l0`, `p`) instead of `8` (`fl`, `l0..l5`, `p`). -/
private def smokeExactJpCapture : Except String (Nat × Nat × Nat) := do
  let firBody : IxCC.Fir.Code :=
    .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
    .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
    .bind 3 (.prim .natAdd [.var 0, .lit (.nat 3)]) <|
    .bind 4 (.prim .natAdd [.var 0, .lit (.nat 4)]) <|
    .bind 5 (.prim .natAdd [.var 0, .lit (.nat 5)]) <|
    .jp 0 [6] false
      (.case 6 [
        .mk kNatZero (.ret (.var 0)),
        .mk kNatSucc
          (.bind 7 (.proj 6 kNatSucc 0)
            (.bind 8 (.prim .natAdd [.var 0, .var 7])
              (.ret (.var 8))))
      ] none)
      (.bind 9 (.prim .natAdd [.var 1, .var 2]) <|
       .bind 10 (.prim .natAdd [.var 9, .var 3]) <|
       .bind 11 (.prim .natAdd [.var 10, .var 4]) <|
       .bind 12 (.prim .natAdd [.var 11, .var 5]) <|
       .bind 13 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
       .case 13 [
         .mk kBoolTrue (.jmp 0 [.var 1]),
         .mk kBoolFalse (.jmp 0 [.var 12])
       ] none)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], vars := 14, joins := 1, body := firBody }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := smokeCtors, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  let some jpFn := prog.functions.find? (·.name == "j0_0")
    | throw "expected lifted join point j0_0"
  let r10 ← match smokeRun prog (entryName 0) [.field (10 : PrimSpec.GF)] 12000 with
    | .error e => throw s!"eval(10): {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"eval(10) non-field: {repr other}"
  let r0 ← match smokeRun prog (entryName 0) [.field (0 : PrimSpec.GF)] 12000 with
    | .error e => throw s!"eval(0): {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"eval(0) non-field: {repr other}"
  return (r10, r0, jpFn.params.length)

#guard smokeExactJpCapture == .ok (74, 0, 3)

mutual

private def countReads : MutExpr Nat → Nat
  | .literal _ | .var _ => 0
  | .tuple items | .construct _ _ items | .call _ items => countReadsList items
  | .read v => 1 + countReads v
  | .project v _ | .store v | .load v | .alloc v | .sliceLen v | .neg v | .hint _ v _ =>
    countReads v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
    countReads v + countReads b
  | .sliceWrite a b c | .sliceSub a b c =>
    countReads a + countReads b + countReads c
  | .matchValue s arms => countReads s + countReadsArms arms

private def countReadsList : List (MutExpr Nat) → Nat
  | [] => 0
  | e :: es => countReads e + countReadsList es

private def countReadsArms : List (MutPattern Nat × MutExpr Nat) → Nat
  | [] => 0
  | (_, e) :: rest => countReads e + countReadsArms rest

end

mutual

private def countCallsTo (target : String) : MutExpr Nat → Nat
  | .literal _ | .var _ => 0
  | .tuple items | .construct _ _ items => countCallsToList target items
  | .call nm items => (if nm == target then 1 else 0) + countCallsToList target items
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v
  | .neg v | .hint _ v _ => countCallsTo target v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
    countCallsTo target v + countCallsTo target b
  | .sliceWrite a b c | .sliceSub a b c =>
    countCallsTo target a + countCallsTo target b + countCallsTo target c
  | .matchValue s arms => countCallsTo target s + countCallsToArms target arms

private def countCallsToList (target : String) : List (MutExpr Nat) → Nat
  | [] => 0
  | e :: es => countCallsTo target e + countCallsToList target es

private def countCallsToArms (target : String) : List (MutPattern Nat × MutExpr Nat) → Nat
  | [] => 0
  | (_, e) :: rest => countCallsTo target e + countCallsToArms target rest

end

/-- Unit test for Optimization 1 (Miss + Hoist + `inc` preservation):
4 sequential `.proj`s on a 4-field struct (`Quad`) with interleaved `.inc` actions lower
with ONLY 1 `.read` (instead of 4), typecheck, and evaluate to the exact field sum. -/
private def smokeHoistFourProjWithInc : Except String (Nat × Nat) := do
  let ctorsQ : List IxCC.Lam.CtorInfo :=
    smokeCtors ++ [{ key := kQuad, tag := 0, arity := 4 }]
  let cQuad : CtorInfo :=
    { key := kQuad, tag := 0, nobj := 4, fieldKinds := List.replicate 4 .shared }
  -- f0(x): build Quad(x, x+1, x+2, x+3), then 4 sequential .proj with interleaved .inc
  let body0 : IxCC.Own.Plain.Code :=
    .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
    .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
    .bind 3 (.prim .natAdd [.var 0, .lit (.nat 3)]) <|
    .bind 4 (.ctor cQuad [.var 0, .var 1, .var 2, .var 3]) <|
    .bind 5 (.proj 4 kQuad 0) <|
    .act (.inc 5 1) <|
    .bind 6 (.proj 4 kQuad 1) <|
    .act (.inc 6 1) <|
    .bind 7 (.proj 4 kQuad 2) <|
    .act (.inc 7 1) <|
    .bind 8 (.proj 4 kQuad 3) <|
    .act (.inc 8 1) <|
    .act (.dec 4) <|
    .bind 9 (.prim .natAdd [.var 5, .var 6]) <|
    .bind 10 (.prim .natAdd [.var 9, .var 7]) <|
    .bind 11 (.prim .natAdd [.var 10, .var 8]) <|
    .ret (.var 11)
  let fn0 : Fun := { key := .const 0 [], params := [(0, .tobj)], body := .ret (.var 0) }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fn0)]
      size := 1, exports := [0], ctors := ctorsQ, known := smokeKnown }
  let P : IxCC.Own.Plain.Program :=
    { source := fir, bodies := IxCC.Src.NatMap.ofList [(0, body0)] }
  let prog ← lowerOwnPlain P
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  let some f0 := prog.functions.find? (·.name == "f0")
    | throw "missing f0"
  let reads := countReads f0.body
  let res ← match smokeRun prog (entryName 0) [.field (10 : PrimSpec.GF)] 12000 with
    | .error e => throw e
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"non-field: {repr other}"
  return (reads, res)

-- 4 sequential .proj with interleaved .inc -> 1 .read (not 4!); 10 + 11 + 12 + 13 = 46
#guard smokeHoistFourProjWithInc == .ok (1, 46)

/-- Unit test for Optimization 1 (`case` unpacked-field caching) + Optimization 2 (arity-grouped
`caseE` sharing unpacked locals across same-arity constructors):
`case` over two arity-2 constructors followed by 2 `.proj`s on the matched constructor lowers
with ONLY 1 `.read` (not 3!), typechecks, and evaluates accurately on both constructors. -/
private def smokeCaseTwoProjAndArityGroup : Except String (Nat × Nat × Nat) := do
  let kPairA : CtorKey := .src 8
  let kPairB : CtorKey := .src 9
  let ctorsP : List IxCC.Lam.CtorInfo :=
    smokeCtors ++ [
      { key := kPairA, tag := 0, arity := 2 },
      { key := kPairB, tag := 1, arity := 2 }
    ]
  let cPairA : CtorInfo :=
    { key := kPairA, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
  let cPairB : CtorInfo :=
    { key := kPairB, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
  -- f0(p): case p of PairA => proj0 + proj1 | PairB => proj0 * proj1
  let fnDispatch : Fun :=
    { key := .const 0 []
      params := [(0, .tobj)]
      vars := 7
      joins := 0
      body :=
        .case 0 [
          .mk kPairA
            (.bind 1 (.proj 0 kPairA 0) <|
             .bind 2 (.proj 0 kPairA 1) <|
             .bind 3 (.prim .natAdd [.var 1, .var 2]) <|
             .ret (.var 3)),
          .mk kPairB
            (.bind 4 (.proj 0 kPairB 0) <|
             .bind 5 (.proj 0 kPairB 1) <|
             .bind 6 (.prim .natMul [.var 4, .var 5]) <|
             .ret (.var 6))
        ] none }
  -- f1(x): call f0(PairA(x, 3)) + call f0(PairB(x, 5))
  let fnMainP : Fun :=
    { key := .const 1 []
      params := [(0, .tobj)]
      vars := 6
      joins := 0
      body :=
        .bind 1 (.ctor cPairA [.var 0, .lit (.nat 3)]) <|
        .bind 2 (.call 0 [.var 1]) <|
        .bind 3 (.ctor cPairB [.var 0, .lit (.nat 5)]) <|
        .bind 4 (.call 0 [.var 3]) <|
        .bind 5 (.prim .natAdd [.var 2, .var 4]) <|
        .ret (.var 5) }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fnDispatch), (1, fnMainP)]
      size := 2, exports := [1], ctors := ctorsP, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  let some f0 := prog.functions.find? (·.name == "f0")
    | throw "missing f0"
  let reads := countReads f0.body
  let res4 ← match smokeRun prog (entryName 0) [.field (4 : PrimSpec.GF)] 12000 with
    | .error e => throw e
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"non-field: {repr other}"
  let res7 ← match smokeRun prog (entryName 0) [.field (7 : PrimSpec.GF)] 12000 with
    | .error e => throw e
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"non-field: {repr other}"
  -- x = 4: (4 + 3) + (4 * 5) = 27; x = 7: (7 + 3) + (7 * 5) = 45
  return (reads, res4, res7)

-- case + 2 .proj per arm across two arity-2 constructors -> 1 .read total (not 3+!)
#guard smokeCaseTwoProjAndArityGroup == .ok (1, 27, 45)

/-- Unit test for Optimization 3 (known-size-class `reuseE` specialization):
same-class `reset` + `reuse` (e.g. `fnIncList` on `List.cons`) emits ZERO cross-class
`rt_free_push_{s,m,l}` calls. -/
private def smokeSameClassReuseNoFreePush : Except String (Nat × Nat) := do
  let (_, prog) ← compileFirToMutable smokeFir
  let some f1 := prog.functions.find? (·.name == "f1")
    | throw "missing f1 (fnIncList)"
  let freePushes :=
    countCallsTo rtFreePushSName f1.body +
    countCallsTo rtFreePushMName f1.body +
    countCallsTo rtFreePushLName f1.body
  let reads := countReads f1.body
  return (freePushes, reads)

-- fnIncList (dynamic reset): 0 cross-class rt_free_push calls; 3 reads (1 in case + 2 in dynamic reset, 0 in projections)
#guard smokeSameClassReuseNoFreePush == .ok (0, 3)

end SmokeTest

end IxCCAiur.Mutable
