import IxCCAiur.Mutable.Runtime
import IxCCAiur.Mutable.StarkFirOpt
import IxCCAiur.Mutable.ShapeInfer
import IxCC.Own.Plain.Program
import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Live
import Aiur.Mutable.Typecheck
import Aiur.Mutable.Eval
import Std.Data.HashSet

set_option autoImplicit false

/-! # Typed Unboxed Full-RC Leaking Perceus/FBIP `IxCC.Own.Plain → Aiur.Mutable` Lowering (`IxCCAiur.Mutable.Lower`)

Lowers a certified Perceus/FBIP ownership program (`IxCC.Own.Plain.Program`) together with a
`ShapeCert` (inferred by `IxCCAiur.Mutable.ShapeInfer.inferMutableShapeCert`) into a
Mutable Aiur program (`Aiur.Mutable.MutProgram Nat`) with:
- **100% mutable heap pointers and slices (`MutPtr` / `MutSlice`)** — zero immutable `.store`
  or `.load` operations (`lowerOwnPlain_noImmutablePtrs`);
- **Typed unboxed `MutRep` lowering (`#4`)** — variables, function parameters, returns, and
  join-point captures/parameters are carried at their unboxed `MutRep` (`irr` 0 cols,
  `u8`/`u16`/`u32`/`enum`/`ptr sc` 1 col, `u64`/`arr` 2 cols, `val` 3 cols), with fail-closed
  pure-safe coercions (`coerceRep`) enforcing `EncRepVal` unconditionally for any `ShapeCert`;
- **Dedicated 4-col `ArrCell` (`Val::PA`) + unboxed `ArrVal`** — dynamic arrays live in
  dedicated `ArrCell::Live(rc, len, data)` cells instead of 9-col `CellS`, with inline
  `ArrVal::Arr0` for `.empty` and 1-col index `rt_arr_get_u32`;
- **Certified `#3` RC elision, direct class/array/c0+single RC, word fast paths & pure-fn demotion**:
  - 0-instruction RC & `ensureUnique` on scalar reps (`irr`, `u8`, `u16`, `u32`, `u64`, `enum`),
    preserving `LoadedMap` across scalar `.dec`;
  - Direct `rt_rc_inc_<sc>`/`rt_rc_dec_<sc>`/`rt_ensure_unique_<sc>` on `.ptr sc`, inline
    1-branch `ArrVal` dispatch on `.arr`, and fail-closed 2-arm `C0`/`P<sc>` dispatch on
    `c0+single sc` shapes (`List`, `Option`, `Level`);
  - `ConstNatMap` constant-shift & constant-mask fast paths (`>>> 32/16/48/49/50`, `<<< 32/16/48`,
    `&&& 1/3/0xFF/0xFFFF/0xFFFF_FFFF/0xFFFF_FFFC`, 0-lookup `complement`/`neg`, 1-lookup `p_u8_bitops`);
  - `demotePureMutFns` fixpoint demoting every transitively RAM-free user/JP/entry function to
    `isMutable := false` (eliminating timestamps & `tJoin` constraints while preserving
    `noMemoize := true` and `noImmutablePtrs = true`);
- **Global zero-memoization (`noMemoize := true`)** (`lowerOwnPlain_noMemoize`, `lowerOwnPlain_hasPrims`);
- **Non-recursive join-point elimination, inlining & exact typed capture**;
- **Certified STARK FIR optimizer + ShapeInfer + Fail-closed Perceus producer cascade**
  (`compileFirToMutable`).
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCC.Fir (Var FunId JoinId Arg Rhs)
open IxCC.Key (CtorKey)

/-! ## Lowering Context, Typed Variable Maps, Constant Map, and Coercions -/

structure Cx where
  F : IxCC.Fir.Program
  cert : IxCC.Fir.Shape.ShapeCert := IxCC.Fir.ShapeInfer.trivial F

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
`List.cons` (arity 2), excluding the reserved array key `.arr`. -/
def Cx.listIndices (cx : Cx) : Option (Nat × Nat) := do
  let nilK ← cx.F.known.listNil
  let consK ← cx.F.known.listCons
  if nilK == .arr || consK == .arr then none
  let (iNil, eNil) ← cx.ctorEntry? nilK
  let (iCons, eCons) ← cx.ctorEntry? consK
  if eNil.arity == 0 && eCons.arity == 2 then some (iNil, iCons) else none

def Cx.repOf (cx : Cx) (sh : IxCC.Shape.Shape) : MutRep :=
  mutRepOfShape cx.F cx.cert sh

def Cx.funParamShape (cx : Cx) (g : FunId) (i : Nat) : IxCC.Shape.Shape :=
  ((cx.cert.fn g).params[i]?).getD .any

def Cx.funParamRep (cx : Cx) (g : FunId) (i : Nat) : MutRep :=
  cx.repOf (cx.funParamShape g i)

def Cx.funParamReps (cx : Cx) (g : FunId) (n : Nat) : List MutRep :=
  (List.range n).map (cx.funParamRep g)

def Cx.funRetRep (cx : Cx) (g : FunId) : MutRep :=
  cx.repOf (cx.cert.fn g).ret

def Cx.varShape (cx : Cx) (fid : FunId) (x : Var) : IxCC.Shape.Shape :=
  (cx.cert.fn fid).var x

def Cx.varRep (cx : Cx) (fid : FunId) (x : Var) : MutRep :=
  cx.repOf (cx.varShape fid x)

def Cx.varSingleC0 (cx : Cx) (fid : FunId) (x : Var) : Option SizeClass :=
  singleC0ClassOfShape cx.F cx.cert (cx.varShape fid x)

def Cx.funParamSingleC0 (cx : Cx) (g : FunId) (i : Nat) : Option SizeClass :=
  singleC0ClassOfShape cx.F cx.cert (cx.funParamShape g i)

/-- Local binding of a Fir variable in Mutable Aiur: fresh name `l<n>`, static `MutRep`,
and optional `c0 + single sc` hint (for `.val` bindings like `List`, `Option`, `Level`). -/
structure VarBinding where
  name : String
  rep : MutRep
  singleC0 : Option SizeClass := none
  deriving Repr, Inhabited

/-- Map from Fir variables to typed Mutable Aiur bindings. -/
abbrev VarMap := List (Var × VarBinding)

/-- Map from `(x, key)` to the already-unpacked fresh Aiur `Val` field local names
`[f0, ..., f_{arity-1}]` bound by an enclosing `case x` or hoisted `.proj x key _`. -/
abbrev LoadedMap := List (Var × CtorKey × List String)

/-- Map from Fir variables to statically known exact `Nat` constants (`< 2^64`). -/
abbrev ConstNatMap := List (Var × Nat)

/-- Look up the cached unpacked `Val` field local name for `(x, key, i)` in `loaded`. -/
def lookupLoadedField (loaded : LoadedMap) (x : Var) (key : CtorKey) (i : Nat) : Option String :=
  match loaded.find? (fun e => e.1 == x && e.2.1 == key) with
  | some (_, _, fNames) => fNames[i]?
  | none => none

/-- Look up an exact known `Nat` constant (`< 2^64`) for a Fir argument. -/
def lookupConstNat (cn : ConstNatMap) : Arg → Option Nat
  | .lit (.nat n) => if n < natLimit then some n else none
  | .var x => cn.lookup x
  | _ => none

def killCnVar (x : Var) (cn : ConstNatMap) : ConstNatMap :=
  cn.filter (·.1 != x)

def killCnVars (xs : List Var) (cn : ConstNatMap) : ConstNatMap :=
  cn.filter fun e => !xs.contains e.1

def filterCn (cn : ConstNatMap) (vm : VarMap) : ConstNatMap :=
  cn.filter fun e => (vm.lookup e.1).isSome

/-- Zero-RAM-op, pure-safe, fail-closed coercion from `src` to `dst`, unconditionally
enforcing `EncRepVal dst` without trusting `ShapeCert`. -/
def coerceRep (src dst : MutRep) (e : MutExpr Nat) : MutExpr Nat :=
  if src == dst then e
  else match src, dst with
  | .irr, .val => seqE e valEE
  | .irr, _ => seqE e (trapForRep dst "coerce: irr mismatch")
  | .u8, .u16 | .u8, .u32 => e
  | .u8, .u64 => .tuple [e, litE 0]
  | .u8, .val => valNE e (litE 0)
  | .u8, _ => seqE e (trapForRep dst "coerce: u8 mismatch")
  | .u16, .u8 => letE "_c" e (seqE (.call "u8_range" [varE "_c"]) (varE "_c"))
  | .u16, .u32 => e
  | .u16, .u64 => .tuple [e, litE 0]
  | .u16, .val => valNE e (litE 0)
  | .u16, _ => seqE e (trapForRep dst "coerce: u16 mismatch")
  | .u32, .u8 => letE "_c" e (seqE (.call "u8_range" [varE "_c"]) (varE "_c"))
  | .u32, .u16 => letE "_c" e (seqE (.call "p_range16" [varE "_c"]) (varE "_c"))
  | .u32, .u64 => .tuple [e, litE 0]
  | .u32, .val => valNE e (litE 0)
  | .u32, _ => seqE e (trapForRep dst "coerce: u32 mismatch")
  | .u64, .u8 =>
    .letValue (.tuple [.bind "_clo", .bind "_chi"]) e
      (seqE (.call "p_check_w8" [varE "_clo", varE "_chi"]) (varE "_clo"))
  | .u64, .u16 =>
    .letValue (.tuple [.bind "_clo", .bind "_chi"]) e
      (seqE (.call "p_check_w16" [varE "_clo", varE "_chi"]) (varE "_clo"))
  | .u64, .u32 =>
    .letValue (.tuple [.bind "_clo", .bind "_chi"]) e
      (seqE (.assertEq { message := some "coerce_u64_u32" } (varE "_chi") (litE 0)) (varE "_clo"))
  | .u64, .val =>
    .letValue (.tuple [.bind "_clo", .bind "_chi"]) e
      (valNE (varE "_clo") (varE "_chi"))
  | .u64, _ => seqE e (trapForRep dst "coerce: u64 mismatch")
  | .enum, .val => valC0E e
  | .enum, _ => seqE e (trapForRep dst "coerce: enum mismatch")
  | .ptr sc, .val => valPtrOfE sc e
  | .ptr _, _ => seqE e (trapForRep dst "coerce: ptr mismatch")
  | .arr, .val =>
    .matchValue e [
      (pArrVal0, valArr0E),
      (pArrValSome (.bind "_cp"), valPAE (varE "_cp"))
    ]
  | .arr, _ => seqE e (trapForRep dst "coerce: arr mismatch")
  | .val, .irr =>
    .matchValue e [
      (pValE, unitE),
      (.wildcard, trapUnitE "coerce: expected E")
    ]
  | .val, .u8 =>
    .matchValue e [
      (pValN (.bind "_clo") (.bind "_chi"),
        seqE (.call "p_check_w8" [varE "_clo", varE "_chi"]) (varE "_clo")),
      (.wildcard, trapFieldE "coerce: expected u8")
    ]
  | .val, .u16 =>
    .matchValue e [
      (pValN (.bind "_clo") (.bind "_chi"),
        seqE (.call "p_check_w16" [varE "_clo", varE "_chi"]) (varE "_clo")),
      (.wildcard, trapFieldE "coerce: expected u16")
    ]
  | .val, .u32 =>
    .matchValue e [
      (pValN (.bind "_clo") (.bind "_chi"),
        seqE (.assertEq { message := some "coerce_val_u32" } (varE "_chi") (litE 0)) (varE "_clo")),
      (.wildcard, trapFieldE "coerce: expected u32")
    ]
  | .val, .u64 =>
    .matchValue e [
      (pValN (.bind "_clo") (.bind "_chi"), .tuple [varE "_clo", varE "_chi"]),
      (.wildcard, trapU64E "coerce: expected u64")
    ]
  | .val, .enum =>
    .matchValue e [
      (pValC0 (.bind "_ct"), varE "_ct"),
      (.wildcard, trapFieldE "coerce: expected enum")
    ]
  | .val, .ptr sc =>
    .matchValue e [
      (pValPtrOf sc (.bind "_cp"), varE "_cp")
    ]
  | .val, .arr =>
    .matchValue e [
      (pValArr0, arrVal0E),
      (pValPA (.bind "_cp"), arrValSomeE (varE "_cp")),
      (.wildcard, trapArrValE "coerce: expected arr")
    ]
  | .val, .val => e

/-! ## Join-Point Analysis and State -/

/-- Descriptor of a typed join point in lexical scope. -/
inductive JEntryL where
  | lifted (id : JoinId) (fnName : String)
      (caps : List (String × MutRep)) (paramReps : List MutRep)
  | inlined (id : JoinId)
      (caps : List (String × MutRep)) (params : List (String × MutRep))
      (bodyExpr : MutExpr Nat)
  | dead (id : JoinId)
  deriving Repr, Inhabited

def JEntryL.id : JEntryL → JoinId
  | .lifted id _ _ _ => id
  | .inlined id _ _ _ => id
  | .dead id => id

def JEntryL.caps : JEntryL → List (String × MutRep)
  | .lifted _ _ cs _ => cs
  | .inlined _ cs _ _ => cs
  | .dead _ => []

def JEntryL.capNames (ji : JEntryL) : List String :=
  ji.caps.map Prod.fst

def eraseDupsByName : List (String × MutRep) → List String → List (String × MutRep)
  | [], _ => []
  | (nm, r) :: rest, seen =>
    if seen.contains nm then eraseDupsByName rest seen
    else (nm, r) :: eraseDupsByName rest (nm :: seen)

/-- All Aiur local `(name, rep)` pairs currently live in `vm` or captured by enclosing JPs. -/
def liveCaps (vm : VarMap) (jenv : List JEntryL) : List (String × MutRep) :=
  eraseDupsByName
    (vm.map (fun (_, vb) => (vb.name, vb.rep)) ++ jenv.flatMap JEntryL.caps) []

/-- Extend `vm` with typed bindings pairwise left-to-right (matching `Own.bindAll`). -/
def bindVm (vm : VarMap) : List Var → List VarBinding → VarMap
  | x :: xs, vb :: vbs => bindVm ((x, vb) :: vm) xs vbs
  | _, _ => vm

/-- Bind freshly allocated join-point parameter names to jump argument expressions left-to-right. -/
def bindLets : List String → List (MutExpr Nat) → MutExpr Nat → MutExpr Nat
  | p :: ps, a :: as, body => letE p a (bindLets ps as body)
  | _, _, body => body

mutual

/-- Count free occurrences of `.jmp j _` inside `Own.Plain.Code`, respecting shadowing on inner
`.jp j' ...`. -/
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

/-- True iff `c` is a small leaf continuation with no `.jp` or `.case`. -/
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
  | .dropSlot _ k => codeProjectsKeyBeforeMut z key k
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
  | .reset .. | .reuse .. | .ensureUnique ..
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsProjectsKeyBeforeMut (z : Var) (key : CtorKey) : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest =>
    codeProjectsKeyBeforeMut z key b || altsProjectsKeyBeforeMut z key rest

def optProjectsKeyBeforeMut (z : Var) (key : CtorKey) : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => codeProjectsKeyBeforeMut z key c

end

def argUsedVars : Arg → List Var
  | .var x => [x]
  | .lit _ | .erased => []

def rhsUsedVars : Rhs → List Var
  | .arg a => argUsedVars a
  | .ctor _ as | .prim _ as | .call _ as => as.flatMap argUsedVars
  | .proj x _ _ => [x]

def actUsedVars : IxCC.Own.Plain.Action → List Var
  | .inc x _ | .dec x => [x]

private def addNeededVar (vm : VarMap) (boundVars : List Var) (x : Var) : List String :=
  if boundVars.contains x then []
  else match vm.lookup x with
    | some vb => [vb.name]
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

/-- Exact duplicate-free list of outer `(name, rep)` pairs from `liveCaps vm jenv` actually
needed by join point `j` with parameters `ps` and body `body`. -/
def neededCaps (vm : VarMap) (jenv : List JEntryL) (ps : List Var) (j : JoinId)
    (isRec : Bool) (body : IxCC.Own.Plain.Code) : List (String × MutRep) :=
  let used := (codeNeededNames vm jenv ps (if isRec then [j] else []) body).eraseDups
  (liveCaps vm jenv).filter fun (nm, _) => used.contains nm

/-- Fail-closed restriction of `vm`: keep only unshadowed bindings whose local name lies in
`capNames` (never uncovering an older shadowed binding). -/
def filterVm (vm : VarMap) (capNames : List String) : VarMap :=
  vm.filter fun (x, vb) =>
    capNames.contains vb.name &&
      match vm.lookup x with
      | some vb0 => vb0.name == vb.name
      | none => false

/-- Fail-closed restriction of `jenv`: keep each entry whose captured names all lie in `capNames`
and replace every other entry with `.dead ji.id`. -/
def filterJenv (jenv : List JEntryL) (capNames : List String) : List JEntryL :=
  jenv.map fun ji =>
    if ji.capNames.all (capNames.contains ·) then ji else .dead ji.id

mutual

/-- Structural AST node count of a `MutExpr Nat`, bounding multi-use JP inlining. -/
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

/-- Distinct non-zero payload arities among `alts` eligible for unpacked-field caching. -/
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

/-! ## Unboxed Arguments, Word & Nat Primitives, Array Ops, Projections, Reset/Reuse, Case -/

/-- Lower a Fir `Arg` to its natural `(MutRep, MutExpr Nat)` without boxing. -/
def argWithRep (vm : VarMap) : Arg → Except String (MutRep × MutExpr Nat)
  | .var x =>
    match vm.lookup x with
    | some vb => pure (vb.rep, varE vb.name)
    | none => throw s!"unbound variable {x}"
  | .lit (.nat n) =>
    if n < 2 ^ 8 then pure (.u8, litE n)
    else if n < 2 ^ 16 then pure (.u16, litE n)
    else if n < 2 ^ 32 then pure (.u32, litE n)
    else if n < natLimit then pure (.u64, .tuple [litE (n % limbLimit), litE (n / limbLimit)])
    else throw s!"literal {n} >= 2^64"
  | .lit (.str _) => throw "string literals are not supported in Mutable backend"
  | .erased => pure (.irr, unitE)

/-- Lower a Fir `Arg` and coerce it fail-closed to target representation `dst`. -/
def argCoerced (vm : VarMap) (dst : MutRep) (a : Arg) : Except String (MutExpr Nat) := do
  let (src, e) ← argWithRep vm a
  return coerceRep src dst e

/-- Lower a list of Fir `Arg`s, coercing each element to its target representation. -/
def argsCoerced (vm : VarMap) : List MutRep → List Arg → Except String (List (MutExpr Nat))
  | [], [] => pure []
  | r :: rs, a :: as => do
    let e ← argCoerced vm r a
    let es ← argsCoerced vm rs as
    return e :: es
  | _, _ => throw "argsCoerced: arity mismatch"

/-- Lower a list of Fir `Arg`s, all coerced to `.val`. -/
def argsAsVal (vm : VarMap) (as : List Arg) : Except String (List (MutExpr Nat)) :=
  as.mapM (argCoerced vm .val)

/-- Mask an already-unboxed `(src, e)` natural down to fixed width `w`, returning `(ofWidth w, expr)`. -/
def maskToWidth (w : IxCC.Src.Width) (src : MutRep) (e : MutExpr Nat) : MutRep × MutExpr Nat :=
  let wRep := MutRep.ofWidth w
  if src.fitsWidth w then (wRep, coerceRep src wRep e)
  else match w with
  | .w64 => (.u64, coerceRep src .u64 e)
  | .w32 =>
    match src with
    | .u64 => (.u32, .letValue (.tuple [.bind "_lo", .wildcard]) e (varE "_lo"))
    | .val =>
      (.u32, .matchValue e [
        (pValN (.bind "_lo") .wildcard, varE "_lo"),
        (.wildcard, trapFieldE "word: expected Nat")
      ])
    | _ => (.u32, seqE e (trapFieldE "word: expected Nat"))
  | .w16 =>
    if src.isSmallNat then
      (.u16, .letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [e]) (varE "_lo16"))
    else
      (.u16, .letValue (.tuple [.bind "_lo", .wildcard]) (coerceRep src .u64 e)
        (.letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [varE "_lo"])
          (varE "_lo16")))
  | .w8 =>
    if src.isSmallNat then
      (.u8, .letValue (.tuple [.bind "_b0", .wildcard]) (.call "p_mask8" [e, litE 0]) (varE "_b0"))
    else
      (.u8, .letValue (.tuple [.bind "_lo", .bind "_hi"]) (coerceRep src .u64 e)
        (.letValue (.tuple [.bind "_b0", .wildcard]) (.call "p_mask8" [varE "_lo", varE "_hi"])
          (varE "_b0")))

/-- Fast constant-mask bitwise AND on an unboxed `< 2^16` or `< 2^32` value `xExpr`
(already coerced to `wRep` where `w ∈ {.w16, .w32}`), for `m < w.size`. -/
private def fastConstLandSmall (w : IxCC.Src.Width) (origRep : MutRep) (xExpr : MutExpr Nat)
    (m : Nat) : MutExpr Nat :=
  let useU16 := w == .w16 || origRep == .u8 || origRep == .u16
  if m == 0 then
    if origRep.fitsWidth w then litE 0 else seqE xExpr (litE 0)
  else if m == w.size - 1 then xExpr
  else if m == 1 then
    .letValue (.tuple [.wildcard, .bind "_r"])
      (.call (if useU16 then "p_divmod2_u16" else "p_divmod2_u32") [xExpr]) (varE "_r")
  else if m == 3 then
    .letValue (.tuple [.wildcard, .bind "_r"])
      (.call (if useU16 then "p_divmod4_u16" else "p_divmod4_u32") [xExpr]) (varE "_r")
  else if m == 0xFF then
    .letValue (.tuple [.bind "_b0", .wildcard]) (.call "p_mask8" [xExpr, litE 0]) (varE "_b0")
  else if w == .w32 && m == 0xFFFF then
    .letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [xExpr]) (varE "_lo16")
  else if (w == .w32 && m == 0xFFFF_FFFE) || (w == .w16 && m == 0xFFFE) then
    .letValue (.tuple [.bind "_q", .wildcard])
      (.call (if useU16 then "p_divmod2_u16" else "p_divmod2_u32") [xExpr])
      (mulE (litE 2) (varE "_q"))
  else if (w == .w32 && m == 0xFFFF_FFFC) || (w == .w16 && m == 0xFFFC) then
    .letValue (.tuple [.bind "_q", .wildcard])
      (.call (if useU16 then "p_divmod4_u16" else "p_divmod4_u32") [xExpr])
      (mulE (litE 4) (varE "_q"))
  else if m < 256 then
    if origRep == .u8 then
      .letValue (.tuple [.bind "_r", .wildcard, .wildcard])
        (.call "p_u8_bitops" [xExpr, litE m]) (varE "_r")
    else
      .call "p_mask_u8_u32" [xExpr, litE m]
  else
    .call "p_land32" [xExpr, litE m]

/-- Fast constant-mask bitwise AND on an unboxed 64-bit `(lo, hi)` value `xExpr`, for `m < 2^64`. -/
private def fastConstLand64 (origRep : MutRep) (xExpr : MutExpr Nat) (m : Nat) : MutExpr Nat :=
  let mLo := m % limbLimit
  let mHi := m / limbLimit
  if m == 0 then
    if origRep.fitsWidth .w64 then .tuple [litE 0, litE 0]
    else seqE xExpr (.tuple [litE 0, litE 0])
  else if m == natLimit - 1 then xExpr
  else if m == 0xFFFF_FFFF then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr (.tuple [varE "_lo", litE 0])
  else if m == 0xFFFF then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr
      (.letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [varE "_lo"])
        (.tuple [varE "_lo16", litE 0]))
  else if m == 0xFF then
    .letValue (.tuple [.bind "_lo", .bind "_hi"]) xExpr
      (.call "p_mask8" [varE "_lo", varE "_hi"])
  else if m == 1 then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr
      (.letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod2_u32" [varE "_lo"])
        (.tuple [varE "_r", litE 0]))
  else if m == 3 then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr
      (.letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod4_u32" [varE "_lo"])
        (.tuple [varE "_r", litE 0]))
  else if m < 256 then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr
      (.tuple [.call "p_mask_u8_u32" [varE "_lo", litE m], litE 0])
  else if mHi == 0 then
    .letValue (.tuple [.bind "_lo", .wildcard]) xExpr
      (.tuple [.call "p_land32" [varE "_lo", litE mLo], litE 0])
  else if mLo == 0 then
    .letValue (.tuple [.wildcard, .bind "_hi"]) xExpr
      (.tuple [litE 0,
        if mHi == 0xFFFF_FFFF then varE "_hi" else .call "p_land32" [varE "_hi", litE mHi]])
  else if mLo == 0xFFFF_FFFF then
    .letValue (.tuple [.bind "_lo", .bind "_hi"]) xExpr
      (.tuple [varE "_lo", .call "p_land32" [varE "_hi", litE mHi]])
  else if mHi == 0xFFFF_FFFF then
    .letValue (.tuple [.bind "_lo", .bind "_hi"]) xExpr
      (.tuple [.call "p_land32" [varE "_lo", litE mLo], varE "_hi"])
  else
    .letValue (.tuple [.bind "_lo", .bind "_hi"]) xExpr
      (.call "p_land" [varE "_lo", varE "_hi", litE mLo, litE mHi])

/-- Lower a Stage-W1 fixed-width word primitive (`.word w op`) directly on unboxed `MutRep`
operands with constant-shift, constant-mask, 0-lookup `complement`/`neg`, 1-lookup `p_u8_bitops`,
and 32-bit half-limb fast paths. -/
def wordPrimE (vm : VarMap) (cn : ConstNatMap) (w : IxCC.Src.Width) (op : IxCC.Src.WordOp)
    (args : List Arg) : Except String (MutRep × MutExpr Nat) := do
  if op.isDecision || op.isLimb then
    throw s!"primitive {op.leanName w}: not supported"
  unless args.length == op.arity do
    throw s!"primitive {op.leanName w}: expected {op.arity} args, got {args.length}"
  let wRep := MutRep.ofWidth w
  match op, args with
  | .ofNat, [a] =>
    let (srcA, ae) ← argWithRep vm a
    return maskToWidth w srcA ae
  | .toNat, [a] =>
    let (srcA, ae) ← argWithRep vm a
    return (wRep, coerceRep srcA wRep ae)
  | .convert w', [a] =>
    let (srcA, ae) ← argWithRep vm a
    let aeW := coerceRep srcA wRep ae
    if w.bits ≤ w'.bits then
      let dstW := MutRep.ofWidth w'
      return (dstW, coerceRep wRep dstW aeW)
    else
      return maskToWidth w' wRep aeW
  | .complement, [a] =>
    let (srcA, ae) ← argWithRep vm a
    let aeW := coerceRep srcA wRep ae
    match w with
    | .w8 => return (.u8, subE (litE 255) aeW)
    | .w16 => return (.u16, subE (litE 65535) aeW)
    | .w32 => return (.u32, subE (litE 4294967295) aeW)
    | .w64 =>
      return (.u64,
        .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
          (.tuple [subE (litE 4294967295) (varE "_alo"),
                   subE (litE 4294967295) (varE "_ahi")]))
  | .neg, [a] =>
    let (srcA, ae) ← argWithRep vm a
    let aeW := coerceRep srcA wRep ae
    match w with
    | .w8 =>
      return (.u8,
        letE "_a" aeW
          (.matchValue (varE "_a") [(.literal 0, litE 0), (.wildcard, subE (litE 256) (varE "_a"))]))
    | .w16 =>
      return (.u16,
        letE "_a" aeW
          (.matchValue (varE "_a") [(.literal 0, litE 0), (.wildcard, subE (litE 65536) (varE "_a"))]))
    | .w32 =>
      return (.u32,
        letE "_a" aeW
          (.matchValue (varE "_a") [(.literal 0, litE 0), (.wildcard, subE (litE 4294967296) (varE "_a"))]))
    | .w64 =>
      return (.u64,
        .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
          (.call "p_u64_sub_wrap" [litE 0, litE 0, varE "_alo", varE "_ahi"]))
  | op, [a, b] =>
    let (srcA, ae) ← argWithRep vm a
    let (srcB, be) ← argWithRep vm b
    let aeW := coerceRep srcA wRep ae
    let beW := coerceRep srcB wRep be
    let aConst? := (lookupConstNat cn a).filter (· < w.size)
    let bConst? := (lookupConstNat cn b).filter (· < w.size)
    match op with
    | .add =>
      match w with
      | .w8 =>
        return (.u8,
          letE "_s" (addE aeW beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_mask8" [varE "_s", litE 0])
              (varE "_r")))
      | .w16 =>
        return (.u16,
          letE "_s" (addE aeW beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_split16" [varE "_s"])
              (varE "_r")))
      | .w32 =>
        return (.u32,
          .letValue (.tuple [.bind "_r", .wildcard])
            (.call "p_u64_add_wrap" [aeW, litE 0, beW, litE 0]) (varE "_r"))
      | .w64 =>
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.call "p_u64_add_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .sub =>
      match w with
      | .w8 =>
        return (.u8,
          letE "_s" (subE (addE (litE 256) aeW) beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_mask8" [varE "_s", litE 0])
              (varE "_r")))
      | .w16 =>
        return (.u16,
          letE "_s" (subE (addE (litE 65536) aeW) beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_split16" [varE "_s"])
              (varE "_r")))
      | .w32 =>
        return (.u32,
          .letValue (.tuple [.bind "_r", .wildcard])
            (.call "p_u64_sub_wrap" [aeW, litE 0, beW, litE 0]) (varE "_r"))
      | .w64 =>
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.call "p_u64_sub_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .mul =>
      match w with
      | .w8 =>
        return (.u8,
          letE "_p" (mulE aeW beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_mask8" [varE "_p", litE 0])
              (varE "_r")))
      | .w16 =>
        return (.u16,
          letE "_p" (mulE aeW beW)
            (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_split16" [varE "_p"])
              (varE "_r")))
      | .w32 =>
        return (.u32,
          .letValue (.tuple [.bind "_r", .wildcard])
            (.call "p_u64_mul_wrap" [aeW, litE 0, beW, litE 0]) (varE "_r"))
      | .w64 =>
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.call "p_u64_mul_wrap" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .div =>
      match w, bConst? with
      | .w8, some 1 | .w16, some 1 | .w32, some 1 => return (wRep, aeW)
      | .w8, some 2 | .w16, some 2 =>
        return (wRep, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod2_u16" [aeW]) (varE "_q"))
      | .w32, some 2 =>
        return (.u32, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod2_u32" [aeW]) (varE "_q"))
      | .w8, some 4 | .w16, some 4 =>
        return (wRep, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod4_u16" [aeW]) (varE "_q"))
      | .w32, some 4 =>
        return (.u32, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod4_u32" [aeW]) (varE "_q"))
      | .w32, some 65536 =>
        return (.u32, .letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [aeW]) (varE "_hi16"))
      | .w64, _ =>
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.call "p_div" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
      | _, _ =>
        return (wRep,
          .letValue (.tuple [.bind "_r", .wildcard])
            (.call "p_div" [aeW, litE 0, beW, litE 0]) (varE "_r"))
    | .mod =>
      match w, bConst? with
      | .w8, some 1 | .w16, some 1 | .w32, some 1 =>
        return (wRep, if srcA.fitsWidth w then litE 0 else seqE aeW (litE 0))
      | .w8, some 2 | .w16, some 2 =>
        return (wRep, .letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod2_u16" [aeW]) (varE "_r"))
      | .w32, some 2 =>
        return (.u32, .letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod2_u32" [aeW]) (varE "_r"))
      | .w8, some 4 | .w16, some 4 =>
        return (wRep, .letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod4_u16" [aeW]) (varE "_r"))
      | .w32, some 4 =>
        return (.u32, .letValue (.tuple [.wildcard, .bind "_r"]) (.call "p_divmod4_u32" [aeW]) (varE "_r"))
      | .w16, some 256 | .w32, some 256 =>
        return (wRep, .letValue (.tuple [.bind "_b0", .wildcard]) (.call "p_mask8" [aeW, litE 0]) (varE "_b0"))
      | .w32, some 65536 =>
        return (.u32, .letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [aeW]) (varE "_lo16"))
      | .w64, _ =>
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.call "p_mod" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
      | _, _ =>
        return (wRep,
          .letValue (.tuple [.bind "_r", .wildcard])
            (.call "p_mod" [aeW, litE 0, beW, litE 0]) (varE "_r"))
    | .land =>
      match w with
      | .w8 =>
        match bConst?, aConst? with
        | some 0, _ => return (.u8, if srcA.fitsWidth .w8 then litE 0 else seqE aeW (litE 0))
        | some 255, _ => return (.u8, aeW)
        | _, some 0 => return (.u8, if srcB.fitsWidth .w8 then litE 0 else seqE beW (litE 0))
        | _, some 255 => return (.u8, beW)
        | _, _ =>
          return (.u8,
            .letValue (.tuple [.bind "_r", .wildcard, .wildcard])
              (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
      | .w16 | .w32 =>
        match bConst?, aConst? with
        | some m, _ => return (wRep, fastConstLandSmall w srcA aeW m)
        | none, some m => return (wRep, fastConstLandSmall w srcB beW m)
        | none, none =>
          if srcA == .u8 && srcB == .u8 then
            return (wRep,
              .letValue (.tuple [.bind "_r", .wildcard, .wildcard])
                (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
          else
            return (wRep, .call "p_land32" [aeW, beW])
      | .w64 =>
        match bConst?, aConst? with
        | some m, _ => return (.u64, fastConstLand64 srcA aeW m)
        | none, some m => return (.u64, fastConstLand64 srcB beW m)
        | none, none =>
          if srcA.isSmallNat then
            return (.u64,
              .letValue (.tuple [.bind "_blo", .wildcard]) beW
                (.tuple [.call "p_land32" [ae, varE "_blo"], litE 0]))
          else if srcB.isSmallNat then
            return (.u64,
              .letValue (.tuple [.bind "_alo", .wildcard]) aeW
                (.tuple [.call "p_land32" [varE "_alo", be], litE 0]))
          else
            return (.u64,
              .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
                (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
                  (.call "p_land" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .lor =>
      match w with
      | .w8 =>
        return (.u8,
          .letValue (.tuple [.wildcard, .bind "_r", .wildcard])
            (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
      | .w16 | .w32 =>
        if srcA == .u8 && srcB == .u8 then
          return (wRep,
            .letValue (.tuple [.wildcard, .bind "_r", .wildcard])
              (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
        else
          return (wRep, .call "p_lor32" [aeW, beW])
      | .w64 =>
        if srcA.isSmallNat then
          return (.u64,
            .letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.tuple [.call "p_lor32" [ae, varE "_blo"], varE "_bhi"]))
        else if srcB.isSmallNat then
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.tuple [.call "p_lor32" [varE "_alo", be], varE "_ahi"]))
        else
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
                (.call "p_lor" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .xor =>
      match w with
      | .w8 =>
        return (.u8,
          .letValue (.tuple [.wildcard, .wildcard, .bind "_r"])
            (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
      | .w16 | .w32 =>
        if srcA == .u8 && srcB == .u8 then
          return (wRep,
            .letValue (.tuple [.wildcard, .wildcard, .bind "_r"])
              (.call "p_u8_bitops" [aeW, beW]) (varE "_r"))
        else
          return (wRep, .call "p_xor32" [aeW, beW])
      | .w64 =>
        if srcA.isSmallNat then
          return (.u64,
            .letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
              (.tuple [.call "p_xor32" [ae, varE "_blo"], varE "_bhi"]))
        else if srcB.isSmallNat then
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.tuple [.call "p_xor32" [varE "_alo", be], varE "_ahi"]))
        else
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
                (.call "p_xor" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | .shiftRight =>
      match bConst? with
      | some c =>
        let k := c % w.bits
        if k == 0 then return (wRep, aeW)
        else match w with
        | .w8 | .w16 =>
          if k == 1 then
            return (wRep, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod2_u16" [aeW]) (varE "_q"))
          else if k == 2 then
            return (wRep, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod4_u16" [aeW]) (varE "_q"))
          else
            return (wRep,
              .letValue (.tuple [.bind "_r", .wildcard])
                (.call "p_u64_shr_k" [aeW, litE 0, litE k]) (varE "_r"))
        | .w32 =>
          if k == 1 then
            return (.u32, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod2_u32" [aeW]) (varE "_q"))
          else if k == 2 then
            return (.u32, .letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod4_u32" [aeW]) (varE "_q"))
          else if k == 16 then
            return (.u32, .letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [aeW]) (varE "_hi16"))
          else
            return (.u32,
              .letValue (.tuple [.bind "_r", .wildcard])
                (.call "p_u64_shr_k" [aeW, litE 0, litE k]) (varE "_r"))
        | .w64 =>
          if k == 32 then
            return (.u64, .letValue (.tuple [.wildcard, .bind "_ahi"]) aeW (.tuple [varE "_ahi", litE 0]))
          else if k == 48 then
            return (.u64,
              .letValue (.tuple [.wildcard, .bind "_ahi"]) aeW
                (.letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [varE "_ahi"])
                  (.tuple [varE "_hi16", litE 0])))
          else if k == 49 then
            return (.u64,
              .letValue (.tuple [.wildcard, .bind "_ahi"]) aeW
                (.letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [varE "_ahi"])
                  (.letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod2_u16" [varE "_hi16"])
                    (.tuple [varE "_q", litE 0]))))
          else if k == 50 then
            return (.u64,
              .letValue (.tuple [.wildcard, .bind "_ahi"]) aeW
                (.letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [varE "_ahi"])
                  (.letValue (.tuple [.bind "_q", .wildcard]) (.call "p_divmod4_u16" [varE "_hi16"])
                    (.tuple [varE "_q", litE 0]))))
          else
            return (.u64,
              .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
                (.call "p_u64_shr_k" [varE "_alo", varE "_ahi", litE k]))
      | none =>
        match w with
        | .w64 =>
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
                (.call "p_u64_shr_wrap"
                  [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi", litE (w.bits - 1)])))
        | _ =>
          return (wRep,
            .letValue (.tuple [.bind "_r", .wildcard])
              (.call "p_u64_shr_wrap" [aeW, litE 0, beW, litE 0, litE (w.bits - 1)]) (varE "_r"))
    | .shiftLeft =>
      match bConst? with
      | some c =>
        let k := c % w.bits
        if k == 0 then return (wRep, aeW)
        else match w with
        | .w8 =>
          return (.u8,
            letE "_p" (mulE aeW (litE (2 ^ k)))
              (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_mask8" [varE "_p", litE 0])
                (varE "_r")))
        | .w16 =>
          return (.u16,
            letE "_p" (mulE aeW (litE (2 ^ k)))
              (.letValue (.tuple [.bind "_r", .wildcard]) (.call "p_split16" [varE "_p"])
                (varE "_r")))
        | .w32 =>
          if k == 16 then
            return (.u32,
              .letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [aeW])
                (mulE (varE "_lo16") (litE 65536)))
          else
            return (.u32,
              .letValue (.tuple [.bind "_r", .wildcard, .wildcard])
                (.call "p_u64_shl_k" [aeW, litE 0, litE k]) (varE "_r"))
        | .w64 =>
          if k == 32 then
            return (.u64, .letValue (.tuple [.bind "_alo", .wildcard]) aeW (.tuple [litE 0, varE "_alo"]))
          else if k == 48 then
            return (.u64,
              .letValue (.tuple [.bind "_alo", .wildcard]) aeW
                (.letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [varE "_alo"])
                  (.tuple [litE 0, mulE (varE "_lo16") (litE 65536)])))
          else
            return (.u64,
              .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
                (.letValue (.tuple [.bind "_rlo", .bind "_rhi", .wildcard])
                  (.call "p_u64_shl_k" [varE "_alo", varE "_ahi", litE k])
                  (.tuple [varE "_rlo", varE "_rhi"])))
      | none =>
        match w with
        | .w8 =>
          return (.u8,
            .letValue (.tuple [.bind "_rlo", .wildcard])
              (.call "p_u64_shl_wrap" [aeW, litE 0, beW, litE 0, litE (w.bits - 1)])
              (.letValue (.tuple [.bind "_m", .wildcard]) (.call "p_mask8" [varE "_rlo", litE 0])
                (varE "_m")))
        | .w16 =>
          return (.u16,
            .letValue (.tuple [.bind "_rlo", .wildcard])
              (.call "p_u64_shl_wrap" [aeW, litE 0, beW, litE 0, litE (w.bits - 1)])
              (.letValue (.tuple [.bind "_m", .wildcard]) (.call "p_split16" [varE "_rlo"])
                (varE "_m")))
        | .w32 =>
          return (.u32,
            .letValue (.tuple [.bind "_rlo", .wildcard])
              (.call "p_u64_shl_wrap" [aeW, litE 0, beW, litE 0, litE (w.bits - 1)]) (varE "_rlo"))
        | .w64 =>
          return (.u64,
            .letValue (.tuple [.bind "_alo", .bind "_ahi"]) aeW
              (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) beW
                (.call "p_u64_shl_wrap"
                  [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi", litE (w.bits - 1)])))
    | _ => throw s!"primitive {op.leanName w}: not a supported binary word op"
  | _, _ => throw s!"primitive {op.leanName w}: internal arity mismatch"

/-- Bind a Fir natural argument as `(loExpr, hiExpr)` for calling typed array runtime helpers,
avoiding tuple unpacking when the operand already has a `< 2^32` small-nat `MutRep`. -/
private def withU64Limbs (vm : VarMap) (loNm hiNm : String) (a : Arg)
    (k : MutExpr Nat → MutExpr Nat → Except String (MutExpr Nat)) : Except String (MutExpr Nat) := do
  let (src, e) ← argWithRep vm a
  if src.isSmallNat then
    k e (litE 0)
  else
    let body ← k (varE loNm) (varE hiNm)
    return .letValue (.tuple [.bind loNm, .bind hiNm]) (coerceRep src .u64 e) body

/-- Lower a list-model `ArrOp` directly onto `ArrVal` and unboxed indices. -/
def arrPrimE (vm : VarMap) (aop : IxCC.Src.ArrOp) (args : List Arg) :
    Except String (MutRep × MutExpr Nat) :=
  match aop, args with
  | .empty, [cap] => do
    let (srcCap, capE) ← argWithRep vm cap
    if srcCap.isNat then
      return (.arr, arrVal0E)
    else if srcCap == .val then
      return (.arr,
        .matchValue capE [
          (pValN .wildcard .wildcard, arrVal0E),
          (.wildcard, trapArrValE "arr_empty: expected Nat capacity")
        ])
    else
      return (.arr, seqE capE (trapArrValE "arr_empty: expected Nat capacity"))
  | .replicate, [n, v] => do
    let ve ← argCoerced vm .val v
    let body ← withU64Limbs vm "_nlo" "_nhi" n fun lo hi =>
      pure (.call rtArrReplicateName [lo, hi, ve])
    return (.arr, body)
  | .size, [a] => do
    let ae ← argCoerced vm .arr a
    return (.u32, .call rtArrSizeName [ae])
  | .get, [a, idx] => do
    let ae ← argCoerced vm .arr a
    let (srcI, ie) ← argWithRep vm idx
    if srcI.isSmallNat then
      return (.val, .call rtArrGetU32Name [ae, ie])
    else
      return (.val,
        .letValue (.tuple [.bind "_ilo", .bind "_ihi"]) (coerceRep srcI .u64 ie)
          (.call rtArrGetName [ae, varE "_ilo", varE "_ihi"]))
  | .set, [a, idx, v] => do
    let ae ← argCoerced vm .arr a
    let ve ← argCoerced vm .val v
    let body ← withU64Limbs vm "_ilo" "_ihi" idx fun lo hi =>
      pure (.call rtArrSetName [ae, lo, hi, ve])
    return (.arr, body)
  | .push, [a, v] => do
    let ae ← argCoerced vm .arr a
    let ve ← argCoerced vm .val v
    return (.arr, .call rtArrPushName [ae, ve])
  | .pop, [a] => do
    let ae ← argCoerced vm .arr a
    return (.arr, .call rtArrPopName [ae])
  | .append, [a, b] => do
    let ae ← argCoerced vm .arr a
    let be ← argCoerced vm .arr b
    return (.arr, .call rtArrAppendName [ae, be])
  | .extract, [a, s, e] => do
    let ae ← argCoerced vm .arr a
    let body ← withU64Limbs vm "_slo" "_shi" s fun sLo sHi =>
      withU64Limbs vm "_elo" "_ehi" e fun eLo eHi =>
        pure (.call rtArrExtractName [ae, sLo, sHi, eLo, eHi])
    return (.arr, body)
  | .copySlice, [src, so, dst, do_, len] => do
    let srcE ← argCoerced vm .arr src
    let dstE ← argCoerced vm .arr dst
    let body ← withU64Limbs vm "_solo" "_sohi" so fun soLo soHi =>
      withU64Limbs vm "_dolo" "_dohi" do_ fun doLo doHi =>
        withU64Limbs vm "_llo" "_lhi" len fun lLo lHi =>
          pure (.call rtArrCopySliceName [srcE, soLo, soHi, dstE, doLo, doHi, lLo, lHi])
    return (.arr, body)
  | .ofList, [xs] => do
    let xse ← argCoerced vm .val xs
    return (.arr, .call rtArrOfListName [xse])
  | .toList, [a] => do
    let ae ← argCoerced vm .arr a
    return (.val, .call rtArrToListName [ae])
  | .toLimbs, _ => throw "primitive natToLimbs: not supported"
  | .ofLimbs, _ => throw "primitive natOfLimbs: not supported"
  | op, _ => throw s!"primitive {op.name}: arity mismatch"

/-- Lower a `Lam.Prim` directly on unboxed `MutRep` operands, returning its natural
`(MutRep, MutExpr Nat)`. -/
def primE (cx : Cx) (vm : VarMap) (cn : ConstNatMap) (dstRep : MutRep)
    (op : IxCC.Lam.Prim) (args : List Arg) : Except String (MutRep × MutExpr Nat) :=
  match op with
  | .word w wop => wordPrimE vm cn w wop args
  | .arr aop => arrPrimE vm aop args
  | .natBeq => do
    unless args.length == 2 do
      throw s!"primitive {op.name}: expected 2 args, got {args.length}"
    let some (trueIdx, falseIdx) := cx.boolIndices
      | throw s!"primitive {op.name}: Bool pins missing or non-nullary"
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if srcA.isSmallNat && srcB.isSmallNat then
        return (.enum,
          .matchValue (subE ae be) [
            (.literal 0, litE trueIdx),
            (.wildcard, litE falseIdx)
          ])
      else
        return (.enum,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.matchValue (.tuple [subE (varE "_alo") (varE "_blo"),
                                    subE (varE "_ahi") (varE "_bhi")]) [
                (.tuple [.literal 0, .literal 0], litE trueIdx),
                (.wildcard, litE falseIdx)
              ])))
    | _ => throw s!"primitive {op.name}: internal arity mismatch"
  | .natBlt | .natBle => do
    unless args.length == 2 do
      throw s!"primitive {op.name}: expected 2 args, got {args.length}"
    let some (trueIdx, falseIdx) := cx.boolIndices
      | throw s!"primitive {op.name}: Bool pins missing or non-nullary"
    let fn31 := if op == .natBlt then "p_blt31" else "p_ble31"
    let fn64 := if op == .natBlt then "p_blt" else "p_ble"
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      let cmpExpr : MutExpr Nat :=
        if (srcA == .u8 || srcA == .u16) && (srcB == .u8 || srcB == .u16) then
          .call fn31 [ae, be]
        else if srcA.isSmallNat && srcB.isSmallNat then
          .call fn64 [ae, litE 0, be, litE 0]
        else
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call fn64 [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"]))
      return (.enum,
        .matchValue cmpExpr [
          (.literal 0, litE falseIdx),
          (.literal 1, litE trueIdx),
          (.wildcard, trapFieldE "prim: invalid boolean result")
        ])
    | _ => throw s!"primitive {op.name}: internal arity mismatch"
  | .natAdd => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if srcA == .u8 && srcB == .u8 then
        if dstRep == .u8 then
          return (.u8, letE "_s" (addE ae be) (seqE (.call "u8_range" [varE "_s"]) (varE "_s")))
        else
          return (.u16, addE ae be)
      else if (srcA == .u8 || srcA == .u16) && (srcB == .u8 || srcB == .u16) then
        if dstRep == .u8 then
          return (.u8, letE "_s" (addE ae be) (seqE (.call "u8_range" [varE "_s"]) (varE "_s")))
        else if dstRep == .u16 then
          return (.u16, letE "_s" (addE ae be) (seqE (.call "p_range16" [varE "_s"]) (varE "_s")))
        else
          return (.u32, addE ae be)
      else if srcA.isSmallNat && srcB.isSmallNat then
        if dstRep == .u32 then
          return (.u32, letE "_s" (addE ae be) (seqE (.call "p_range32" [varE "_s"]) (varE "_s")))
        else
          return (.u64, .call "p_add" [ae, litE 0, be, litE 0])
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_add" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natSub => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if (srcA == .u8 || srcA == .u16) && (srcB == .u8 || srcB == .u16) then
        return (srcA, .call "p_sub31" [ae, be])
      else if srcA.isSmallNat && srcB.isSmallNat then
        return (srcA,
          .letValue (.tuple [.bind "_r", .wildcard]) (.call "p_sub" [ae, litE 0, be, litE 0])
            (varE "_r"))
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_sub" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natMul => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if srcA == .u8 && srcB == .u8 then
        if dstRep == .u8 then
          return (.u8, letE "_p" (mulE ae be) (seqE (.call "u8_range" [varE "_p"]) (varE "_p")))
        else
          return (.u16, mulE ae be)
      else if (srcA == .u8 || srcA == .u16) && (srcB == .u8 || srcB == .u16) then
        if dstRep == .u16 then
          return (.u16, letE "_p" (mulE ae be) (seqE (.call "p_range16" [varE "_p"]) (varE "_p")))
        else
          return (.u32, mulE ae be)
      else if srcA.isSmallNat && srcB.isSmallNat then
        return (.u64, .call "p_mul" [ae, litE 0, be, litE 0])
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_mul" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natPred => do
    match args with
    | [a] =>
      let (srcA, ae) ← argWithRep vm a
      if srcA.isSmallNat then
        return (srcA,
          letE "_a" ae (.matchValue (varE "_a") [(.literal 0, litE 0), (.wildcard, subE (varE "_a") (litE 1))]))
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.call "p_pred" [varE "_alo", varE "_ahi"]))
    | _ => throw s!"primitive {op.name}: expected 1 args, got {args.length}"
  | .natDiv | .natMod => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      let fnName := if op == .natDiv then "p_div" else "p_mod"
      if srcA.isSmallNat then
        let useU16 := srcA == .u8 || srcA == .u16
        match lookupConstNat cn b with
        | some 2 =>
          if op == .natDiv then
            return (srcA, .letValue (.tuple [.bind "_q", .wildcard])
              (.call (if useU16 then "p_divmod2_u16" else "p_divmod2_u32") [ae]) (varE "_q"))
          else
            return (.u8, .letValue (.tuple [.wildcard, .bind "_r"])
              (.call (if useU16 then "p_divmod2_u16" else "p_divmod2_u32") [ae]) (varE "_r"))
        | some 4 =>
          if op == .natDiv then
            return (srcA, .letValue (.tuple [.bind "_q", .wildcard])
              (.call (if useU16 then "p_divmod4_u16" else "p_divmod4_u32") [ae]) (varE "_q"))
          else
            return (.u8, .letValue (.tuple [.wildcard, .bind "_r"])
              (.call (if useU16 then "p_divmod4_u16" else "p_divmod4_u32") [ae]) (varE "_r"))
        | some 65536 =>
          if op == .natDiv then
            return (.u16, .letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [ae]) (varE "_hi16"))
          else
            return (.u16, .letValue (.tuple [.bind "_lo16", .wildcard]) (.call "p_split16" [ae]) (varE "_lo16"))
        | _ =>
          if srcB.isSmallNat then
            return (srcA,
              .letValue (.tuple [.bind "_r", .wildcard]) (.call fnName [ae, litE 0, be, litE 0])
                (varE "_r"))
          else
            return (srcA,
              .letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
                (.letValue (.tuple [.bind "_r", .wildcard])
                  (.call fnName [ae, litE 0, varE "_blo", varE "_bhi"]) (varE "_r")))
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call fnName [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natLand => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if srcA == .u8 && srcB == .u8 then
        return (.u8,
          .letValue (.tuple [.bind "_r", .wildcard, .wildcard])
            (.call "p_u8_bitops" [ae, be]) (varE "_r"))
      else if srcA.isSmallNat && srcB.isSmallNat then
        return (srcA, .call "p_land32" [ae, be])
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_land" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natLor | .natXor => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      let fn32 := if op == .natLor then "p_lor32" else "p_xor32"
      let fn64 := if op == .natLor then "p_lor" else "p_xor"
      if srcA == .u8 && srcB == .u8 then
        let pat : MutPattern Nat :=
          if op == .natLor then .tuple [.wildcard, .bind "_r", .wildcard]
          else .tuple [.wildcard, .wildcard, .bind "_r"]
        return (.u8, .letValue pat (.call "p_u8_bitops" [ae, be]) (varE "_r"))
      else if srcA.isSmallNat && srcB.isSmallNat then
        let resR := if srcA == .u16 && srcB == .u16 then .u16 else .u32
        return (resR, .call fn32 [ae, be])
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call fn64 [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natShr => do
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      if srcA.isSmallNat then
        let useU16 := srcA == .u8 || srcA == .u16
        match lookupConstNat cn b with
        | some 0 => return (srcA, ae)
        | some 1 =>
          return (srcA, .letValue (.tuple [.bind "_q", .wildcard])
            (.call (if useU16 then "p_divmod2_u16" else "p_divmod2_u32") [ae]) (varE "_q"))
        | some 2 =>
          return (srcA, .letValue (.tuple [.bind "_q", .wildcard])
            (.call (if useU16 then "p_divmod4_u16" else "p_divmod4_u32") [ae]) (varE "_q"))
        | some 16 =>
          return (.u16, .letValue (.tuple [.wildcard, .bind "_hi16"]) (.call "p_split16" [ae]) (varE "_hi16"))
        | some k =>
          if k ≥ 32 then return (.u8, litE 0)
          else
            return (srcA, .letValue (.tuple [.bind "_r", .wildcard])
              (.call "p_u64_shr_k" [ae, litE 0, litE k]) (varE "_r"))
        | none =>
          return (.u64,
            .letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_shr" [ae, litE 0, varE "_blo", varE "_bhi"]))
      else
        return (.u64,
          .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
            (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
              (.call "p_shr" [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"
  | .natShl | .natPow | .natGcd => do
    let fnName := match op with
      | .natShl => "p_shl"
      | .natPow => "p_pow"
      | _ => "p_gcd"
    match args with
    | [a, b] =>
      let (srcA, ae) ← argWithRep vm a
      let (srcB, be) ← argWithRep vm b
      return (.u64,
        .letValue (.tuple [.bind "_alo", .bind "_ahi"]) (coerceRep srcA .u64 ae)
          (.letValue (.tuple [.bind "_blo", .bind "_bhi"]) (coerceRep srcB .u64 be)
            (.call fnName [varE "_alo", varE "_ahi", varE "_blo", varE "_bhi"])))
    | _ => throw s!"primitive {op.name}: expected 2 args, got {args.length}"

/-- Unboxed projection of field `i` of constructor `key` from typed binding `vb`,
returning `(resultRep, MutExpr Nat)`. -/
def projWithRep (cx : Cx) (vb : VarBinding) (key : CtorKey) (i : Nat) : MutRep × MutExpr Nat :=
  if cx.F.known.natSucc == some key && i == 0 && vb.rep.isNat then
    if vb.rep.isSmallNat then
      (vb.rep,
        .matchValue (varE vb.name) [
          (.literal 0, trapFieldE "proj: Nat.zero has no predecessor"),
          (.wildcard, subE (varE vb.name) (litE 1))
        ])
    else
      (.u64,
        .matchValue (varE vb.name) [
          (.tuple [.literal 0, .literal 0], trapU64E "proj: Nat.zero has no predecessor"),
          (.tuple [.bind "_lo", .bind "_hi"], .call "p_pred" [varE "_lo", varE "_hi"])
        ])
  else match vb.rep with
  | .ptr sc =>
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity && sizeClassOfArity entry.arity == sc then
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        (.val,
          .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE vb.name)) <|
          .matchValue (varE "_body") [
            (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
            (.wildcard, trapValE "proj: constructor mismatch")
          ])
      else (.val, trapValE "proj: missing field or class mismatch")
    | none => (.val, trapValE "proj: missing field")
  | .val =>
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
            .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE "_p")) <|
            .matchValue (varE "_body") [
              (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
              (.wildcard, trapValE "proj: constructor mismatch")
            ])]
        else []
      | none => []
    let arms := natArm ++ tableArm
    if arms.isEmpty then (.val, trapValE "proj: missing field")
    else (.val, .matchValue (varE vb.name) (arms ++ [(.wildcard, trapValE "proj: invalid value")]))
  | _ => (.val, trapValE "proj: invalid value")

/-- Lower a Fir RHS to `(naturalRep, MutExpr Nat)`. -/
def rhsE (cx : Cx) (vm : VarMap) (cn : ConstNatMap) (dstRep : MutRep) :
    Rhs → Except String (MutRep × MutExpr Nat)
  | .arg a => argWithRep vm a
  | .ctor c as => do
    let some (idx, entry) := cx.ctorEntry? c.key
      | throw "ctor: constructor not in constructor table"
    unless as.length == entry.arity && c.arity == entry.arity &&
        IxCC.Fir.CtorInfo.ofKey cx.F.ctors c.key == some c do
      throw s!"ctor {bodyCtorName idx}: arity or constructor metadata mismatch"
    if c.fieldless then
      return (.enum, litE idx)
    else
      let aes ← argsAsVal vm as
      let sc := sizeClassOfArity entry.arity
      return (.ptr sc, .alloc (cellLiveOfE sc (litE 1)
        (bodyArityE sc entry.arity (litE idx) aes)))
  | .proj y key i => do
    let some vb := vm.lookup y | throw s!"proj: unbound variable {y}"
    return projWithRep cx vb key i
  | .prim op as => primE cx vm cn dstRep op as
  | .call g as => do
    let some fd := cx.F.fun? g | throw s!"call: unknown function {g}"
    unless g < cx.F.size do throw s!"call: function {g} outside program size"
    unless as.length == fd.params.length do throw s!"call: function {g} arity mismatch"
    let paramReps := cx.funParamReps g fd.params.length
    let aes ← argsCoerced vm paramReps as
    return (cx.funRetRep g, .call (funName g) aes)

/-- Lower `.reset s x ctor fields uniq`, supporting direct unboxed `.ptr sc` reads (zero `Val`
unpack) as well as `.val` fallback. -/
def resetE (cx : Cx) (vb : VarBinding) (ctor : IxCC.Fir.CtorInfo)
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
    if opt.isNone then some (.call rtRcDecName [varE fnm]) else none
  let liveIncs := (fNames.zip fields).filterMap fun (fnm, opt) =>
    if opt.isSome then some (.call rtRcIncName [varE fnm, litE 1]) else none
  let mkPtrBody (ptrExpr : MutExpr Nat) : MutExpr Nat :=
    if uniq then
      .letValue (pCellLiveOf sc (.bind "_rc") (.bind "_body")) (.read ptrExpr) <|
      .matchValue (varE "_rc") [
        (.literal 1,
          .matchValue (varE "_body") [
            (pBodyArity sc entry.arity (.literal idx) (fieldPats entry.arity),
              seqE (.write ptrExpr (cellLiveOfE sc (litE 1) shellBody)) <|
              seqExprs deadDecs (optSomeSlotOfE sc ptrExpr)),
            (.wildcard, trapOptCellE "reset: constructor mismatch")
          ]),
        (.wildcard, trapOptCellE "reset: non-unique cell on static unique reset")
      ]
    else
      .letValue (pCellLiveOf sc (.bind "_rc") (.bind "_body")) (.read ptrExpr) <|
      .matchValue (varE "_body") [
        (pBodyArity sc entry.arity (.literal idx) (fieldPats entry.arity),
          .matchValue (varE "_rc") [
            (.literal 0, trapOptCellE "reset: zero rc"),
            (.literal 1,
              seqE (.write ptrExpr (cellLiveOfE sc (litE 1) shellBody)) <|
              seqExprs deadDecs (optSomeSlotOfE sc ptrExpr)),
            (.wildcard,
              seqE (.write ptrExpr
                (cellLiveOfE sc (subE (varE "_rc") (litE 1)) (varE "_body"))) <|
              seqExprs liveIncs optNoneE)
          ]),
        (.wildcard, trapOptCellE "reset: constructor mismatch")
      ]
  if vb.rep == .ptr sc then
    return mkPtrBody (varE vb.name)
  else if vb.rep == .val then
    let nonPtrArm :=
      if uniq then trapOptCellE "reset: non-pointer on static unique reset"
      else if IxCC.Own.Plain.fieldsMask fields == 0 then optNoneE
      else trapOptCellE "reset: non-pointer with live fields"
    return .matchValue (varE vb.name) [
      (pValPtrOf sc (.bind "_p"), mkPtrBody (varE "_p")),
      (.wildcard, nonPtrArm)
    ]
  else
    if uniq || IxCC.Own.Plain.fieldsMask fields != 0 then
      return trapOptCellE "reset: incompatible rep"
    else
      return optNoneE

/-- Single `OptCell` arm for `reuseE` returning unboxed `&mut Cell<sc>`. -/
def reuseSlotClassArm (sc other : SizeClass) : MutPattern Nat × MutExpr Nat :=
  if other == sc then
    (pOptSomeSlotOf sc (.bind "_p"),
      seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) (varE "_body"))) <|
      varE "_p")
  else
    (pOptSomeSlotOf other .wildcard,
      .alloc (cellLiveOfE sc (litE 1) (varE "_body")))

/-- Lower `.reuse x s ctor args uniq`, returning unboxed `(.ptr sc, MutExpr Nat)`. -/
def reuseE (cx : Cx) (vm : VarMap) (s : Nat) (scReset : SizeClass) (ctor : IxCC.Fir.CtorInfo)
    (args : List Arg) (uniq : Bool) : Except String (MutRep × MutExpr Nat) := do
  let some (idx, entry) := cx.ctorEntry? ctor.key
    | throw "reuse: constructor not in constructor table"
  unless entry.arity > 0 && ctor.arity == entry.arity && args.length == entry.arity &&
      IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key == some ctor do
    throw s!"reuse {bodyCtorName idx}: arity or constructor metadata mismatch"
  let aes ← argsAsVal vm args
  let sc := sizeClassOfArity entry.arity
  let noneArm :=
    if uniq then trapPtrOfE sc "reuse: empty static unique slot"
    else .alloc (cellLiveOfE sc (litE 1) (varE "_body"))
  return (.ptr sc,
    letE "_body" (bodyArityE sc entry.arity (litE idx) aes) <|
    .matchValue (varE (slotName s)) [
      reuseSlotClassArm sc scReset,
      (pOptNone, noneArm),
      (.wildcard, trapPtrOfE sc "reuse: unexpected slot class")
    ])

/-- Keep only the first alternative of each constructor key (matching `Own.Plain.evalAlts`). -/
def firstPerKey : List (CtorKey × MutExpr Nat) → List (CtorKey × MutExpr Nat) →
    List (CtorKey × MutExpr Nat)
  | acc, [] => acc.reverse
  | acc, (k, e) :: rest =>
    if acc.any (·.1 == k) then firstPerKey acc rest else firstPerKey ((k, e) :: acc) rest

/-- Fieldless constructor match arms `idx => body`. -/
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

/-- Arity-grouped payload constructor match arms for size class `sc`. -/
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

/-- Lower `.case x alts dflt` directly on the scrutinee's unboxed `MutRep` (`.enum`, `.ptr sc`,
`.u8/.u16/.u32`, `.u64`, `.arr`, `.irr`, or `.val`), using `trapForRep retRep` on every trap arm. -/
def caseE (cx : Cx) (vb : VarBinding) (retRep : MutRep)
    (arityNames : List (Nat × List String))
    (alts : List (CtorKey × MutExpr Nat)) (dflt : Option (MutExpr Nat)) : MutExpr Nat :=
  let firsts := firstPerKey [] alts
  let fallback := dflt.getD (trapForRep retRep "case: no matching alternative")
  let pickNat : Option CtorKey → MutExpr Nat
    | some k => ((firsts.find? (·.1 == k)).map Prod.snd).getD fallback
    | none => trapForRep retRep "case: unpinned Nat literal"
  let arrArm : MutExpr Nat :=
    ((firsts.find? (·.1 == .arr)).map Prod.snd).getD fallback
  match vb.rep with
  | .irr => trapForRep retRep "case: erased value"
  | .u8 | .u16 | .u32 =>
    .matchValue (varE vb.name) [
      (.literal 0, pickNat cx.F.known.natZero),
      (.wildcard, pickNat cx.F.known.natSucc)
    ]
  | .u64 =>
    .matchValue (varE vb.name) [
      (.tuple [.literal 0, .literal 0], pickNat cx.F.known.natZero),
      (.wildcard, pickNat cx.F.known.natSucc)
    ]
  | .enum =>
    .matchValue (varE vb.name) (c0Arms cx firsts ++ [(.wildcard, fallback)])
  | .ptr sc =>
    let scArms := bodyArmsFor cx sc arityNames fallback firsts
    .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE vb.name)) <|
    .matchValue (varE "_body")
      (scArms ++
        [(pBodyShellOf sc, trapForRep retRep "case: reset shell"),
         (.wildcard, fallback)])
  | .arr => arrArm
  | .val =>
    let hasArrAlt : Bool := firsts.any (·.1 == .arr)
    let needNatArm : Bool :=
      match cx.F.known.natZero, cx.F.known.natSucc with
      | some kz, some ks => firsts.any (·.1 == kz) || firsts.any (·.1 == ks)
      | _, _ => true
    let eArmList : List (MutPattern Nat × MutExpr Nat) :=
      if dflt.isSome then [(pValE, trapForRep retRep "case: erased value")] else []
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
    let arrArmList : List (MutPattern Nat × MutExpr Nat) :=
      if hasArrAlt then [(pValArr0, arrArm), (pValPA .wildcard, arrArm)] else []
    let sArms := bodyArmsFor cx .small arityNames fallback firsts
    let psArmList : List (MutPattern Nat × MutExpr Nat) :=
      if sArms.isEmpty then []
      else
        [(pValPS (.bind "_p"),
          .letValue (pCellLiveOf .small .wildcard (.bind "_body")) (.read (varE "_p")) <|
          .matchValue (varE "_body")
            (sArms ++
              [(pBodyShellOf .small, trapForRep retRep "case: reset shell"),
               (.wildcard, fallback)]))]
    let mArms := bodyArmsFor cx .medium arityNames fallback firsts
    let pmArmList : List (MutPattern Nat × MutExpr Nat) :=
      if mArms.isEmpty then []
      else
        [(pValPM (.bind "_p"),
          .letValue (pCellLiveOf .medium .wildcard (.bind "_body")) (.read (varE "_p")) <|
          .matchValue (varE "_body")
            (mArms ++
              [(pBodyShellOf .medium, trapForRep retRep "case: reset shell"),
               (.wildcard, fallback)]))]
    let lArms := bodyArmsFor cx .large arityNames fallback firsts
    let plArmList : List (MutPattern Nat × MutExpr Nat) :=
      if lArms.isEmpty then []
      else
        [(pValPL (.bind "_p"),
          .letValue (pCellLiveOf .large .wildcard (.bind "_body")) (.read (varE "_p")) <|
          .matchValue (varE "_body")
            (lArms ++
              [(pBodyShellOf .large, trapForRep retRep "case: reset shell"),
               (.wildcard, fallback)]))]
    .matchValue (varE vb.name)
      (eArmList ++ natArms ++ c0ArmList ++ arrArmList ++ psArmList ++ pmArmList ++ plArmList ++
        [(.wildcard, fallback)])

/-! ## Lowering `Own.Plain.Code` with Typed Reps, RC Specialization, and `ConstNatMap` -/

/-- Update `ConstNatMap` for `.bind x r k`. -/
def nextConstNatMap (cn : ConstNatMap) (x : Var) (r : Rhs) : ConstNatMap :=
  let cn1 := killCnVar x cn
  match r with
  | .arg a =>
    match lookupConstNat cn a with
    | some n => (x, n) :: cn1
    | none => cn1
  | .prim (.word w .ofNat) [a] =>
    match lookupConstNat cn a with
    | some n => (x, n % w.size) :: cn1
    | none => cn1
  | .prim (.word w .toNat) [a] =>
    match lookupConstNat cn a with
    | some n => if n < w.size then (x, n) :: cn1 else cn1
    | none => cn1
  | .prim (.word w (.convert w')) [a] =>
    match lookupConstNat cn a with
    | some n => if n < w.size then (x, n % w'.size) :: cn1 else cn1
    | none => cn1
  | _ => cn1

/-- Specialized RC increment expression for typed binding `vb` (returns `none` for scalar elision). -/
def rcIncAction? (vb : VarBinding) (n : Nat) : Option (MutExpr Nat) :=
  if n == 0 || vb.rep.isScalar then none
  else match vb.rep with
  | .ptr sc => some (.call (rtRcIncNameOf sc) [varE vb.name, litE n])
  | .arr =>
    some (.matchValue (varE vb.name) [
      (pArrVal0, unitE),
      (pArrValSome (.bind "_p"), .call rtRcIncAName [varE "_p", litE n])
    ])
  | .val =>
    match vb.singleC0 with
    | some sc =>
      some (.matchValue (varE vb.name) [
        (pValC0 .wildcard, unitE),
        (pValPtrOf sc (.bind "_p"), .call (rtRcIncNameOf sc) [varE "_p", litE n])
      ])
    | none => some (.call rtRcIncName [varE vb.name, litE n])
  | _ => none

/-- Specialized RC decrement expression for typed binding `vb` (returns `none` for scalar elision). -/
def rcDecAction? (vb : VarBinding) : Option (MutExpr Nat) :=
  if vb.rep.isScalar then none
  else match vb.rep with
  | .ptr sc => some (.call (rtRcDecNameOf sc) [varE vb.name])
  | .arr =>
    some (.matchValue (varE vb.name) [
      (pArrVal0, unitE),
      (pArrValSome (.bind "_p"), .call rtRcDecAName [varE "_p"])
    ])
  | .val =>
    match vb.singleC0 with
    | some sc =>
      some (.matchValue (varE vb.name) [
        (pValC0 .wildcard, unitE),
        (pValPtrOf sc (.bind "_p"), .call (rtRcDecNameOf sc) [varE "_p"])
      ])
    | none => some (.call rtRcDecName [varE vb.name])
  | _ => none

mutual

def codeE (cx : Cx) (fid : FunId) (retRep : MutRep) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap) :
    IxCC.Own.Plain.Code → LowerM (MutExpr Nat)
  | .act (.inc x n) k => do
    let some vb := vm.lookup x | liftExcept (throw s!"inc: unbound variable {x}")
    unless n < rcLimit do liftExcept (throw s!"inc: count {n} >= 2^31")
    let ke ← codeE cx fid retRep vm jenv activeSlots loaded cn k
    match rcIncAction? vb n with
    | none => return ke
    | some actE => return seqE actE ke
  | .act (.dec x) k => do
    let some vb := vm.lookup x | liftExcept (throw s!"dec: unbound variable {x}")
    match rcDecAction? vb with
    | none =>
      -- Scalar dec is a 0-instruction no-op and preserves `loaded`!
      codeE cx fid retRep vm jenv activeSlots loaded cn k
    | some actE =>
      let ke ← codeE cx fid retRep vm jenv activeSlots [] cn k
      return seqE actE ke
  | .bind x r k => do
    let xRep := cx.varRep fid x
    let xC0 := cx.varSingleC0 fid x
    match r with
    | .proj z key i =>
      match lookupLoadedField loaded z key i with
      | some fnm =>
        let nx ← freshLocal
        let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := xC0 }
        let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv activeSlots
          (loaded.filter (·.1 != x)) (killCnVar x cn) k
        return letE nx (coerceRep .val xRep (varE fnm)) ke
      | none =>
        let some vbz := vm.lookup z | liftExcept (throw s!"proj: unbound variable {z}")
        match cx.ctorEntry? key with
        | some (idx, entry) =>
          let sc := sizeClassOfArity entry.arity
          if x != z && cx.F.known.natSucc != some key &&
              entry.arity > 0 && i < entry.arity &&
              (vbz.rep == .val || vbz.rep == .ptr sc) &&
              codeProjectsKeyBeforeMut z key k then
            let fNames ← freshLocals entry.arity
            let nx ← freshLocal
            let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := xC0 }
            let loaded' := (z, key, fNames) :: loaded.filter (·.1 != x)
            let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv activeSlots loaded'
              (killCnVar x cn) k
            let fi := fNames[i]?.getD "_v"
            let inner :=
              .matchValue (varE "_body") [
                (pBodyArity sc entry.arity (.literal idx) (fNames.map .bind),
                  letE nx (coerceRep .val xRep (varE fi)) ke),
                (.wildcard, trapForRep retRep "proj: constructor mismatch")
              ]
            if vbz.rep == .ptr sc then
              return .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE vbz.name)) inner
            else
              return .matchValue (varE vbz.name) [
                (pValPtrOf sc (.bind "_p"),
                  .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE "_p")) inner),
                (.wildcard, trapForRep retRep "proj: invalid value")
              ]
          else
            let (srcRep, pe) := projWithRep cx vbz key i
            let nx ← freshLocal
            let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := xC0 }
            let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv activeSlots
              (loaded.filter (·.1 != x)) (killCnVar x cn) k
            return letE nx (coerceRep srcRep xRep pe) ke
        | none =>
          let (srcRep, pe) := projWithRep cx vbz key i
          let nx ← freshLocal
          let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := xC0 }
          let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv activeSlots
            (loaded.filter (·.1 != x)) (killCnVar x cn) k
          return letE nx (coerceRep srcRep xRep pe) ke
    | _ =>
      let (srcRep, re) ← liftExcept (rhsE cx vm cn xRep r)
      let nx ← freshLocal
      let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := xC0 }
      let loaded' : LoadedMap :=
        match r with
        | .call _ _ | .prim (.arr _) _ => []
        | _ => loaded.filter (·.1 != x)
      let cn' := nextConstNatMap cn x r
      let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv activeSlots loaded' cn' k
      return letE nx (coerceRep srcRep xRep re) ke
  | .reset s x ctor fields uniq k => do
    let some vbx := vm.lookup x | liftExcept (throw s!"reset: unbound variable {x}")
    let re ← liftExcept (resetE cx vbx ctor fields uniq)
    let ke ← codeE cx fid retRep vm jenv ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] cn k
    return letE (slotName s) re ke
  | .reuse x s ctor args uniq k => do
    let some scReset := activeSlots.lookup s
      | liftExcept (throw s!"reuse: slot {s} is not active")
    let (srcRep, re) ← liftExcept (reuseE cx vm s scReset ctor args uniq)
    let nx ← freshLocal
    let xRep := cx.varRep fid x
    let vbX : VarBinding := { name := nx, rep := xRep, singleC0 := cx.varSingleC0 fid x }
    let ke ← codeE cx fid retRep ((x, vbX) :: vm) jenv (activeSlots.filter (·.1 != s)) []
      (killCnVar x cn) k
    return letE nx (coerceRep srcRep xRep re) ke
  | .dropSlot s k => do
    unless (activeSlots.lookup s).isSome do
      liftExcept (throw s!"dropSlot: slot {s} is not active")
    codeE cx fid retRep vm jenv (activeSlots.filter (·.1 != s)) loaded cn k
  | .ensureUnique dst src k => do
    let some vbs := vm.lookup src | liftExcept (throw s!"ensureUnique: unbound variable {src}")
    let dstRep := cx.varRep fid dst
    let ndst ← freshLocal
    let vbD : VarBinding := { name := ndst, rep := dstRep, singleC0 := cx.varSingleC0 fid dst }
    if vbs.rep.isScalar then
      let cn' := match cn.lookup src with
        | some n => (dst, n) :: killCnVar dst cn
        | none => killCnVar dst cn
      let ke ← codeE cx fid retRep ((dst, vbD) :: vm) jenv activeSlots
        (loaded.filter (·.1 != dst)) cn' k
      return letE ndst (coerceRep vbs.rep dstRep (varE vbs.name)) ke
    else
      let (resRep, euE) : MutRep × MutExpr Nat :=
        match vbs.rep with
        | .ptr sc => (.ptr sc, .call (rtEnsureUniqueNameOf sc) [varE vbs.name])
        | .arr =>
          (.arr, .matchValue (varE vbs.name) [
            (pArrVal0, arrVal0E),
            (pArrValSome (.bind "_p"), .call rtEnsureUniqueAName [varE "_p"])
          ])
        | .val =>
          match vbs.singleC0 with
          | some sc =>
            (.val, .matchValue (varE vbs.name) [
              (pValC0 (.bind "_t"), valC0E (varE "_t")),
              (pValPtrOf sc (.bind "_p"), valPtrOfE sc (.call (rtEnsureUniqueNameOf sc) [varE "_p"]))
            ])
          | none => (.val, .call rtEnsureUniqueName [varE vbs.name])
        | _ => (vbs.rep, varE vbs.name)
      let ke ← codeE cx fid retRep ((dst, vbD) :: vm) jenv activeSlots [] (killCnVar dst cn) k
      return letE ndst (coerceRep resRep dstRep euE) ke
  | .jp j ps _captured isRec body k => do
    let uses := if isRec then 999 else countJmp j k
    if !isRec && uses == 0 then
      codeE cx fid retRep vm (.dead j :: jenv) activeSlots loaded cn k
    else
      let caps := neededCaps vm jenv ps j isRec body
      let capNames := caps.map Prod.fst
      let paramReps := ps.map (cx.varRep fid)
      let paramSingleC0s := ps.map (cx.varSingleC0 fid)
      if !isRec && (uses == 1 || (uses ≤ 2 && !codeHasJp body) ||
          (uses ≤ 4 && isTinyLeafCode 6 body)) then
        let paramNames ← freshLocals ps.length
        let paramBindings : List VarBinding :=
          (paramNames.zip (paramReps.zip paramSingleC0s)).map fun (nm, r, c0) =>
            { name := nm, rep := r, singleC0 := c0 }
        let bodyVmBase := filterVm vm capNames
        let bodyVm := bindVm bodyVmBase ps paramBindings
        let bodyJenv := filterJenv jenv capNames
        let bodyCn := killCnVars ps (filterCn cn bodyVmBase)
        let bodyExpr ← codeE cx fid retRep bodyVm bodyJenv [] [] bodyCn body
        let sizeLimit := if uses ≤ 2 && !codeHasJp body then 80 else 64
        if uses == 1 || mutExprSize bodyExpr ≤ sizeLimit then
          codeE cx fid retRep vm
            (.inlined j caps (paramNames.zip paramReps) bodyExpr :: jenv)
            activeSlots loaded cn k
        else
          let uid ← freshJp
          let jpName := jpFunName fid uid
          let ji : JEntryL := .lifted j jpName caps paramReps
          emitLifted {
            name := jpName
            params := (caps ++ paramNames.zip paramReps).map fun (nm, r) => (nm, r.aiurTy)
            result := retRep.aiurTy
            body := bodyExpr
            isMutable := true
          }
          codeE cx fid retRep vm (ji :: jenv) activeSlots loaded cn k
      else
        let uid ← freshJp
        let jpName := jpFunName fid uid
        let paramNames ← freshLocals ps.length
        let paramBindings : List VarBinding :=
          (paramNames.zip (paramReps.zip paramSingleC0s)).map fun (nm, r, c0) =>
            { name := nm, rep := r, singleC0 := c0 }
        let ji : JEntryL := .lifted j jpName caps paramReps
        let bodyVmBase := filterVm vm capNames
        let bodyVm := bindVm bodyVmBase ps paramBindings
        let bodyJenv :=
          let base := filterJenv jenv capNames
          if isRec then ji :: base else base
        let bodyCn := killCnVars ps (filterCn cn bodyVmBase)
        let bodyExpr ← codeE cx fid retRep bodyVm bodyJenv [] [] bodyCn body
        emitLifted {
          name := jpName
          params := (caps ++ paramNames.zip paramReps).map fun (nm, r) => (nm, r.aiurTy)
          result := retRep.aiurTy
          body := bodyExpr
          isMutable := true
        }
        codeE cx fid retRep vm (ji :: jenv) activeSlots loaded cn k
  | .jmp j as => do
    let some ji := jenv.find? (·.id == j) | liftExcept (throw s!"jmp: unbound join point {j}")
    match ji with
    | .dead _ => liftExcept (throw s!"jmp: dead join point {j}")
    | .inlined _ _ params bodyExpr =>
      unless as.length == params.length do
        liftExcept (throw s!"jmp: join point {j} arity mismatch")
      let argExprs ← liftExcept (argsCoerced vm (params.map Prod.snd) as)
      return bindLets (params.map Prod.fst) argExprs bodyExpr
    | .lifted _ fnName caps paramReps =>
      unless as.length == paramReps.length do
        liftExcept (throw s!"jmp: join point {j} arity mismatch")
      let argExprs ← liftExcept (argsCoerced vm paramReps as)
      return .call fnName (caps.map (fun p => varE p.1) ++ argExprs)
  | .case x alts d => do
    let some vbx := vm.lookup x | liftExcept (throw s!"case: unbound variable {x}")
    let arityNames ←
      match vbx.rep with
      | .val | .ptr _ => allocArityLocals (collectAltArities cx alts)
      | _ => pure []
    let altExprs ← altsE cx fid retRep vm jenv activeSlots loaded cn x vbx.rep arityNames alts
    let dExpr ← optE cx fid retRep vm jenv activeSlots loaded cn d
    return caseE cx vbx retRep arityNames altExprs dExpr
  | .ret a => liftExcept (argCoerced vm retRep a)
  | .tcall g as => do
    let some fd := cx.F.fun? g | liftExcept (throw s!"tcall: unknown function {g}")
    unless g < cx.F.size do liftExcept (throw s!"tcall: function {g} outside program size")
    unless as.length == fd.params.length do
      liftExcept (throw s!"tcall: function {g} arity mismatch")
    let paramReps := cx.funParamReps g fd.params.length
    let argExprs ← liftExcept (argsCoerced vm paramReps as)
    return coerceRep (cx.funRetRep g) retRep (.call (funName g) argExprs)
  | .trap => pure (trapForRep retRep "trap")

def altsE (cx : Cx) (fid : FunId) (retRep : MutRep) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap)
    (scrutVar : Var) (scrutRep : MutRep) (arityNames : List (Nat × List String)) :
    List IxCC.Own.Plain.Alt → LowerM (List (CtorKey × MutExpr Nat))
  | [] => pure []
  | .mk k b :: rest => do
    let loadedArm : LoadedMap :=
      if cx.F.known.natSucc == some k || cx.F.known.natZero == some k then loaded
      else match cx.ctorEntry? k with
        | some (_, entry) =>
          let sc := sizeClassOfArity entry.arity
          if entry.arity > 0 && (scrutRep == .val || scrutRep == .ptr sc) then
            match arityNames.lookup entry.arity with
            | some fNames => (scrutVar, k, fNames) :: loaded
            | none => loaded
          else loaded
        | none => loaded
    let be ← codeE cx fid retRep vm jenv activeSlots loadedArm cn b
    let re ← altsE cx fid retRep vm jenv activeSlots loaded cn scrutVar scrutRep arityNames rest
    return (k, be) :: re

def optE (cx : Cx) (fid : FunId) (retRep : MutRep) (vm : VarMap) (jenv : List JEntryL)
    (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap) :
    Option IxCC.Own.Plain.Code → LowerM (Option (MutExpr Nat))
  | none => pure none
  | some c => do return some (← codeE cx fid retRep vm jenv activeSlots loaded cn c)

end

/-! ## Pure-Function Demotion Pass (`demotePureMutFns`) -/

/-- True iff `expr` performs a direct mutable RAM operation (`alloc`, `read`, `write`,
`allocSlice`, `sliceRead`, `sliceWrite`), matching `Aiur.Mutable.MutExpr.PureSafe`. -/
def hasDirectRamOps {α : Type} : MutExpr α → Bool
  | .alloc _ | .read _ | .write _ _
  | .allocSlice _ _ | .sliceRead _ _ | .sliceWrite _ _ _ => true
  | .literal _ | .var _ => false
  | .tuple items | .construct _ _ items | .call _ items =>
      (items.map hasDirectRamOps).any id
  | .project v _ | .store v | .load v | .sliceLen v | .neg v | .hint _ v _ =>
      hasDirectRamOps v
  | .letValue _ v b | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      hasDirectRamOps v || hasDirectRamOps b
  | .sliceSub a b c =>
      hasDirectRamOps a || hasDirectRamOps b || hasDirectRamOps c
  | .matchValue s arms =>
      hasDirectRamOps s || (arms.map fun arm => hasDirectRamOps arm.2).any id
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- All function/map names directly called inside `expr`. -/
def directCallees {α : Type} : MutExpr α → List String
  | .literal _ | .var _ => []
  | .tuple items | .construct _ _ items => items.flatMap directCallees
  | .call name items => name :: items.flatMap directCallees
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v
  | .neg v | .hint _ v _ => directCallees v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      directCallees v ++ directCallees b
  | .sliceWrite a b c | .sliceSub a b c =>
      directCallees a ++ directCallees b ++ directCallees c
  | .matchValue s arms =>
      directCallees s ++ arms.flatMap fun arm => directCallees arm.2
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- Monotonic greatest-fixpoint refinement over the set of RAM-free functions. -/
def refinePureSet (mapSet : Std.HashSet String) (fnInfos : List (String × List String)) :
    Nat → Std.HashSet String → Std.HashSet String
  | 0, s => s
  | fuel + 1, s =>
    let (s', changed) := fnInfos.foldl (init := (s, false)) fun (acc, ch) (nm, callees) =>
      if acc.contains nm then
        if callees.all fun c => mapSet.contains c || acc.contains c then
          (acc, ch)
        else
          (acc.erase nm, true)
      else
        (acc, ch)
    if changed then refinePureSet mapSet fnInfos fuel s' else s'

/-- Compute the set of function names in `prog` that are transitively free of RAM ops. -/
def computePureFnSet (prog : MutProgram Nat) : Std.HashSet String :=
  let mapSet := prog.maps.foldl (init := ({} : Std.HashSet String)) fun s m => s.insert m.name
  let fnInfos := prog.functions.filterMap fun f =>
    if !hasDirectRamOps f.body then some (f.name, (directCallees f.body).eraseDups) else none
  let initSet := fnInfos.foldl (init := ({} : Std.HashSet String)) fun s (nm, _) => s.insert nm
  refinePureSet mapSet fnInfos fnInfos.length initSet

/-- Demote every transitively RAM-free `MutFunction` in `prog` to `isMutable := false`,
eliminating entry/exit timestamps and `tJoin` constraints while preserving `noMemoize`,
`noImmutablePtrs`, names, parameter/result types, and bodies. -/
def demotePureMutFns (prog : MutProgram Nat) : MutProgram Nat :=
  let pureSet := computePureFnSet prog
  { prog with
    functions := prog.functions.map fun f =>
      if f.isMutable && pureSet.contains f.name then { f with isMutable := false } else f }

@[simp] theorem demotePureMutFns_noMemoize (prog : MutProgram Nat) :
    (demotePureMutFns prog).noMemoize = prog.noMemoize := rfl

@[simp] theorem demotePureMutFns_enums (prog : MutProgram Nat) :
    (demotePureMutFns prog).enums = prog.enums := rfl

@[simp] theorem demotePureMutFns_tables (prog : MutProgram Nat) :
    (demotePureMutFns prog).tables = prog.tables := rfl

@[simp] theorem demotePureMutFns_maps (prog : MutProgram Nat) :
    (demotePureMutFns prog).maps = prog.maps := rfl

theorem demotePureMutFns_names (prog : MutProgram Nat) :
    (demotePureMutFns prog).functions.map (·.name) = prog.functions.map (·.name) := by
  simp only [demotePureMutFns, List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_def]
  split <;> rfl

theorem demotePureMutFns_noImmutablePtrs {prog : MutProgram Nat}
    (h : ∀ func ∈ prog.functions, noImmutablePtrs func.body = true) :
    ∀ func ∈ (demotePureMutFns prog).functions, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [demotePureMutFns, List.mem_map] at hfn
  obtain ⟨orig, horig, rfl⟩ := hfn
  split
  · exact h orig horig
  · exact h orig horig

theorem demotePureMutFns_preserves_pure {prog : MutProgram Nat} {func : MutFunction Nat}
    (hmem : func ∈ prog.functions) (hpure : func.isMutable = false) :
    func ∈ (demotePureMutFns prog).functions := by
  simp only [demotePureMutFns, List.mem_map]
  refine ⟨func, hmem, ?_⟩
  simp [hpure]

/-! ## Functions, Entries, Program Assembly, and Full Perceus Pipeline -/

/-- Lower one `Own.Plain` function `fid` under `cx`, returning `[f<fid>] ++ liftedJoinPointFns`. -/
def funE (cx : Cx) (fid : FunId) (fd : IxCC.Fir.Fun) (body : IxCC.Own.Plain.Code) :
    Except String (List (MutFunction Nat)) := do
  let n := fd.params.length
  let paramReps := cx.funParamReps fid n
  let paramC0s := (List.range n).map (cx.funParamSingleC0 fid)
  let retRep := cx.funRetRep fid
  let ((paramNames, bodyExpr), st) ← (do
    let paramNames ← freshLocals n
    let paramBindings : List VarBinding :=
      (paramNames.zip (paramReps.zip paramC0s)).map fun (nm, r, c0) =>
        { name := nm, rep := r, singleC0 := c0 }
    let vm := bindVm [] (fd.params.map Prod.fst) paramBindings
    let bodyExpr ← codeE cx fid retRep vm [] [] [] [] body
    return (paramNames, bodyExpr)).run {}
  let mainFn : MutFunction Nat := {
    name := funName fid
    params := (paramNames.zip paramReps).map fun (nm, r) => (nm, r.aiurTy)
    result := retRep.aiurTy
    body := bodyExpr
    isMutable := true
  }
  return mainFn :: st.lifted

/-- Convert public `Field` entry parameters `x<j>` (`< 2^63`) into each export parameter's
static `MutRep` local `l<j>`. -/
def entryWrapArgs : List (Nat × MutRep) → MutExpr Nat → MutExpr Nat
  | [], body => body
  | (j, r) :: rest, body =>
    match r with
    | .u8 =>
      seqE (.call "u8_range" [varE (entryParamName j)])
        (letE (localName j) (varE (entryParamName j)) (entryWrapArgs rest body))
    | .u16 =>
      seqE (.call "p_range16" [varE (entryParamName j)])
        (letE (localName j) (varE (entryParamName j)) (entryWrapArgs rest body))
    | .u32 =>
      seqE (.call "p_range32" [varE (entryParamName j)])
        (letE (localName j) (varE (entryParamName j)) (entryWrapArgs rest body))
    | .u64 =>
      .letValue (.tuple [.bind "_lo", .bind "_hi"])
        (.call "p_u64_of_field" [varE (entryParamName j)])
        (letE (localName j) (.tuple [varE "_lo", varE "_hi"]) (entryWrapArgs rest body))
    | .val =>
      .letValue (.tuple [.bind "_lo", .bind "_hi"])
        (.call "p_u64_of_field" [varE (entryParamName j)])
        (letE (localName j) (valNE (varE "_lo") (varE "_hi")) (entryWrapArgs rest body))
    | _ => trapFieldE "entry: non-Nat parameter rep"

/-- Entry wrapper `main<i>(x0: Field, ...) -> Field` adapting public `< 2^63` `Field` inputs
to `f<exp>`'s `MutRep` parameters and packing its `MutRep` result back into `Field`. -/
def entryE (cx : Cx) (i : Nat) (exp : FunId) : Except String (MutFunction Nat) := do
  let some fd := cx.F.fun? exp | throw s!"export {i}: function {exp} is missing"
  unless exp < cx.F.size do throw s!"export {i}: function {exp} outside program size"
  let n := fd.params.length
  let paramReps := cx.funParamReps exp n
  let retRep := cx.funRetRep exp
  let callExpr := .call (funName exp) ((List.range n).map fun j => varE (localName j))
  let callAndUnwrap : MutExpr Nat :=
    match retRep with
    | .u8 | .u16 | .u32 | .enum => callExpr
    | .u64 =>
      .letValue (.tuple [.bind "_rlo", .bind "_rhi"]) callExpr
        (.call "p_field_of_u64" [varE "_rlo", varE "_rhi"])
    | .val =>
      .matchValue callExpr [
        (pValN (.bind "_rlo") (.bind "_rhi"),
          .call "p_field_of_u64" [varE "_rlo", varE "_rhi"]),
        (pValC0 (.bind "_r"), varE "_r"),
        (.wildcard, trapFieldE "entry: non-scalar result")
      ]
    | .irr | .ptr _ | .arr => seqE callExpr (trapFieldE "entry: non-scalar result")
  return {
    name := entryName i
    params := (List.range n).map fun j => (entryParamName j, .field)
    result := .field
    isMutable := true
    body := entryWrapArgs ((List.range n).zip paramReps) callAndUnwrap
  }

/-- Lower a complete `IxCC.Own.Plain.Program` under explicit `cert : IxCC.Fir.Shape.ShapeCert`
to `Aiur.Mutable.MutProgram Nat` with global `noMemoize := true` and `demotePureMutFns`. -/
def lowerOwnPlainWithCert (P : IxCC.Own.Plain.Program) (cert : IxCC.Fir.Shape.ShapeCert)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) : Except String (MutProgram Nat) := do
  unless allDistinct (P.source.ctors.map (·.key)) do
    throw "duplicate constructor key in constructor table"
  unless P.source.ctors.all (·.key != .arr) do
    throw "reserved array key in constructor table"
  unless P.source.ctors.length < rcLimit do
    throw "too many constructors"
  let cx : Cx := { F := P.source, cert }
  let fnGroups ← P.source.funList.mapM fun (f, fd) => do
    let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
    funE cx f fd body
  let fns := fnGroups.flatten
  let entries ← ((List.range P.source.exports.length).zip P.source.exports).mapM
    fun (i, exp) => entryE cx i exp
  return demotePureMutFns {
    functions := entries ++ fns ++ runtimeFunctions P.source.ctors cx.listIndices ++ primFns
    enums := repEnums P.source.ctors
    tables := primTables
    maps := primMaps
    noMemoize := true
  }

/-- Lower a complete `IxCC.Own.Plain.Program` using `ShapeInfer.inferMutableShapeCert P.source`. -/
def lowerOwnPlain (P : IxCC.Own.Plain.Program)
    (primFns : List (MutFunction Nat) := defaultPrimFns)
    (primTables : List (MutTable Nat) := defaultPrimTables)
    (primMaps : List MutMapDecl := defaultPrimMaps) : Except String (MutProgram Nat) :=
  lowerOwnPlainWithCert P (ShapeInfer.inferMutableShapeCert P.source) primFns primTables primMaps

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

/-- Full typed unboxed Perceus/FBIP compiler pipeline: runs certified `starkFirOpt`,
dispatches on `Own.Plain.firHasArrPrim`, verifies ownership fail-closed with
`Own.Plain.checkOwnedAuto`, infers a certified polyvariant `ShapeCert` via
`ShapeInfer.inferMutableShapeCert`, lowers via `lowerOwnPlain`, and demotes pure functions. -/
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

private theorem noImmutablePtrs_trapUnitE (msg : String) :
    noImmutablePtrs (trapUnitE msg) = true := by
  simp [trapUnitE, trapAssert, seqE, litE, unitE]

private theorem noImmutablePtrs_trapValE (msg : String) :
    noImmutablePtrs (trapValE msg) = true := by
  simp [trapValE, trapAssert, seqE, litE, valEE]

private theorem noImmutablePtrs_trapOptCellE (msg : String) :
    noImmutablePtrs (trapOptCellE msg) = true := by
  simp [trapOptCellE, trapAssert, seqE, litE, optNoneE]

private theorem noImmutablePtrs_trapFieldE (msg : String) :
    noImmutablePtrs (trapFieldE msg) = true := by
  simp [trapFieldE, trapAssert, seqE, litE]

private theorem noImmutablePtrs_trapU64E (msg : String) :
    noImmutablePtrs (trapU64E msg) = true := by
  simp [trapU64E, trapAssert, seqE, litE]

private theorem noImmutablePtrs_trapArrValE (msg : String) :
    noImmutablePtrs (trapArrValE msg) = true := by
  simp [trapArrValE, trapAssert, seqE, litE, arrVal0E]

private theorem noImmutablePtrs_trapPtrOfE (sc : SizeClass) (msg : String) :
    noImmutablePtrs (trapPtrOfE sc msg) = true := by
  simp [trapPtrOfE, trapAssert, seqE, litE, valEE, varE]

private theorem noImmutablePtrs_trapForRep (r : MutRep) (msg : String) :
    noImmutablePtrs (trapForRep r msg) = true := by
  cases r <;> simp [trapForRep, noImmutablePtrs_trapUnitE, noImmutablePtrs_trapFieldE,
    noImmutablePtrs_trapU64E, noImmutablePtrs_trapPtrOfE, noImmutablePtrs_trapArrValE,
    noImmutablePtrs_trapValE]

private theorem noImmutablePtrs_coerceRep (src dst : MutRep) (e : MutExpr Nat)
    (he : noImmutablePtrs e = true) :
    noImmutablePtrs (coerceRep src dst e) = true := by
  unfold coerceRep
  split
  · exact he
  · cases src <;> cases dst <;>
      simp [he, seqE, letE, varE, litE, unitE, valEE, valNE, valC0E, valArr0E, valPtrOfE, valPAE,
        arrVal0E, arrValSomeE, noImmutablePtrs_trapForRep, noImmutablePtrs_trapUnitE,
        noImmutablePtrs_trapFieldE, noImmutablePtrs_trapU64E, noImmutablePtrs_trapArrValE]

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

private theorem noImmutablePtrs_argWithRep {vm : VarMap} {a : Arg} {r : MutRep} {e : MutExpr Nat}
    (h : argWithRep vm a = .ok (r, e)) : noImmutablePtrs e = true := by
  cases a with
  | var x =>
    simp only [argWithRep] at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some vb =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [varE]
  | lit l =>
    cases l with
    | nat n =>
      simp only [argWithRep] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; simp [litE]
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h; simp [litE]
        · split at h
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; simp [litE]
          · split at h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h; simp [litE]
            · simp [throw, throwThe, MonadExceptOf.throw] at h
    | str _ => simp [argWithRep, throw, throwThe, MonadExceptOf.throw] at h
  | erased =>
    simp only [argWithRep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [unitE]

private theorem noImmutablePtrs_argCoerced {vm : VarMap} {dst : MutRep} {a : Arg} {e : MutExpr Nat}
    (h : argCoerced vm dst a = .ok e) : noImmutablePtrs e = true := by
  unfold argCoerced at h
  obtain ⟨⟨src, ae⟩, ha, hdone⟩ := Aiur.except_bind_ok.mp h
  obtain rfl := Aiur.except_pure_ok.mp hdone
  exact noImmutablePtrs_coerceRep src dst ae (noImmutablePtrs_argWithRep ha)

private theorem noImmutablePtrs_argsCoerced {vm : VarMap} :
    ∀ {rs : List MutRep} {as : List Arg} {es : List (MutExpr Nat)},
      argsCoerced vm rs as = .ok es → ∀ e ∈ es, noImmutablePtrs e = true
  | [], [], _, h, e, he => by
    simp only [argsCoerced, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at he
  | r :: rs, a :: as, _, h, e, he => by
    simp only [argsCoerced] at h
    obtain ⟨e0, he0, rest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨es0, hes0, hdone⟩ := Aiur.except_bind_ok.mp rest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp he with rfl | hin
    · exact noImmutablePtrs_argCoerced he0
    · exact noImmutablePtrs_argsCoerced hes0 e hin
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by
    simp [argsCoerced, throw, throwThe, MonadExceptOf.throw] at h

private theorem noImmutablePtrs_argsAsVal {vm : VarMap} {as : List Arg} {es : List (MutExpr Nat)}
    (h : argsAsVal vm as = .ok es) : ∀ e ∈ es, noImmutablePtrs e = true := by
  intro e he
  obtain ⟨a, _, ha⟩ := mapM_ok_mem h e he
  exact noImmutablePtrs_argCoerced ha

private theorem noImmutablePtrs_maskToWidth (w : IxCC.Src.Width) (src : MutRep) (e : MutExpr Nat)
    (he : noImmutablePtrs e = true) : noImmutablePtrs (maskToWidth w src e).2 = true := by
  unfold maskToWidth
  dsimp only
  by_cases hf : src.fitsWidth w = true
  · simp only [hf, ↓reduceIte]
    exact noImmutablePtrs_coerceRep _ _ _ he
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | w64 => exact noImmutablePtrs_coerceRep _ _ _ he
    | w32 =>
      cases src <;> simp [he, seqE, varE, noImmutablePtrs_trapFieldE]
    | w16 =>
      by_cases hs : src.isSmallNat = true <;>
        simp [hs, he, varE, noImmutablePtrs_coerceRep]
    | w8 =>
      by_cases hs : src.isSmallNat = true <;>
        simp [hs, he, varE, litE, noImmutablePtrs_coerceRep]

private theorem noImmutablePtrs_ite_bool {c : Bool} {a b : MutExpr Nat}
    (ha : noImmutablePtrs a = true) (hb : noImmutablePtrs b = true) :
    noImmutablePtrs (if c then a else b) = true := by
  cases c <;> assumption

private theorem noImmutablePtrs_fastConstLandSmall (w : IxCC.Src.Width) (origRep : MutRep)
    (xExpr : MutExpr Nat) (m : Nat) (hx : noImmutablePtrs xExpr = true) :
    noImmutablePtrs (fastConstLandSmall w origRep xExpr m) = true := by
  unfold fastConstLandSmall
  dsimp only
  split
  · exact noImmutablePtrs_ite_bool (by simp [litE]) (by simp [seqE, hx, litE])
  · split; · exact hx
    split; · simp [hx, varE]
    split; · simp [hx, varE]
    split; · simp [hx, varE, litE]
    split; · simp [hx, varE]
    split; · simp [hx, mulE, litE, varE]
    split; · simp [hx, mulE, litE, varE]
    split; · exact noImmutablePtrs_ite_bool (by simp [hx, litE, varE]) (by simp [hx, litE])
    simp [hx, litE]

private theorem noImmutablePtrs_fastConstLand64 (origRep : MutRep)
    (xExpr : MutExpr Nat) (m : Nat) (hx : noImmutablePtrs xExpr = true) :
    noImmutablePtrs (fastConstLand64 origRep xExpr m) = true := by
  unfold fastConstLand64
  generalize m % limbLimit = mLo
  generalize m / limbLimit = mHi
  by_cases h0 : (m == 0) = true
  · simp only [h0, ↓reduceIte]
    exact noImmutablePtrs_ite_bool (by simp [litE]) (by simp [seqE, hx, litE])
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (m == natLimit - 1) = true
  · simp only [h1, ↓reduceIte]; exact hx
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (m == 0xFFFF_FFFF) = true
  · simp only [h2, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (m == 0xFFFF) = true
  · simp only [h3, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (m == 0xFF) = true
  · simp only [h4, ↓reduceIte]; simp [hx, varE]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (m == 1) = true
  · simp only [h5, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : (m == 3) = true
  · simp only [h6, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h7 : m < 256
  · simp only [h7, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h7, ↓reduceIte]
  by_cases h8 : (mHi == 0) = true
  · simp only [h8, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  by_cases h9 : (mLo == 0) = true
  · simp only [h9, ↓reduceIte]
    by_cases hhi : (mHi == 0xFFFF_FFFF) = true <;> simp [hhi, hx, varE, litE]
  simp only [h9, Bool.false_eq_true, ↓reduceIte]
  by_cases h10 : (mLo == 0xFFFF_FFFF) = true
  · simp only [h10, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h10, Bool.false_eq_true, ↓reduceIte]
  by_cases h11 : (mHi == 0xFFFF_FFFF) = true
  · simp only [h11, ↓reduceIte]; simp [hx, varE, litE]
  simp only [h11, Bool.false_eq_true, ↓reduceIte]
  simp [hx, varE, litE]

private theorem noImmutablePtrs_wordPrimE {vm : VarMap} {cn : ConstNatMap} {w : IxCC.Src.Width}
    {op : IxCC.Src.WordOp} {args : List Arg} {r : MutRep} {e : MutExpr Nat}
    (h : wordPrimE vm cn w op args = .ok (r, e)) : noImmutablePtrs e = true := by
  unfold wordPrimE at h
  by_cases hbad : (op.isDecision || op.isLimb) = true
  · simp [hbad, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hlen : (args.length == op.arity) = true
    · simp only [hlen, ↓reduceIte] at h
      cases args with
      | nil => cases op <;> simp [throw, throwThe, MonadExceptOf.throw] at h
      | cons a tl1 =>
        cases tl1 with
        | nil =>
          cases op with
          | ofNat =>
            cases ha : argWithRep vm a with
            | error _ => simp [ha] at h
            | ok pa =>
              simp only [ha, Except.ok.injEq] at h
              have he : e = (maskToWidth w pa.1 pa.2).2 := (congrArg Prod.snd h).symm
              rw [he]
              exact noImmutablePtrs_maskToWidth w pa.1 pa.2 (noImmutablePtrs_argWithRep ha)
          | toNat =>
            cases ha : argWithRep vm a with
            | error _ => simp [ha] at h
            | ok pa =>
              simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              exact noImmutablePtrs_coerceRep _ _ _ (noImmutablePtrs_argWithRep ha)
          | convert w' =>
            cases ha : argWithRep vm a with
            | error _ => simp [ha] at h
            | ok pa =>
              have haeW := noImmutablePtrs_coerceRep pa.1 (MutRep.ofWidth w) pa.2
                (noImmutablePtrs_argWithRep ha)
              simp only [ha] at h
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl⟩
                exact noImmutablePtrs_coerceRep _ _ _ haeW
              · simp only [Except.ok.injEq] at h
                have he : e = (maskToWidth w' (MutRep.ofWidth w) (coerceRep pa.1 (MutRep.ofWidth w) pa.2)).2 :=
                  (congrArg Prod.snd h).symm
                rw [he]
                exact noImmutablePtrs_maskToWidth w' _ _ haeW
          | complement =>
            cases ha : argWithRep vm a with
            | error _ => simp [ha] at h
            | ok pa =>
              have haeW := noImmutablePtrs_coerceRep pa.1 (MutRep.ofWidth w) pa.2
                (noImmutablePtrs_argWithRep ha)
              simp only [ha] at h
              cases w <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, subE, litE, varE])
          | neg =>
            cases ha : argWithRep vm a with
            | error _ => simp [ha] at h
            | ok pa =>
              have haeW := noImmutablePtrs_coerceRep pa.1 (MutRep.ofWidth w) pa.2
                (noImmutablePtrs_argWithRep ha)
              simp only [ha] at h
              cases w <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, letE, subE, litE, varE])
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            cases ha : argWithRep vm a with
            | error _ =>
              cases op <;> simp [ha] at h
            | ok pa =>
              rcases pa with ⟨srcA, ae⟩
              have hae := noImmutablePtrs_argWithRep ha
              have haeW := noImmutablePtrs_coerceRep srcA (MutRep.ofWidth w) ae hae
              cases hb : argWithRep vm b with
              | error _ =>
                cases op <;> simp [ha, hb] at h
              | ok pb =>
                rcases pb with ⟨srcB, be⟩
                have hbe := noImmutablePtrs_argWithRep hb
                have hbeW := noImmutablePtrs_coerceRep srcB (MutRep.ofWidth w) be hbe
                cases op with
                | add | sub | mul =>
                  simp only [ha, hb] at h
                  cases w <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbeW, letE, addE, subE, mulE, varE, litE])
                | div =>
                  simp only [ha, hb] at h
                  split at h <;>
                    (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbeW, varE, litE])
                | mod =>
                  simp only [ha, hb] at h
                  split at h <;>
                    (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; first | (split <;> simp [haeW, seqE, litE]) | simp [haeW, hbeW, varE, litE])
                | land =>
                  simp only [ha, hb] at h
                  cases w with
                  | w8 =>
                    dsimp only at h
                    split at h <;>
                      (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; first | (split <;> simp [haeW, hbeW, seqE, litE]) | simp [haeW, hbeW, varE])
                  | w16 | w32 =>
                    dsimp only at h
                    split at h
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      exact noImmutablePtrs_fastConstLandSmall _ srcA _ _ haeW
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      exact noImmutablePtrs_fastConstLandSmall _ srcB _ _ hbeW
                    · split at h <;>
                        (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbeW, varE])
                  | w64 =>
                    dsimp only at h
                    split at h
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      exact noImmutablePtrs_fastConstLand64 srcA _ _ haeW
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      exact noImmutablePtrs_fastConstLand64 srcB _ _ hbeW
                    · split at h
                      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                        simp [hae, hbeW, varE, litE]
                      · split at h <;>
                          (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbe, hbeW, varE, litE])
                | lor | xor =>
                  simp only [ha, hb] at h
                  cases w with
                  | w8 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                    simp [haeW, hbeW, varE]
                  | w16 | w32 =>
                    dsimp only at h
                    split at h <;>
                      (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbeW, varE])
                  | w64 =>
                    dsimp only at h
                    split at h
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      simp [hae, hbeW, varE]
                    · split at h <;>
                        (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [haeW, hbe, hbeW, varE])
                | shiftRight =>
                  simp only [ha, hb] at h
                  cases w <;> (
                    split at h
                    · dsimp only at h
                      split at h
                      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                        exact haeW
                      · all_goals try split at h
                        all_goals try split at h
                        all_goals try split at h
                        all_goals try split at h
                        all_goals
                          (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩;
                           first | (simp [haeW, varE]; done) | simp [haeW, varE, litE])
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      simp [haeW, hbeW, varE, litE])
                | shiftLeft =>
                  simp only [ha, hb] at h
                  cases w <;> (
                    split at h
                    · dsimp only at h
                      split at h
                      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                        exact haeW
                      · all_goals try split at h
                        all_goals try split at h
                        all_goals
                          (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩;
                           first
                             | (simp [haeW, varE, litE]; done)
                             | (simp [haeW, mulE, varE, litE]; done)
                             | simp [haeW, letE, mulE, varE, litE])
                    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
                      simp [haeW, hbeW, varE, litE])
                | _ => simp [ha, hb, throw, throwThe, MonadExceptOf.throw] at h
          | cons _ _ => cases op <;> simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at h

private theorem noImmutablePtrs_withU64Limbs {vm : VarMap} {loNm hiNm : String} {a : Arg}
    {k : MutExpr Nat → MutExpr Nat → Except String (MutExpr Nat)} {e : MutExpr Nat}
    (hk : ∀ e1 e2 res, noImmutablePtrs e1 = true → noImmutablePtrs e2 = true →
      k e1 e2 = .ok res → noImmutablePtrs res = true)
    (h : withU64Limbs vm loNm hiNm a k = .ok e) : noImmutablePtrs e = true := by
  unfold withU64Limbs at h
  obtain ⟨⟨src, ae⟩, ha, hdone⟩ := Aiur.except_bind_ok.mp h
  dsimp only at hdone
  have hae := noImmutablePtrs_argWithRep ha
  split at hdone
  · exact hk ae (litE 0) e hae (by simp [litE]) hdone
  · obtain ⟨body, hbody, hret⟩ := Aiur.except_bind_ok.mp hdone
    obtain rfl := Aiur.except_pure_ok.mp hret
    simp [noImmutablePtrs_coerceRep src .u64 ae hae,
      hk (varE loNm) (varE hiNm) body (by simp [varE]) (by simp [varE]) hbody]

private theorem noImmutablePtrs_arrPrimE {vm : VarMap} {aop : IxCC.Src.ArrOp} {args : List Arg}
    {r : MutRep} {e : MutExpr Nat} (h : arrPrimE vm aop args = .ok (r, e)) :
    noImmutablePtrs e = true := by
  cases aop with
  | empty =>
    match args, h with
    | [cap], h =>
      unfold arrPrimE at h
      obtain ⟨⟨srcCap, capE⟩, hcap, hdone⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hdone
      have hce := noImmutablePtrs_argWithRep hcap
      split at hdone
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [arrVal0E]
      · split at hdone
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
          simp [hce, arrVal0E, noImmutablePtrs_trapArrValE]
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
          simp [hce, seqE, noImmutablePtrs_trapArrValE]
    | [], h | _ :: _ :: _, h => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | replicate =>
    match args, h with
    | [n, v], h =>
      unfold arrPrimE at h
      obtain ⟨ve, hve, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨body, hbody, hdone⟩ := Aiur.except_bind_ok.mp hrest
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      exact noImmutablePtrs_withU64Limbs (fun e1 e2 res h1 h2 hres => by
        obtain rfl := Aiur.except_pure_ok.mp hres
        simp [h1, h2, noImmutablePtrs_argCoerced hve]) hbody
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | size | pop | ofList | toList =>
    match args, h with
    | [a], h =>
      unfold arrPrimE at h
      obtain ⟨ae, hae, hdone⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp [noImmutablePtrs_argCoerced hae]
    | [], h | _ :: _ :: _, h => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | get =>
    match args, h with
    | [a, idx], h =>
      unfold arrPrimE at h
      obtain ⟨ae, hae, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨⟨srcI, ie⟩, hie, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have haOk := noImmutablePtrs_argCoerced hae
      have hiOk := noImmutablePtrs_argWithRep hie
      split at hdone
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [haOk, hiOk]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [haOk, noImmutablePtrs_coerceRep _ _ _ hiOk, varE]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | push | append =>
    match args, h with
    | [a, b], h =>
      unfold arrPrimE at h
      obtain ⟨ae, hae, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨be, hbe, hdone⟩ := Aiur.except_bind_ok.mp hrest
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp [noImmutablePtrs_argCoerced hae, noImmutablePtrs_argCoerced hbe]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | set =>
    match args, h with
    | [a, idx, v], h =>
      unfold arrPrimE at h
      obtain ⟨ae, hae, hrest1⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨ve, hve, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨body, hbody, hdone⟩ := Aiur.except_bind_ok.mp hrest2
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      exact noImmutablePtrs_withU64Limbs (fun e1 e2 res h1 h2 hres => by
        obtain rfl := Aiur.except_pure_ok.mp hres
        simp [h1, h2, noImmutablePtrs_argCoerced hae, noImmutablePtrs_argCoerced hve]) hbody
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h =>
      simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | extract =>
    match args, h with
    | [a, s, ev], h =>
      unfold arrPrimE at h
      obtain ⟨ae, hae, hrest⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨body, hbody, hdone⟩ := Aiur.except_bind_ok.mp hrest
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      have haOk := noImmutablePtrs_argCoerced hae
      exact noImmutablePtrs_withU64Limbs (fun s1 s2 r1 hs1 hs2 hr1 =>
        noImmutablePtrs_withU64Limbs (fun e1 e2 r2 he1 he2 hr2 => by
          obtain rfl := Aiur.except_pure_ok.mp hr2
          simp [haOk, hs1, hs2, he1, he2]) hr1) hbody
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h =>
      simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | copySlice =>
    match args, h with
    | [src, so, dst, do_, len], h =>
      unfold arrPrimE at h
      obtain ⟨srcE, hsrc, r1⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨dstE, hdst, r2⟩ := Aiur.except_bind_ok.mp r1
      obtain ⟨body, hbody, hdone⟩ := Aiur.except_bind_ok.mp r2
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      have hsrcOk := noImmutablePtrs_argCoerced hsrc
      have hdstOk := noImmutablePtrs_argCoerced hdst
      exact noImmutablePtrs_withU64Limbs (fun s1 s2 res1 hs1 hs2 hres1 =>
        noImmutablePtrs_withU64Limbs (fun d1 d2 res2 hd1 hd2 hres2 =>
          noImmutablePtrs_withU64Limbs (fun l1 l2 res3 hl1 hl2 hres3 => by
            obtain rfl := Aiur.except_pure_ok.mp hres3
            simp [hsrcOk, hdstOk, hs1, hs2, hd1, hd2, hl1, hl2]) hres2) hres1) hbody
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
    | _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
      simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h
  | toLimbs | ofLimbs => simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at h

private theorem noImmutablePtrs_primE {cx : Cx} {vm : VarMap} {cn : ConstNatMap} {dstRep : MutRep}
    {op : IxCC.Lam.Prim} {args : List Arg} {r : MutRep} {e : MutExpr Nat}
    (h : primE cx vm cn dstRep op args = .ok (r, e)) : noImmutablePtrs e = true := by
  cases op with
  | word w wop => exact noImmutablePtrs_wordPrimE h
  | arr aop => exact noImmutablePtrs_arrPrimE h
  | natBeq =>
    unfold primE at h
    by_cases hlen : (args.length == 2) = true
    · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      cases hbi : cx.boolIndices with
      | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at h
      | some bi =>
        simp only [hbi] at h
        match args, h with
        | [a, b], h =>
          cases ha : argWithRep vm a with
          | error _ => simp [ha] at h
          | ok pa =>
            rcases pa with ⟨srcA, ae⟩
            have hae := noImmutablePtrs_argWithRep ha
            simp only [ha] at h
            cases hb : argWithRep vm b with
            | error _ => simp [hb] at h
            | ok pb =>
              rcases pb with ⟨srcB, be⟩
              have hbe := noImmutablePtrs_argWithRep hb
              simp only [hb] at h
              split at h <;>
                (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp [hae, hbe, subE, litE, varE, noImmutablePtrs_coerceRep])
        | [], h | [_], h | _ :: _ :: _ :: _, h =>
          simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | natBlt | natBle =>
    unfold primE at h
    by_cases hlen : (args.length == 2) = true
    · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      cases hbi : cx.boolIndices with
      | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at h
      | some bi =>
        simp only [hbi] at h
        match args, h with
        | [a, b], h =>
          cases ha : argWithRep vm a with
          | error _ => simp [ha] at h
          | ok pa =>
            rcases pa with ⟨srcA, ae⟩
            have hae := noImmutablePtrs_argWithRep ha
            simp only [ha] at h
            cases hb : argWithRep vm b with
            | error _ => simp [hb] at h
            | ok pb =>
              rcases pb with ⟨srcB, be⟩
              have hbe := noImmutablePtrs_argWithRep hb
              simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              simp only [noImmutablePtrs_matchValue, litE, noImmutablePtrs_literal,
                noImmutablePtrs_trapFieldE, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq, Bool.and_eq_true, and_self, and_true]
              split
              · simp [hae, hbe]
              · split
                · simp [hae, hbe]
                · simp [noImmutablePtrs_coerceRep srcA .u64 ae hae,
                    noImmutablePtrs_coerceRep srcB .u64 be hbe, varE]
        | [], h | [_], h | _ :: _ :: _ :: _, h =>
          simp [throw, throwThe, MonadExceptOf.throw] at h
    · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | natPred =>
    unfold primE at h
    match args, h with
    | [a], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hdone⟩ := Aiur.except_bind_ok.mp h
      have hae := noImmutablePtrs_argWithRep ha
      dsimp only at hdone
      split at hdone
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [hae, letE, subE, litE, varE]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [noImmutablePtrs_coerceRep srcA .u64 ae hae, varE]
    | [], h | _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natAdd =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · split at hdone <;>
          (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
           simp [hae, hbe, letE, seqE, addE, varE])
      · split at hdone
        · split at hdone
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
            simp [hae, hbe, letE, seqE, addE, varE]
          · split at hdone <;>
              (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
               simp [hae, hbe, letE, seqE, addE, varE])
        · split at hdone
          · split at hdone <;>
              (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
               simp [hae, hbe, letE, seqE, addE, varE, litE])
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
            simp [noImmutablePtrs_coerceRep srcA .u64 ae hae,
              noImmutablePtrs_coerceRep srcB .u64 be hbe, varE]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natSub | natLand =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [hae, hbe, varE]
      · split at hdone <;>
          (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
           simp [hae, hbe, varE, litE, noImmutablePtrs_coerceRep])
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natMul =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · split at hdone <;>
          (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
           simp [hae, hbe, letE, seqE, mulE, varE])
      · split at hdone
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
             simp [hae, hbe, letE, seqE, mulE, varE])
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
             simp [hae, hbe, varE, litE, noImmutablePtrs_coerceRep])
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natDiv | natMod =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · split at hdone
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE])
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE])
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE])
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
             simp [hae, hbe, varE, litE, noImmutablePtrs_coerceRep])
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [noImmutablePtrs_coerceRep srcA .u64 ae hae,
          noImmutablePtrs_coerceRep srcB .u64 be hbe, varE]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natLor | natXor =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [hae, hbe, varE]
      · split at hdone <;>
          (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
           simp [hae, hbe, varE, noImmutablePtrs_coerceRep])
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natShr =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      split at hdone
      · split at hdone
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); exact hae
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE]
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE]
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone); simp [hae, varE]
        · split at hdone <;>
            (obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
             simp [hae, varE, litE])
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
          simp [hae, noImmutablePtrs_coerceRep srcB .u64 be hbe, varE, litE]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp [noImmutablePtrs_coerceRep srcA .u64 ae hae,
          noImmutablePtrs_coerceRep srcB .u64 be hbe, varE]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h
  | natShl | natPow | natGcd =>
    unfold primE at h
    match args, h with
    | [a, b], h =>
      obtain ⟨⟨srcA, ae⟩, ha, hrest⟩ := Aiur.except_bind_ok.mp h
      dsimp only at hrest
      obtain ⟨⟨srcB, be⟩, hb, hdone⟩ := Aiur.except_bind_ok.mp hrest
      dsimp only at hdone
      have hae := noImmutablePtrs_argWithRep ha
      have hbe := noImmutablePtrs_argWithRep hb
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp [noImmutablePtrs_coerceRep srcA .u64 ae hae,
        noImmutablePtrs_coerceRep srcB .u64 be hbe, varE]
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem noImmutablePtrs_projWithRep (cx : Cx) (vb : VarBinding) (key : CtorKey) (i : Nat) :
    noImmutablePtrs (projWithRep cx vb key i).2 = true := by
  unfold projWithRep
  split
  · split <;> simp [varE, subE, litE, noImmutablePtrs_trapFieldE, noImmutablePtrs_trapU64E]
  · cases hrep : vb.rep with
    | ptr sc =>
      simp only []
      cases cx.ctorEntry? key with
      | none => exact noImmutablePtrs_trapValE _
      | some p =>
        rcases p with ⟨idx, entry⟩
        dsimp only
        split
        · simp [varE, noImmutablePtrs_trapValE]
        · exact noImmutablePtrs_trapValE _
    | val =>
      dsimp only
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
              .letValue (pCellLiveOf sc .wildcard (.bind "_body")) (.read (varE "_p")) <|
              .matchValue (varE "_body") [
                (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ])]
          else []
        | none => []
      have hnat : ∀ arm ∈ natArm, noImmutablePtrs arm.2 = true := by
        intro arm harm
        simp only [natArm] at harm
        split at harm
        · simp only [List.mem_singleton] at harm; subst harm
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
          · simp only [List.mem_singleton] at harm; subst harm
            simp [varE, noImmutablePtrs_trapValE]
          · simp at harm
      cases hempty : (natArm ++ tableArm).isEmpty with
      | true =>
        simp only [↓reduceIte]
        exact noImmutablePtrs_trapValE _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, noImmutablePtrs_matchValue,
          varE, noImmutablePtrs_var, true_and]
        intro arm harm
        simp only [List.mem_append, List.mem_singleton] at harm
        rcases harm with (hn | ht) | rfl
        · exact hnat arm hn
        · exact htab arm ht
        · exact noImmutablePtrs_trapValE _
    | _ => exact noImmutablePtrs_trapValE _

private theorem noImmutablePtrs_rhsE {cx : Cx} {vm : VarMap} {cn : ConstNatMap} {dstRep : MutRep}
    {r : Rhs} {resR : MutRep} {e : MutExpr Nat}
    (h : rhsE cx vm cn dstRep r = .ok (resR, e)) : noImmutablePtrs e = true := by
  cases r with
  | arg a => exact noImmutablePtrs_argWithRep h
  | ctor c as =>
    unfold rhsE at h
    cases hce : cx.ctorEntry? c.key with
    | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      simp only [hce] at h
      split at h
      · simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          simp [litE]
        · cases haes : argsAsVal vm as with
          | error err => simp [haes] at h
          | ok aes =>
            simp only [haes, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have harg := noImmutablePtrs_argsAsVal haes
            simp only [cellLiveOfE, bodyArityE, litE,
              noImmutablePtrs_construct, noImmutablePtrs_alloc, noImmutablePtrs_literal,
              List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and]
            exact harg
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | proj y key i =>
    unfold rhsE at h
    cases hlu : vm.lookup y with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
    | some vb =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at h
      have he : e = (projWithRep cx vb key i).2 := (congrArg Prod.snd h).symm
      rw [he]
      exact noImmutablePtrs_projWithRep cx vb key i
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
        · cases haes : argsCoerced vm (cx.funParamReps g fd.params.length) as with
          | error err => simp [haes] at h
          | ok aes =>
            simp only [haes, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            simp only [noImmutablePtrs_call]
            exact noImmutablePtrs_argsCoerced haes
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem noImmutablePtrs_optSomeSlotOfE (sc : SizeClass) (e : MutExpr Nat)
    (he : noImmutablePtrs e = true) : noImmutablePtrs (optSomeSlotOfE sc e) = true := by
  cases sc <;> simp [optSomeSlotOfE, he]

private theorem noImmutablePtrs_resetE {cx : Cx} {vb : VarBinding} {ctor : IxCC.Fir.CtorInfo}
    {fields : List (Option Var)} {uniq : Bool} {e : MutExpr Nat}
    (h : resetE cx vb ctor fields uniq = .ok e) : noImmutablePtrs e = true := by
  unfold resetE at h
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    simp only [hce] at h
    split at h
    · simp only [pure, Except.pure] at h
      set sc := sizeClassOfArity p.2.arity
      have hdead : ∀ op ∈ ((fieldPatNames p.2.arity).zip fields).filterMap
          (fun x => if x.2.isNone then some (.call rtRcDecName [varE x.1]) else none),
          noImmutablePtrs op = true := by
        intro op hop
        rw [List.mem_filterMap] at hop
        obtain ⟨⟨fnm, opt⟩, _, hopt⟩ := hop
        split at hopt
        · simp only [Option.some.injEq] at hopt; subst hopt; simp [varE]
        · simp at hopt
      have hlive : ∀ op ∈ ((fieldPatNames p.2.arity).zip fields).filterMap
          (fun x => if x.2.isSome then some (.call rtRcIncName [varE x.1, litE 1]) else none),
          noImmutablePtrs op = true := by
        intro op hop
        rw [List.mem_filterMap] at hop
        obtain ⟨⟨fnm, opt⟩, _, hopt⟩ := hop
        split at hopt
        · simp only [Option.some.injEq] at hopt; subst hopt; simp [varE, litE]
        · simp at hopt
      have hmk : ∀ (pe : MutExpr Nat), noImmutablePtrs pe = true →
          noImmutablePtrs (if uniq then
            .letValue (pCellLiveOf sc (.bind "_rc") (.bind "_body")) (.read pe)
              (.matchValue (varE "_rc") [
                (.literal 1,
                  .matchValue (varE "_body") [
                    (pBodyArity sc p.2.arity (.literal p.1) (fieldPats p.2.arity),
                      seqE (.write pe (cellLiveOfE sc (litE 1) (bodyShellOfE sc)))
                        (seqExprs (((fieldPatNames p.2.arity).zip fields).filterMap
                          (fun x => if x.2.isNone then some (.call rtRcDecName [varE x.1]) else none))
                          (optSomeSlotOfE sc pe))),
                    (.wildcard, trapOptCellE "reset: constructor mismatch")
                  ]),
                (.wildcard, trapOptCellE "reset: non-unique cell on static unique reset")
              ])
          else
            .letValue (pCellLiveOf sc (.bind "_rc") (.bind "_body")) (.read pe)
              (.matchValue (varE "_body") [
                (pBodyArity sc p.2.arity (.literal p.1) (fieldPats p.2.arity),
                  .matchValue (varE "_rc") [
                    (.literal 0, trapOptCellE "reset: zero rc"),
                    (.literal 1,
                      seqE (.write pe (cellLiveOfE sc (litE 1) (bodyShellOfE sc)))
                        (seqExprs (((fieldPatNames p.2.arity).zip fields).filterMap
                          (fun x => if x.2.isNone then some (.call rtRcDecName [varE x.1]) else none))
                          (optSomeSlotOfE sc pe))),
                    (.wildcard,
                      seqE (.write pe (cellLiveOfE sc (subE (varE "_rc") (litE 1)) (varE "_body")))
                        (seqExprs (((fieldPatNames p.2.arity).zip fields).filterMap
                          (fun x => if x.2.isSome then some (.call rtRcIncName [varE x.1, litE 1]) else none))
                          optNoneE))
                  ]),
                (.wildcard, trapOptCellE "reset: constructor mismatch")
              ])) = true := by
        intro pe hpe
        have hoptNone : noImmutablePtrs optNoneE = true := by simp [optNoneE]
        have hdSeq := noImmutablePtrs_seqExprs _ _ hdead (noImmutablePtrs_optSomeSlotOfE sc pe hpe)
        have hlSeq := noImmutablePtrs_seqExprs _ _ hlive hoptNone
        cases uniq
        · simp only [Bool.false_eq_true, ↓reduceIte, noImmutablePtrs_letValue, noImmutablePtrs_read,
            noImmutablePtrs_matchValue, noImmutablePtrs_write, seqE, cellLiveOfE, bodyShellOfE,
            subE, noImmutablePtrs_construct, noImmutablePtrs_binary, noImmutablePtrs_trapOptCellE,
            hpe, hdSeq, hlSeq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq, Bool.and_eq_true]
          simp [varE, litE]
        · simp only [↓reduceIte, noImmutablePtrs_letValue, noImmutablePtrs_read,
            noImmutablePtrs_matchValue, noImmutablePtrs_write, seqE, cellLiveOfE, bodyShellOfE,
            noImmutablePtrs_construct, noImmutablePtrs_trapOptCellE, hpe, hdSeq,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            Bool.and_eq_true]
          simp [varE, litE]
      split at h
      · simp only [Except.ok.injEq] at h; subst h
        exact hmk (varE vb.name) (by simp [varE])
      · split at h
        · simp only [Except.ok.injEq] at h; subst h
          have hfallback : noImmutablePtrs
              (if uniq then trapOptCellE "reset: non-pointer on static unique reset"
               else if IxCC.Own.Plain.fieldsMask fields == 0 then optNoneE
               else trapOptCellE "reset: non-pointer with live fields") = true := by
            cases uniq
            · simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · simp [optNoneE]
              · exact noImmutablePtrs_trapOptCellE _
            · simp only [↓reduceIte]
              exact noImmutablePtrs_trapOptCellE _
          have hbodyOk := hmk (varE "_p") (by simp [varE])
          simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hbodyOk, hfallback⟩
        · split at h <;> (simp only [Except.ok.injEq] at h; subst h)
          · exact noImmutablePtrs_trapOptCellE _
          · simp [optNoneE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem noImmutablePtrs_reuseSlotClassArm (sc other : SizeClass) :
    noImmutablePtrs (reuseSlotClassArm sc other).2 = true := by
  unfold reuseSlotClassArm
  split <;> simp [seqE, cellLiveOfE, varE, litE]

private theorem noImmutablePtrs_reuseE {cx : Cx} {vm : VarMap} {s : Nat} {scReset : SizeClass}
    {ctor : IxCC.Fir.CtorInfo} {args : List Arg} {uniq : Bool} {r : MutRep} {e : MutExpr Nat}
    (h : reuseE cx vm s scReset ctor args uniq = .ok (r, e)) : noImmutablePtrs e = true := by
  unfold reuseE at h
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    simp only [hce] at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨aes, haes, hdone⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      have harg := noImmutablePtrs_argsAsVal haes
      have hnone : noImmutablePtrs
          (if uniq then trapPtrOfE (sizeClassOfArity p.2.arity) "reuse: empty static unique slot"
           else .alloc (cellLiveOfE (sizeClassOfArity p.2.arity) (litE 1) (varE "_body"))) = true := by
        cases uniq <;> simp [noImmutablePtrs_trapPtrOfE, cellLiveOfE, varE, litE]
      simp only [letE, bodyArityE, varE, litE,
        noImmutablePtrs_letValue, noImmutablePtrs_construct, noImmutablePtrs_matchValue,
        noImmutablePtrs_var, noImmutablePtrs_literal,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Bool.and_eq_true, true_and, and_true, noImmutablePtrs_reuseSlotClassArm,
        noImmutablePtrs_trapPtrOfE]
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

private theorem noImmutablePtrs_caseE (cx : Cx) (vb : VarBinding) (retRep : MutRep)
    (arityNames : List (Nat × List String))
    (alts : List (CtorKey × MutExpr Nat)) (dflt : Option (MutExpr Nat))
    (halts : ∀ p ∈ alts, noImmutablePtrs p.2 = true)
    (hdflt : ∀ d, dflt = some d → noImmutablePtrs d = true) :
    noImmutablePtrs (caseE cx vb retRep arityNames alts dflt) = true := by
  have hfirsts : ∀ p ∈ firstPerKey [] alts, noImmutablePtrs p.2 = true := by
    intro p hp
    rcases firstPerKey_mem [] alts p hp with hnil | hin
    · simp at hnil
    · exact halts p hin
  have hfb : noImmutablePtrs (dflt.getD (trapForRep retRep "case: no matching alternative")) = true := by
    cases dflt with
    | none => exact noImmutablePtrs_trapForRep _ _
    | some d => exact hdflt d rfl
  have hpick : ∀ ok : Option CtorKey,
      noImmutablePtrs (match ok with
        | some k => ((firstPerKey [] alts).find? (·.1 == k)).map Prod.snd
            |>.getD (dflt.getD (trapForRep retRep "case: no matching alternative"))
        | none => trapForRep retRep "case: unpinned Nat literal") = true := by
    intro ok
    cases ok with
    | none => exact noImmutablePtrs_trapForRep _ _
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
        |>.getD (dflt.getD (trapForRep retRep "case: no matching alternative"))) = true :=
    hpick (some .arr)
  unfold caseE
  dsimp only
  cases hrep : vb.rep with
  | irr => exact noImmutablePtrs_trapForRep _ _
  | u8 | u16 | u32 | u64 => simp [varE, hpick]
  | arr => exact harr
  | «enum» =>
    simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
      List.mem_append, List.mem_singleton]
    rintro arm (hc0 | rfl)
    · exact noImmutablePtrs_c0Arms cx (firstPerKey [] alts) hfirsts arm hc0
    · exact hfb
  | ptr sc =>
    simp only [noImmutablePtrs_letValue, noImmutablePtrs_read, varE, noImmutablePtrs_var,
      noImmutablePtrs_matchValue, Bool.and_eq_true, true_and,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro arm (hb | rfl | rfl)
    · exact noImmutablePtrs_bodyArmsFor cx sc arityNames _ (firstPerKey [] alts) hfb hfirsts arm hb
    · exact noImmutablePtrs_trapForRep _ _
    · exact hfb
  | val =>
    simp only [noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and,
      List.mem_append, List.mem_singleton]
    rintro arm (((((((he | hnat) | hc0) | harr0) | hps) | hpm) | hpl) | rfl)
    · split at he
      · simp only [List.mem_singleton] at he; subst he; exact noImmutablePtrs_trapForRep _ _
      · simp at he
    · have hnatArm : noImmutablePtrs
          ((MutExpr.tuple [MutExpr.var "_lo", MutExpr.var "_hi"]).matchValue
            [(MutPattern.tuple [MutPattern.literal 0, MutPattern.literal 0],
                match cx.F.known.natZero with
                | some k =>
                  ((firstPerKey [] alts).find? (·.1 == k)).map Prod.snd
                    |>.getD (dflt.getD (trapForRep retRep "case: no matching alternative"))
                | none => trapForRep retRep "case: unpinned Nat literal"),
              (MutPattern.wildcard,
                match cx.F.known.natSucc with
                | some k =>
                  ((firstPerKey [] alts).find? (·.1 == k)).map Prod.snd
                    |>.getD (dflt.getD (trapForRep retRep "case: no matching alternative"))
                | none => trapForRep retRep "case: unpinned Nat literal")]) = true := by
        simp only [noImmutablePtrs_matchValue, noImmutablePtrs_tuple, noImmutablePtrs_var,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          true_and, and_true]
        exact ⟨hpick cx.F.known.natZero, hpick cx.F.known.natSucc⟩
      split at hnat
      · split at hnat
        · simp only [List.mem_singleton] at hnat; subst hnat; exact hnatArm
        · simp at hnat
      · simp only [↓reduceIte, List.mem_singleton] at hnat; subst hnat; exact hnatArm
    · split at hc0
      · simp at hc0
      · simp only [List.mem_singleton] at hc0; subst hc0
        simp only [noImmutablePtrs_matchValue, noImmutablePtrs_var, true_and,
          List.mem_append, List.mem_singleton]
        rintro a (hin | rfl)
        · exact noImmutablePtrs_c0Arms cx (firstPerKey [] alts) hfirsts a hin
        · exact hfb
    · split at harr0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at harr0
        rcases harr0 with rfl | rfl <;> exact harr
      · simp at harr0
    · split at hps
      · simp at hps
      · simp only [List.mem_singleton] at hps; subst hps
        simp only [noImmutablePtrs_letValue, noImmutablePtrs_read, noImmutablePtrs_var,
          noImmutablePtrs_matchValue, Bool.and_eq_true, true_and,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (hs | rfl | rfl)
        · exact noImmutablePtrs_bodyArmsFor cx .small arityNames _ (firstPerKey [] alts) hfb hfirsts a hs
        · exact noImmutablePtrs_trapForRep _ _
        · exact hfb
    · split at hpm
      · simp at hpm
      · simp only [List.mem_singleton] at hpm; subst hpm
        simp only [noImmutablePtrs_letValue, noImmutablePtrs_read, noImmutablePtrs_var,
          noImmutablePtrs_matchValue, Bool.and_eq_true, true_and,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (hm | rfl | rfl)
        · exact noImmutablePtrs_bodyArmsFor cx .medium arityNames _ (firstPerKey [] alts) hfb hfirsts a hm
        · exact noImmutablePtrs_trapForRep _ _
        · exact hfb
    · split at hpl
      · simp at hpl
      · simp only [List.mem_singleton] at hpl; subst hpl
        simp only [noImmutablePtrs_letValue, noImmutablePtrs_read, noImmutablePtrs_var,
          noImmutablePtrs_matchValue, Bool.and_eq_true, true_and,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (hl | rfl | rfl)
        · exact noImmutablePtrs_bodyArmsFor cx .large arityNames _ (firstPerKey [] alts) hfb hfirsts a hl
        · exact noImmutablePtrs_trapForRep _ _
        · exact hfb
    · exact hfb

private theorem noImmutablePtrs_rcIncAction? (vb : VarBinding) (n : Nat) (e : MutExpr Nat)
    (h : rcIncAction? vb n = some e) : noImmutablePtrs e = true := by
  unfold rcIncAction? at h
  split at h
  · cases h
  · cases hr : vb.rep <;> simp only [hr] at h
    all_goals first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; simp [varE, litE, unitE])
      | (cases hc0 : vb.singleC0 <;> simp only [hc0, Option.some.injEq] at h <;>
          (subst h; simp [varE, litE, unitE]))

private theorem noImmutablePtrs_rcDecAction? (vb : VarBinding) (e : MutExpr Nat)
    (h : rcDecAction? vb = some e) : noImmutablePtrs e = true := by
  unfold rcDecAction? at h
  split at h
  · cases h
  · cases hr : vb.rep <;> simp only [hr] at h
    all_goals first
      | (cases h; done)
      | (simp only [Option.some.injEq] at h; subst h; simp [varE, unitE])
      | (cases hc0 : vb.singleC0 <;> simp only [hc0, Option.some.injEq] at h <;>
          (subst h; simp [varE, unitE]))

private def LiftedOk (st : LowerState) : Prop :=
  ∀ func ∈ st.lifted, func.isMutable = true ∧ noImmutablePtrs func.body = true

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

private theorem codeE_invariants (cx : Cx) (fid : FunId) (retRep : MutRep) :
    ∀ (c : IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap)
      (st st' : LowerState) (e : MutExpr Nat),
      LiftedOk st →
      JEnvOk jenv →
      codeE cx fid retRep vm jenv activeSlots loaded cn c st = .ok (e, st') →
      noImmutablePtrs e = true ∧ LiftedOk st'
  | .act (.inc x n) k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some vb =>
      simp only [hlu] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind] at h
        cases hk : codeE cx fid retRep vm jenv activeSlots loaded cn k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk] at h
          obtain ⟨hke, hst'⟩ :=
            codeE_invariants cx fid retRep k vm jenv activeSlots loaded cn st res.2 res.1 hok hjok hk
          cases hact : rcIncAction? vb n with
          | none =>
            simp only [hact, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hke, hst'⟩
          | some actE =>
            simp only [hact, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by simp [seqE, noImmutablePtrs_rcIncAction? vb n actE hact, hke], hst'⟩
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .act (.dec x) k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some vb =>
      simp only [hlu] at h
      cases hact : rcDecAction? vb with
      | none =>
        simp only [hact] at h
        exact codeE_invariants cx fid retRep k vm jenv activeSlots loaded cn st st' e hok hjok h
      | some actE =>
        simp only [hact, bind, StateT.bind, Except.bind] at h
        cases hk : codeE cx fid retRep vm jenv activeSlots [] cn k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hke, hst'⟩ :=
            codeE_invariants cx fid retRep k vm jenv activeSlots [] cn st res.2 res.1 hok hjok hk
          exact ⟨by simp [seqE, noImmutablePtrs_rcDecAction? vb actE hact, hke], hst'⟩
  | .bind x r k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    cases r with
    | proj z key i =>
      unfold codeE at h
      dsimp only at h
      cases hhit : lookupLoadedField loaded z key i with
      | some fnm =>
        simp only [hhit, freshLocal, bind, StateT.bind, Except.bind, pure, StateT.pure] at h
        obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
        exact ⟨by simp [letE, varE, noImmutablePtrs_coerceRep, hke], hst'⟩
      | none =>
        simp only [hhit] at h
        cases hlu : vm.lookup z with
        | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
        | some vbz =>
          simp only [hlu] at h
          cases hce : cx.ctorEntry? key with
          | none =>
            simp only [hce, freshLocal, bind, StateT.bind, Except.bind, pure, StateT.pure] at h
            obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
            obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
              { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
            exact ⟨by simp [letE,
              noImmutablePtrs_coerceRep _ _ _ (noImmutablePtrs_projWithRep cx vbz key i), hke], hst'⟩
          | some pair =>
            rcases pair with ⟨idx, entry⟩
            simp only [hce] at h
            by_cases hhoist : (x != z && cx.F.known.natSucc != some key &&
                entry.arity > 0 && i < entry.arity &&
                (vbz.rep == .val || vbz.rep == .ptr (sizeClassOfArity entry.arity)) &&
                codeProjectsKeyBeforeMut z key k) = true
            · simp only [hhoist, ↓reduceIte, bind, StateT.bind, pure] at h
              obtain ⟨⟨fNames, st1⟩, hf, hrest1⟩ := Aiur.except_bind_ok.mp h
              have hst1 : LiftedOk st1 := fun func hfn => by
                rw [freshLocals_lifted _ _ _ _ hf] at hfn
                exact hok func hfn
              simp only [freshLocal, Except.bind] at hrest1
              obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp hrest1
              obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
                { st1 with nextLocal := st1.nextLocal + 1 } st'' ke hst1 hjok hk
              split at hdone <;>
              · simp only [StateT.pure] at hdone
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
                exact ⟨by simp [letE, varE, hke, noImmutablePtrs_coerceRep,
                  noImmutablePtrs_trapForRep], hst'⟩
            · simp only [hhoist, Bool.false_eq_true, ↓reduceIte, freshLocal, bind, StateT.bind,
                Except.bind, pure, StateT.pure] at h
              obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
              obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
                { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
              exact ⟨by simp [letE,
                noImmutablePtrs_coerceRep _ _ _ (noImmutablePtrs_projWithRep cx vbz key i), hke], hst'⟩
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
      dsimp only at h
      simp only [bind, StateT.bind, pure, StateT.pure] at h
      obtain ⟨⟨⟨srcRep, re⟩, stR⟩, hrL, hrest1⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨hr, hstR⟩ := hliftOk hrL
      subst stR
      obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp hrest2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
      obtain ⟨rfl, rfl⟩ := hfresh
      have hre := noImmutablePtrs_rhsE hr
      obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
        { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
      exact ⟨by simp [letE, noImmutablePtrs_coerceRep _ _ _ hre, hke], hst'⟩
  | .reset s x ctor fields uniq k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some vbx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hr : resetE cx vbx ctor fields uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept] at h
        cases hk : codeE cx fid retRep vm jenv ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] cn k st with
        | error err => simp [hk] at h
        | ok res =>
          rcases res with ⟨ke, st''⟩
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hre := noImmutablePtrs_resetE hr
          obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k vm jenv
            ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] cn st st'' ke hok hjok hk
          exact ⟨by simp [letE, hre, hke], hst'⟩
  | .reuse x s ctor args uniq k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hact : activeSlots.lookup s with
    | some scReset =>
      simp only [hact, bind, StateT.bind, Except.bind, pure, StateT.pure] at h
      cases hr : reuseE cx vm s scReset ctor args uniq with
      | error err => simp [hr, liftExcept] at h
      | ok pair =>
        rcases pair with ⟨srcRep, re⟩
        simp only [hr, liftExcept, freshLocal] at h
        obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        have hre := noImmutablePtrs_reuseE hr
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv
          (activeSlots.filter (·.1 != s)) [] (killCnVar x cn)
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
        exact ⟨by simp [letE, noImmutablePtrs_coerceRep _ _ _ hre, hke], hst'⟩
    | none =>
      simp [hact, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
  | .dropSlot s k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hact : (activeSlots.lookup s).isSome with
    | true =>
      simp only [hact, ↓reduceIte] at h
      exact codeE_invariants cx fid retRep k vm jenv
        (activeSlots.filter (·.1 != s)) loaded cn st st' e hok hjok h
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
  | .ensureUnique dst src k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some vbs =>
      simp only [hlu, freshLocal, bind, StateT.bind, Except.bind, pure] at h
      by_cases hsc : vbs.rep.isScalar = true
      · simp only [hsc, ↓reduceIte] at h
        obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots _ _
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
        exact ⟨by simp [letE, varE, noImmutablePtrs_coerceRep, hke], hst'⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        obtain ⟨hke, hst'⟩ := codeE_invariants cx fid retRep k _ jenv activeSlots [] _
          { st with nextLocal := st.nextLocal + 1 } st'' ke hok hjok hk
        have heu : noImmutablePtrs (match vbs.rep with
          | .ptr sc => (MutRep.ptr sc, MutExpr.call (rtEnsureUniqueNameOf sc) [varE vbs.name])
          | .arr => (.arr, .matchValue (varE vbs.name) [
              (pArrVal0, arrVal0E),
              (pArrValSome (.bind "_p"), .call rtEnsureUniqueAName [varE "_p"])
            ])
          | .val =>
            match vbs.singleC0 with
            | some sc => (.val, .matchValue (varE vbs.name) [
                (pValC0 (.bind "_t"), valC0E (varE "_t")),
                (pValPtrOf sc (.bind "_p"), valPtrOfE sc (.call (rtEnsureUniqueNameOf sc) [varE "_p"]))
              ])
            | none => (.val, .call rtEnsureUniqueName [varE vbs.name])
          | _ => (vbs.rep, varE vbs.name)).2 = true := by
          cases hrep : vbs.rep <;> simp [varE, arrVal0E, valC0E, valPtrOfE]
          cases vbs.singleC0 <;> simp
        exact ⟨by simp [letE, noImmutablePtrs_coerceRep _ _ _ heu, hke], hst'⟩
  | .jp j ps _captured isRec body k, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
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
      exact codeE_invariants cx fid retRep k vm (.dead j :: jenv) activeSlots loaded cn st st' e hok hjok' h
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte] at h
      set caps := neededCaps vm jenv ps j isRec body
      set capNames := caps.map Prod.fst
      have hjokF : JEnvOk (filterJenv jenv capNames) := hjok.of_filterJenv
      by_cases hinl : (!isRec && (uses == 1 || (uses ≤ 2 && !codeHasJp body) ||
          (uses ≤ 4 && isTinyLeafCode 6 body))) = true
      · simp only [hinl, ↓reduceIte, bind, StateT.bind] at h
        obtain ⟨⟨paramNames, st1⟩, hp, hrest1⟩ := Aiur.except_bind_ok.mp h
        have hst1 : LiftedOk st1 := by
          intro func hfn
          rw [freshLocals_lifted _ _ _ _ hp] at hfn
          exact hok func hfn
        obtain ⟨⟨bodyExpr, st2⟩, hb, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨hbody, hst2⟩ :=
          codeE_invariants cx fid retRep body _ _ [] [] _ st1 st2 bodyExpr hst1 hjokF hb
        set sizeLimit := if uses ≤ 2 && !codeHasJp body then 80 else 64
        by_cases hsmallBody : (uses == 1 || mutExprSize bodyExpr ≤ sizeLimit) = true
        · simp only [hsmallBody, ↓reduceIte] at hrest2
          have hjok' : JEnvOk
              (.inlined j caps (paramNames.zip (ps.map (cx.varRep fid))) bodyExpr :: jenv) := by
            intro ji hji
            rcases List.mem_cons.mp hji with rfl | hin
            · exact hbody
            · exact hjok ji hin
          exact codeE_invariants cx fid retRep k vm _ activeSlots loaded cn st2 st' e hst2 hjok' hrest2
        · simp only [hsmallBody, Bool.false_eq_true, ↓reduceIte] at hrest2
          dsimp only [freshJp, emitLifted, bind, StateT.bind, Except.bind] at hrest2
          have hst3 : LiftedOk { st2 with
              nextJp := st2.nextJp + 1
              lifted := st2.lifted ++ [{
                name := jpFunName fid st2.nextJp
                params := (caps ++ paramNames.zip (ps.map (cx.varRep fid))).map
                  fun (nm, r) => (nm, r.aiurTy)
                result := retRep.aiurTy
                body := bodyExpr
                isMutable := true }] } := by
            intro func hfn
            rw [List.mem_append, List.mem_singleton] at hfn
            rcases hfn with hin | rfl
            · exact hst2 func hin
            · exact ⟨rfl, hbody⟩
          have hjok' : JEnvOk
              (.lifted j (jpFunName fid st2.nextJp) caps (ps.map (cx.varRep fid)) :: jenv) := by
            intro ji hji
            rcases List.mem_cons.mp hji with rfl | hin
            · trivial
            · exact hjok ji hin
          exact codeE_invariants cx fid retRep k vm _ activeSlots loaded cn _ st' e hst3 hjok' hrest2
      · simp only [hinl, Bool.false_eq_true, ↓reduceIte, freshJp, bind, StateT.bind, Except.bind] at h
        obtain ⟨⟨paramNames, st1⟩, hp, hrest1⟩ := Aiur.except_bind_ok.mp h
        have hst1 : LiftedOk st1 := by
          intro func hfn
          rw [freshLocals_lifted _ _ _ _ hp] at hfn
          exact hok func hfn
        have hjokL : JEnvOk
            (.lifted j (jpFunName fid st.nextJp) caps (ps.map (cx.varRep fid)) :: jenv) := by
          intro ji hji
          rcases List.mem_cons.mp hji with rfl | hin
          · trivial
          · exact hjok ji hin
        have hjokBody : JEnvOk
            (if isRec then .lifted j (jpFunName fid st.nextJp) caps (ps.map (cx.varRep fid)) ::
                filterJenv jenv capNames
             else filterJenv jenv capNames) := by
          cases isRec
          · exact hjokF
          · intro ji hji
            rcases List.mem_cons.mp hji with rfl | hin
            · trivial
            · exact hjokF ji hin
        obtain ⟨⟨bodyExpr, st2⟩, hb, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨hbody, hst2⟩ :=
          codeE_invariants cx fid retRep body _ _ [] [] _ st1 st2 bodyExpr hst1 hjokBody hb
        simp only [emitLifted] at hrest2
        have hst3 : LiftedOk { st2 with lifted := st2.lifted ++ [{
            name := jpFunName fid st.nextJp
            params := (caps ++ paramNames.zip (ps.map (cx.varRep fid))).map
              fun (nm, r) => (nm, r.aiurTy)
            result := retRep.aiurTy
            body := bodyExpr
            isMutable := true }] } := by
          intro func hfn
          rw [List.mem_append, List.mem_singleton] at hfn
          rcases hfn with hin | rfl
          · exact hst2 func hin
          · exact ⟨rfl, hbody⟩
        exact codeE_invariants cx fid retRep k vm _ activeSlots loaded cn _ st' e hst3 hjokL hrest2
  | .jmp j as, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hj : jenv.find? (·.id == j) with
    | none => simp [hj, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some ji =>
      simp only [hj] at h
      have hjiMem : ji ∈ jenv := List.mem_of_find?_eq_some hj
      cases ji with
      | dead _ => simp [liftExcept, throw, throwThe, MonadExceptOf.throw] at h
      | inlined _ _ params bodyExpr =>
        have hbody : noImmutablePtrs bodyExpr = true := hjok _ hjiMem
        dsimp only at h
        by_cases hlen : (as.length == params.length) = true
        · simp only [hlen, ↓reduceIte, bind, StateT.bind, Except.bind,
            pure, StateT.pure, Except.pure] at h
          cases ha : argsCoerced vm (params.map Prod.snd) as with
          | error err => simp [ha, liftExcept] at h
          | ok argEs =>
            simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨noImmutablePtrs_bindLets (params.map Prod.fst) argEs bodyExpr
              (noImmutablePtrs_argsCoerced ha) hbody, hok⟩
        · simp [hlen, liftExcept, throw, throwThe, MonadExceptOf.throw,
            bind, StateT.bind, Except.bind] at h
      | lifted _ fnName caps paramReps =>
        dsimp only at h
        by_cases hlen : (as.length == paramReps.length) = true
        · simp only [hlen, ↓reduceIte, bind, StateT.bind, Except.bind,
            pure, StateT.pure, Except.pure] at h
          cases ha : argsCoerced vm paramReps as with
          | error err => simp [ha, liftExcept] at h
          | ok argEs =>
            simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have harg := noImmutablePtrs_argsCoerced ha
            refine ⟨?_, hok⟩
            simp only [noImmutablePtrs_call]
            intro x hx
            rw [List.mem_append] at hx
            rcases hx with hcap | hin
            · rw [List.mem_map] at hcap
              obtain ⟨p, _, rfl⟩ := hcap
              simp [varE]
            · exact harg x hin
        · simp [hlen, liftExcept, throw, throwThe, MonadExceptOf.throw,
            bind, StateT.bind, Except.bind] at h
  | .case x alts d, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, hjok, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some vbx =>
      simp only [hlu, bind] at h
      have hcase : ∀ (r : MutRep) (arAct : LowerM (List (Nat × List String))),
          (∀ names st0, arAct st = .ok (names, st0) → LiftedOk st0) →
          (StateT.bind arAct fun arityNames =>
            StateT.bind (altsE cx fid retRep vm jenv activeSlots loaded cn x r arityNames alts) fun altExprs =>
              StateT.bind (optE cx fid retRep vm jenv activeSlots loaded cn d) fun dExpr =>
                pure (caseE cx vbx retRep arityNames altExprs dExpr)) st = .ok (e, st') →
          noImmutablePtrs e = true ∧ LiftedOk st' := by
        intro r arAct harOk hrun
        simp only [StateT.bind] at hrun
        obtain ⟨⟨arityNames, st0⟩, har, hrest0⟩ := Aiur.except_bind_ok.mp hrun
        have hst0 := harOk arityNames st0 har
        obtain ⟨⟨altEs, st1⟩, halts, hrest1⟩ := Aiur.except_bind_ok.mp hrest0
        obtain ⟨⟨dE, st2⟩, hd, hdone⟩ := Aiur.except_bind_ok.mp hrest1
        simp only [pure, StateT.pure] at hdone
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        obtain ⟨haltOk, hst1⟩ :=
          altsE_invariants cx fid retRep alts vm jenv activeSlots loaded cn x r arityNames
            st0 st1 altEs hst0 hjok halts
        obtain ⟨hdOk, hst2⟩ :=
          optE_invariants cx fid retRep d vm jenv activeSlots loaded cn st1 st2 dE hst1 hjok hd
        exact ⟨noImmutablePtrs_caseE cx vbx retRep arityNames altEs dE haltOk hdOk, hst2⟩
      cases hrep : vbx.rep <;> simp only [hrep] at h
      all_goals
        apply hcase _ _ _ h
        intro names st0 har
      all_goals first
        | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at har
           obtain ⟨_, rfl⟩ := har; exact hok)
        | (intro func hfn; rw [allocArityLocals_lifted _ _ _ _ har] at hfn; exact hok func hfn)
  | .ret a, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, _, h => by
    unfold codeE at h
    cases ha : argCoerced vm retRep a with
    | error err => simp [ha, liftExcept] at h
    | ok ae =>
      simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨noImmutablePtrs_argCoerced ha, hok⟩
  | .tcall g as, vm, jenv, activeSlots, loaded, cn, st, st', e, hok, _, h => by
    unfold codeE at h
    cases hf : cx.F.fun? g with
    | none => simp [hf, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hf] at h
      split at h
      · simp only [bind, pure] at h
        split at h
        · cases ha : argsCoerced vm (cx.funParamReps g fd.params.length) as with
          | error err => simp [ha, liftExcept, bind, StateT.bind, Except.bind] at h
          | ok argEs =>
            simp only [ha, liftExcept, bind, pure, StateT.bind, StateT.pure,
              Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have harg := noImmutablePtrs_argsCoerced ha
            refine ⟨noImmutablePtrs_coerceRep _ _ _ ?_, hok⟩
            simp only [noImmutablePtrs_call]
            exact harg
        · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .trap, _, _, _, _, _, st, st', e, hok, _, h => by
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨noImmutablePtrs_trapForRep _ _, hok⟩

private theorem altsE_invariants (cx : Cx) (fid : FunId) (retRep : MutRep) :
    ∀ (alts : List IxCC.Own.Plain.Alt) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap)
      (scrutVar : Var) (scrutRep : MutRep) (arityNames : List (Nat × List String))
      (st st' : LowerState) (res : List (CtorKey × MutExpr Nat)),
      LiftedOk st →
      JEnvOk jenv →
      altsE cx fid retRep vm jenv activeSlots loaded cn scrutVar scrutRep arityNames alts st = .ok (res, st') →
      (∀ p ∈ res, noImmutablePtrs p.2 = true) ∧ LiftedOk st'
  | [], _, _, _, _, _, _, _, _, st, st', res, hok, _, h => by
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, hok⟩
  | .mk k b :: rest, vm, jenv, activeSlots, loaded, cn, scrutVar, scrutRep, arityNames, st, st', res, hok, hjok, h => by
    unfold altsE at h
    simp only [bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨be, st1⟩, hb, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨⟨re, st2⟩, hr, hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    obtain ⟨hbe, hst1⟩ := codeE_invariants cx fid retRep b vm jenv activeSlots _ cn st st1 be hok hjok hb
    obtain ⟨hre, hst2⟩ :=
      altsE_invariants cx fid retRep rest vm jenv activeSlots loaded cn scrutVar scrutRep arityNames
        st1 st2 re hst1 hjok hr
    refine ⟨?_, hst2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hin
    · exact hbe
    · exact hre p hin

private theorem optE_invariants (cx : Cx) (fid : FunId) (retRep : MutRep) :
    ∀ (d : Option IxCC.Own.Plain.Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap) (cn : ConstNatMap)
      (st st' : LowerState) (res : Option (MutExpr Nat)),
      LiftedOk st →
      JEnvOk jenv →
      optE cx fid retRep vm jenv activeSlots loaded cn d st = .ok (res, st') →
      (∀ e, res = some e → noImmutablePtrs e = true) ∧ LiftedOk st'
  | none, _, _, _, _, _, st, st', res, hok, _, h => by
    simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ he => by cases he), hok⟩
  | some c, vm, jenv, activeSlots, loaded, cn, st, st', res, hok, hjok, h => by
    unfold optE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : codeE cx fid retRep vm jenv activeSlots loaded cn c st with
    | error err => simp [hc] at h
    | ok cres =>
      rcases cres with ⟨ce, st1⟩
      simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hce, hst1⟩ := codeE_invariants cx fid retRep c vm jenv activeSlots loaded cn st st1 ce hok hjok hc
      exact ⟨(fun _ he => by cases he; exact hce), hst1⟩

end

theorem funE_invariants {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
    {body : IxCC.Own.Plain.Code} {fns : List (MutFunction Nat)}
    (h : funE cx fid fd body = .ok fns) :
    ∀ func ∈ fns, func.isMutable = true ∧ noImmutablePtrs func.body = true := by
  unfold funE at h
  simp only [StateT.run, bind, StateT.bind] at h
  obtain ⟨⟨⟨paramNames, bodyExpr⟩, st2⟩, hrun, hdone⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨⟨paramNames', st1⟩, hp, hrest⟩ := Aiur.except_bind_ok.mp hrun
  obtain ⟨⟨bodyExpr', st2'⟩, hb, hpair⟩ := Aiur.except_bind_ok.mp hrest
  simp only [pure, StateT.pure] at hpair
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hpair)
  obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
  subst h1a h1b h2
  obtain rfl := Aiur.except_pure_ok.mp hdone
  have hst1 : LiftedOk st1 := by
    intro func hfn
    rw [freshLocals_lifted _ _ _ _ hp] at hfn
    simp at hfn
  have hj0 : JEnvOk [] := fun _ h => by cases h
  obtain ⟨hbody, hst2⟩ :=
    codeE_invariants cx fid (cx.funRetRep fid) body _ [] [] [] [] st1 st2' bodyExpr' hst1 hj0 hb
  intro func hfn
  rcases List.mem_cons.mp hfn with rfl | hin
  · exact ⟨rfl, hbody⟩
  · exact hst2 func hin

theorem funE_noImmutablePtrs {cx : Cx} {fid : FunId} {fd : IxCC.Fir.Fun}
    {body : IxCC.Own.Plain.Code} {fns : List (MutFunction Nat)}
    (h : funE cx fid fd body = .ok fns) :
    ∀ func ∈ fns, noImmutablePtrs func.body = true :=
  fun func hfn => (funE_invariants h func hfn).2

private theorem noImmutablePtrs_entryWrapArgs (js : List (Nat × MutRep)) (body : MutExpr Nat)
    (hb : noImmutablePtrs body = true) :
    noImmutablePtrs (entryWrapArgs js body) = true := by
  induction js with
  | nil => exact hb
  | cons p rest ih =>
    rcases p with ⟨j, r⟩
    cases r <;> simp [entryWrapArgs, seqE, letE, valNE, varE, ih, noImmutablePtrs_trapFieldE]

private theorem entryE_invariants {cx : Cx} {i : Nat} {exp : FunId}
    {func : MutFunction Nat} (h : entryE cx i exp = .ok func) :
    func.isMutable = true ∧ noImmutablePtrs func.body = true := by
  unfold entryE at h
  cases hf : cx.F.fun? exp with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some fd =>
    simp only [hf] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      apply noImmutablePtrs_entryWrapArgs
      cases cx.funRetRep exp <;>
        simp [seqE, varE, noImmutablePtrs_trapFieldE]
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem lowerOwnPlainWithCert_inv {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup ∧
    P.source.ctors.length < rcLimit ∧
    ∃ fnGroups entries,
      P.source.funList.mapM (fun (f, fd) => do
        let some body := P.bodies.get? f | throw s!"missing Own.Plain body for function {f}"
        funE { F := P.source, cert } f fd body) = .ok fnGroups ∧
      ((List.range P.source.exports.length).zip P.source.exports).mapM
        (fun (i, exp) => entryE { F := P.source, cert } i exp) = .ok entries ∧
      prog = demotePureMutFns {
        functions := entries ++ fnGroups.flatten ++
          runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source, cert }) ++ primFns
        enums := repEnums P.source.ctors
        tables := primTables
        maps := primMaps
        noMemoize := true
      } := by
  unfold lowerOwnPlainWithCert at h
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

theorem lowerOwnPlainWithCert_ctors_no_arr {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    ∀ e ∈ P.source.ctors, e.key ≠ .arr := by
  unfold lowerOwnPlainWithCert at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · intro e he
      have := List.all_eq_true.mp hnoArr e he
      simpa using this
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem lowerOwnPlain_ctors_no_arr {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    ∀ e ∈ P.source.ctors, e.key ≠ .arr :=
  lowerOwnPlainWithCert_ctors_no_arr h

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

theorem lowerOwnPlainWithCert_ctors_nodup {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup :=
  (lowerOwnPlainWithCert_inv h).1

theorem lowerOwnPlain_ctors_nodup {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    (P.source.ctors.map (·.key)).Nodup :=
  lowerOwnPlainWithCert_ctors_nodup h

theorem lowerOwnPlainWithCert_ctors_lt_rcLimit {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < rcLimit :=
  (lowerOwnPlainWithCert_inv h).2.1

theorem lowerOwnPlain_ctors_lt_rcLimit {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < rcLimit :=
  lowerOwnPlainWithCert_ctors_lt_rcLimit h

theorem lowerOwnPlain_ctors_lt_natLimit {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    P.source.ctors.length < natLimit :=
  lt_trans (lowerOwnPlain_ctors_lt_rcLimit h) (by decide : rcLimit < natLimit)

theorem lowerOwnPlainWithCert_noMemoize {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    prog.noMemoize = true := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlainWithCert_inv h
  rfl

theorem lowerOwnPlain_noMemoize {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.noMemoize = true :=
  lowerOwnPlainWithCert_noMemoize h

theorem lowerOwnPlainWithCert_enums {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog) :
    prog.enums = repEnums P.source.ctors := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlainWithCert_inv h
  rfl

theorem lowerOwnPlain_enums {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.enums = repEnums P.source.ctors :=
  lowerOwnPlainWithCert_enums h

theorem lowerOwnPlainWithCert_noImmutablePtrs {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert primFns primTables primMaps = .ok prog)
    (hprims : ∀ p ∈ primFns, noImmutablePtrs p.body = true) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true := by
  obtain ⟨_, _, fnGroups, entries, hgroups, hentries, rfl⟩ := lowerOwnPlainWithCert_inv h
  apply demotePureMutFns_noImmutablePtrs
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
  · exact runtimeFunctions_noImmutablePtrs P.source.ctors
      (Cx.listIndices { F := P.source, cert }) func hrt
  · exact hprims func hprim

theorem lowerOwnPlain_noImmutablePtrs {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog)
    (hprims : ∀ p ∈ primFns, noImmutablePtrs p.body = true) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlainWithCert_noImmutablePtrs h hprims

theorem lowerOwnPlain_enums_valid {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    checkMutDeclarations prog.enums = .ok () := by
  rw [lowerOwnPlain_enums h]
  exact repEnums_valid P.source.ctors

theorem lowerOwnPlain_default_noImmutablePtrs {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlain_noImmutablePtrs h defaultPrimFns_noImmutablePtrs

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

theorem lowerOwnPlainWithCert_hasPrims {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    PrimSpec.HasPrims (prog.toField F) := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowerOwnPlainWithCert_inv h
  refine PrimSpec.HasPrims.of_typecheck htc ?_ ?_ ?_
  · intro t ht
    simp only [MutProgram.toField, MutProgram.map, demotePureMutFns_tables, defaultPrimTables]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  · intro m hm
    exact hm
  · intro func hfunc
    simp only [MutProgram.toField, MutProgram.map]
    refine List.mem_map.mpr ⟨func, ?_, rfl⟩
    exact demotePureMutFns_preserves_pure (by simp [defaultPrimFns, hfunc])
      (PrimSpec.primFunctions_allPure func hfunc)

theorem lowerOwnPlain_hasPrims {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    PrimSpec.HasPrims (prog.toField F) :=
  lowerOwnPlainWithCert_hasPrims h htc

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

/-- Fast typechecker skipping redundant `checkTables` re-verification on `PrimSpec.primTables`. -/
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

/-! ## End-to-End Concrete Smoke Tests (`#4` Typed Unboxed + `#3` RC/Word/Pure-Fn + Full Suite) -/

namespace SmokeTest

open IxCC.Fir

private def gfNatDec : Aiur.Mutable.MutNatDecoder PrimSpec.GF where
  toNat x := some (ZMod.val x)
  sound x n h := by
    simp only [Option.some.injEq] at h
    subst h
    exact (ZMod.natCast_zmod_val x).symm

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

private def fnMain : Fun :=
  { key := .const 3 []
    params := [(0, .tobj)]
    vars := 4
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.tcall 2 [.var 2])) }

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

private def smokeNat64AndWords : Except String Nat := do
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
  return (rA + rB, noLiftedJps)

#guard smokeSizeClassesDceAndJpInline == .ok (43, true)

private def smokeExactJpCapture : Except String (Nat × Nat × Nat) := do
  -- `isRec := true` forces lifting of `j0_0` even after `#4` shrinks its unboxed `u64` body
  -- below the non-recursive inline threshold, verifying exact capture (`[x0, x6]`, length 2,
  -- excluding the 5 dead outer locals `x1..x5`).
  let firBody : IxCC.Fir.Code :=
    .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
    .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
    .bind 3 (.prim .natAdd [.var 0, .lit (.nat 3)]) <|
    .bind 4 (.prim .natAdd [.var 0, .lit (.nat 4)]) <|
    .bind 5 (.prim .natAdd [.var 0, .lit (.nat 5)]) <|
    .jp 0 [6] true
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
  if jpFn.isMutable then
    throw "expected pure lifted join point j0_0 to be demoted to isMutable := false"
  let r10 ← match smokeRun prog (entryName 0) [.field (10 : PrimSpec.GF)] 12000 with
    | .error e => throw s!"eval(10): {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"eval(10) non-field: {repr other}"
  let r0 ← match smokeRun prog (entryName 0) [.field (0 : PrimSpec.GF)] 12000 with
    | .error e => throw s!"eval(0): {e}"
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"eval(0) non-field: {repr other}"
  return (r10, r0, jpFn.params.length)

#guard smokeExactJpCapture == .ok (74, 0, 2)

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

private def smokeHoistFourProjWithInc : Except String (Nat × Nat) := do
  let ctorsQ : List IxCC.Lam.CtorInfo :=
    smokeCtors ++ [{ key := kQuad, tag := 0, arity := 4 }]
  let cQuad : CtorInfo :=
    { key := kQuad, tag := 0, nobj := 4, fieldKinds := List.replicate 4 .shared }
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

#guard smokeHoistFourProjWithInc == .ok (1, 46)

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
  return (reads, res4, res7)

#guard smokeCaseTwoProjAndArityGroup == .ok (1, 27, 45)

private def smokeSameClassReuseNoFreePush : Except String (Nat × Nat) := do
  let (_, prog) ← compileFirToMutable smokeFir
  let some f1 := prog.functions.find? (·.name == "f1")
    | throw "missing f1 (fnIncList)"
  let freeListCalls :=
    countCallsTo "rt_free_push_s" f1.body +
    countCallsTo "rt_free_push_m" f1.body +
    countCallsTo "rt_free_push_l" f1.body +
    countCallsTo "rt_alloc_cell_s" f1.body +
    countCallsTo "rt_drop_slot" f1.body
  let reads := countReads f1.body
  return (freeListCalls, reads)

#guard smokeSameClassReuseNoFreePush == .ok (0, 2)

/-- New smoke test verifying `#4` Typed Unboxed Lowering + `#3` RC Elision + Direct Class/Arr RC
+ `ArrVal` + Constant-Shift/Mask Fast Paths + `demotePureMutFns`:
1. `f0` (pure arithmetic + constant shifts `>>> 50/49/48/32`, `<<< 32/48`, masks `&&& 1/3/0xFF/0xFFFF/0xFFFF_FFFC`)
   has unboxed `u64` param/return, ZERO `rt_rc_*` calls, ZERO `p_u64_shr_wrap`/`p_u64_shl_wrap`/`p_land32` calls,
   uses `p_divmod2_u16`/`p_divmod4_u16`/`p_divmod4_u32`/`p_split16`, and is demoted to `isMutable == false`!
2. `f1` takes a single-class `.ptr .small` struct `Pair`, calls direct `rt_rc_dec_s` (0 `rt_rc_dec`
   dispatcher calls!), returns an unboxed `.enum` (`Field`), and stays `isMutable == true`!
3. `f2` takes an unboxed `ArrVal` (width 2!), calls `rt_arr_size` + `rt_arr_get_u32` + direct `rt_rc_dec_a`
   (0 `rt_rc_dec` dispatcher calls!), and stays `isMutable == true`!
4. `smokeFir`'s `f1` (`fnIncList` on `c0+single` `List`) emits 0 `rt_rc_dec` / `rt_rc_inc` dispatcher calls! -/
private def smokeTypedUnboxedAndPureDemote : Except String (Nat × List Bool) := do
  let kPair : CtorKey := .src 10
  let ctorsT : List IxCC.Lam.CtorInfo := smokeCtors ++ [{ key := kPair, tag := 0, arity := 2 }]
  let cPair : CtorInfo := { key := kPair, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
  -- f0(x): pure word-ops function with let-bound constants exercising ConstNatMap + demotePureMutFns
  --   x = 0x000C_0000_0000_0007 (= (3 << 50) + 7):
  --   s50 = (x >>> 50) = 3; s49 = (x >>> 49) = 6; s48 = (x >>> 48) = 12
  --   s32 = ((x >>> 32) >>> 16) = 12  (via >>> 32 then >>> 16 -> 0 wrap shifts!)
  --   lo32 = UInt64.toUInt32 x = 7; m1 = lo32 &&& 1 = 1; m3 = lo32 &&& 3 = 3; c2 = lo32 &&& 0xFFFF_FFFC = 4
  --   m8 = lo32 &&& 0xFF = 7; m16 = lo32 &&& 0xFFFF = 7
  --   shl32 = ((lo32.toUInt64) <<< 32) >>> 32 = 7
  --   shl48 = ((lo32.toUInt64) <<< 48) >>> 48 = 7
  --   sum = 3 + 6 + 12 + 12 + 1 + 3 + 4 + 7 + 7 + 7 + 7 = 69
  let fnPureWords : Fun :=
    { key := .const 0 []
      params := [(0, .tobj)]
      vars := 30
      body :=
        .bind 1 (.prim (.word .w64 .ofNat) [.var 0]) <|
        .bind 2 (.arg (.lit (.nat 50))) <|
        .bind 3 (.prim (.word .w64 .shiftRight) [.var 1, .var 2]) <|
        .bind 4 (.prim (.word .w64 .shiftRight) [.var 1, .lit (.nat 49)]) <|
        .bind 5 (.prim (.word .w64 .shiftRight) [.var 1, .lit (.nat 48)]) <|
        .bind 6 (.prim (.word .w64 (.convert .w32)) [.var 1]) <|
        .bind 7 (.prim (.word .w32 .land) [.var 6, .lit (.nat 3)]) <|
        .bind 8 (.prim (.word .w32 .land) [.var 6, .lit (.nat 0xFFFF_FFFC)]) <|
        .bind 9 (.prim (.word .w32 (.convert .w64)) [.var 6]) <|
        .bind 10 (.prim (.word .w64 .shiftLeft) [.var 9, .lit (.nat 48)]) <|
        .bind 11 (.prim (.word .w64 .shiftRight) [.var 10, .lit (.nat 48)]) <|
        .bind 17 (.prim (.word .w64 .shiftRight) [.var 1, .lit (.nat 32)]) <|
        .bind 18 (.prim (.word .w64 (.convert .w32)) [.var 17]) <|
        .bind 19 (.prim (.word .w32 .shiftRight) [.var 18, .lit (.nat 16)]) <|
        .bind 20 (.prim (.word .w32 .land) [.var 6, .lit (.nat 1)]) <|
        .bind 21 (.prim (.word .w32 .land) [.var 6, .lit (.nat 0xFF)]) <|
        .bind 22 (.prim (.word .w32 .land) [.var 6, .lit (.nat 0xFFFF)]) <|
        .bind 23 (.prim (.word .w64 .shiftLeft) [.var 9, .lit (.nat 32)]) <|
        .bind 24 (.prim (.word .w64 .shiftRight) [.var 23, .lit (.nat 32)]) <|
        .bind 12 (.prim .natAdd [.var 3, .var 4]) <|
        .bind 13 (.prim .natAdd [.var 12, .var 5]) <|
        .bind 14 (.prim .natAdd [.var 13, .var 7]) <|
        .bind 15 (.prim .natAdd [.var 14, .var 8]) <|
        .bind 16 (.prim .natAdd [.var 15, .var 11]) <|
        .bind 25 (.prim .natAdd [.var 16, .var 19]) <|
        .bind 26 (.prim .natAdd [.var 25, .var 20]) <|
        .bind 27 (.prim .natAdd [.var 26, .var 21]) <|
        .bind 28 (.prim .natAdd [.var 27, .var 22]) <|
        .bind 29 (.prim .natAdd [.var 28, .var 24]) <|
        .ret (.var 29) }
  -- f1(p : Pair) -> Bool: inspects single-class Pair (unboxed &mut CellS!) and returns Bool (.enum -> Field!)
  let fnPairEq : Fun :=
    { key := .const 1 []
      params := [(0, .tobj)]
      vars := 5
      body :=
        .bind 1 (.proj 0 kPair 0) <|
        .bind 2 (.proj 0 kPair 1) <|
        .bind 3 (.prim .natBeq [.var 1, .var 2]) <|
        .ret (.var 3) }
  -- f2(a : Arr) -> Nat: unboxed ArrVal param, calls rt_arr_size + rt_arr_get_u32 + direct rt_rc_dec_a
  let fnArrSum0 : Fun :=
    { key := .const 2 []
      params := [(0, .tobj)]
      vars := 5
      body :=
        .bind 1 (.prim (.arr .size) [.var 0]) <|
        .bind 2 (.prim (.arr .get) [.var 0, .lit (.nat 0)]) <|
        .bind 3 (.prim .natAdd [.var 1, .var 2]) <|
        .ret (.var 3) }
  -- f3(x): calls f0(x), builds Pair(x, x) & calls f1, builds 1-elem Array & calls f2
  let fnTop : Fun :=
    { key := .const 3 []
      params := [(0, .tobj)]
      vars := 12
      body :=
        .bind 1 (.call 0 [.var 0]) <|
        .bind 2 (.ctor cPair [.var 1, .var 1]) <|
        .bind 3 (.call 1 [.var 2]) <|
        .bind 4 (.prim (.arr .empty) [.lit (.nat 0)]) <|
        .bind 5 (.prim (.arr .push) [.var 4, .var 1]) <|
        .bind 6 (.call 2 [.var 5]) <|
        .case 3 [
          .mk kBoolTrue (.bind 7 (.prim .natAdd [.var 1, .var 6]) (.ret (.var 7))),
          .mk kBoolFalse (.ret (.lit (.nat 0)))
        ] none }
  let fir : Program :=
    { funs := IxCC.Src.NatMap.ofList [(0, fnPureWords), (1, fnPairEq), (2, fnArrSum0), (3, fnTop)]
      size := 4, exports := [3], ctors := ctorsT, known := smokeKnown }
  let (_, prog) ← compileFirToMutable fir
  match typecheckWithoutTables prog with
  | .error e => throw s!"typecheck failed: {e}"
  | .ok () => pure ()
  let some f0 := prog.functions.find? (·.name == "f0") | throw "missing f0"
  let some f1 := prog.functions.find? (·.name == "f1") | throw "missing f1"
  let some f2 := prog.functions.find? (·.name == "f2") | throw "missing f2"
  let some f3 := prog.functions.find? (·.name == "f3") | throw "missing f3"
  let f0Pure := f0.isMutable == false &&
    countCallsTo "p_u64_shr_wrap" f0.body == 0 &&
    countCallsTo "p_u64_shl_wrap" f0.body == 0 &&
    countCallsTo "p_land32" f0.body == 0 &&
    countCallsTo "p_divmod2_u16" f0.body ≥ 1 &&
    countCallsTo "p_divmod4_u16" f0.body ≥ 1 &&
    countCallsTo "p_divmod4_u32" f0.body ≥ 1 &&
    countCallsTo "rt_rc_inc" f0.body == 0 &&
    countCallsTo "rt_rc_dec" f0.body == 0 &&
    f0.params.map Prod.snd != [valTy]
  let f1UnboxedPtrAndEnum :=
    f1.isMutable == true &&
    f1.params.map Prod.snd == [mutCellSTy] &&
    f1.result == .field &&
    countCallsTo rtRcDecName f1.body == 0
  let f2UnboxedArr :=
    f2.isMutable == true &&
    f2.params.map Prod.snd == [arrValTy] &&
    countCallsTo rtArrSizeName f2.body ≥ 1 &&
    countCallsTo rtArrGetU32Name f2.body ≥ 1 &&
    countCallsTo rtRcDecName f2.body == 0
  let f3DirectRc :=
    f3.isMutable == true &&
    countCallsTo rtRcDecSName f3.body ≥ 1 &&
    countCallsTo rtRcDecAName f3.body ≥ 1 &&
    countCallsTo rtRcDecName f3.body == 0
  let (_, listProg) ← compileFirToMutable smokeFir
  let some listInc := listProg.functions.find? (·.name == "f1") | throw "missing list f1"
  let c0SingleDirectRc :=
    countCallsTo rtRcDecSName listInc.body ≥ 1 &&
    countCallsTo rtRcDecName listInc.body == 0
  let inp : Nat := 3 * (2 ^ 50) + 7
  let res ← match smokeRun prog (entryName 0) [.field (inp : PrimSpec.GF)] 30000 with
    | .error e => throw e
    | .ok (.field v) => pure (ZMod.val v)
    | .ok other => throw s!"non-field: {repr other}"
  return (res, [f0Pure, f1UnboxedPtrAndEnum, f2UnboxedArr, f3DirectRc, c0SingleDirectRc, prog.noMemoize])

-- 69 + (1 + 69) = 139; f0 demoted pure with 0 wrap-shift/land32/RC calls; f1 unboxed (&mut CellS) -> Field;
-- f2 unboxed ArrVal + rt_arr_size + rt_arr_get_u32; f3 direct rt_rc_dec_s + rt_rc_dec_a; c0+single List direct rt_rc_dec_s
#guard smokeTypedUnboxedAndPureDemote == .ok (139, [true, true, true, true, true, true])

end SmokeTest

end IxCCAiur.Mutable
