import IxCCAiur.Mutable.Rep
import IxCCAiur.Mutable.PrimSpec

set_option autoImplicit false

/-! # Typed Unboxed Full-RC Leaking Perceus/FBIP Runtime & Dedicated `ArrCell` Arrays (`IxCCAiur.Mutable.Runtime`)

Emits the Mutable Aiur runtime functions for the typed unboxed Full-RC leaking (`rc ≥ 1`,
zero free lists) size-class + dedicated 4-col `ArrCell` heap layout (`Rep.lean`):
- Split size-class & array exact reference counting (`rt_rc_inc_{s,m,l,a}` + dispatcher
  `rt_rc_inc`, leaking `rt_rc_dec_{s,m,l,a}` + dispatcher `rt_rc_dec`) and typed uniqueness
  cloning (`rt_ensure_unique_{s,m,l}` returning `&mut Cell<sc>`, `rt_ensure_unique_a` returning
  `ArrVal`, + dispatcher `rt_ensure_unique`) using inline `.alloc` with zero free-list threading;
- Dynamic `MutSlice<Val>` array loop helpers (`rt_arr_dec_range`, `rt_arr_copy_move`,
  `rt_arr_copy_inc`, `rt_list_len`, `rt_list_fill_inc`, `rt_arr_to_list_loop`) and 12 typed
  `ArrVal` / `ArrCell` entry helpers (`rt_arr_replicate`, `rt_arr_size`, `rt_arr_get_u32`,
  `rt_arr_get`, `rt_arr_set`, `rt_arr_push`, `rt_arr_pop`, `rt_arr_append`, `rt_arr_extract`,
  `rt_arr_copy_slice`, `rt_arr_of_list`, `rt_arr_to_list`; `rt_arr_empty` is inlined directly as
  `ArrVal::Arr0` in `Lower.lean`);
- Pure recursive 64-bit `Nat` primitives (`p_gcd`, `p_pow`, `isMutable := false`), extending
  the 52 certified pure primitives in `IxCCAiur.Mutable.PrimSpec` under global
  `MutProgram.noMemoize := true`.

Zero immutable heap operations (`.store`/`.load`) appear anywhere in `runtimeFunctions` or
`defaultPrimFns`.
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable

/-! ## Expression and Pattern Builders -/

def litE (n : Nat) : MutExpr Nat := .literal n
def varE (x : String) : MutExpr Nat := .var x
def unitE : MutExpr Nat := .tuple []
def letE (x : String) (v b : MutExpr Nat) : MutExpr Nat := .letValue (.bind x) v b
def seqE (v b : MutExpr Nat) : MutExpr Nat := .letValue .wildcard v b
def addE (l r : MutExpr Nat) : MutExpr Nat := .binary .add l r
def subE (l r : MutExpr Nat) : MutExpr Nat := .binary .sub l r
def mulE (l r : MutExpr Nat) : MutExpr Nat := .binary .mul l r
def divE (l r : MutExpr Nat) : MutExpr Nat := .binary .div l r

/-- Unified reset slot `OptCell::None`. -/
def optNoneE : MutExpr Nat := .construct optCellEnumName "None" []

/-- Unified reset slot `OptCell::SomeS/SomeM/SomeL(p)`. -/
def optSomeSlotOfE (sc : SizeClass) (p : MutExpr Nat) : MutExpr Nat :=
  .construct optCellEnumName (optSomeCtorOf sc) [p]

def optSomeSE_slot (p : MutExpr Nat) : MutExpr Nat := optSomeSlotOfE .small p
def optSomeME_slot (p : MutExpr Nat) : MutExpr Nat := optSomeSlotOfE .medium p
def optSomeLE_slot (p : MutExpr Nat) : MutExpr Nat := optSomeSlotOfE .large p

def valNE (lo hi : MutExpr Nat) : MutExpr Nat := .construct valEnumName "N" [lo, hi]
def litU64E (n : Nat) : MutExpr Nat := valNE (litE (n % limbLimit)) (litE (n / limbLimit))
def valEE : MutExpr Nat := .construct valEnumName "E" []
def valC0E (tag : MutExpr Nat) : MutExpr Nat := .construct valEnumName "C0" [tag]
def valArr0E : MutExpr Nat := .construct valEnumName "Arr0" []
def valPAE (p : MutExpr Nat) : MutExpr Nat := .construct valEnumName "PA" [p]

/-- Size-class tagged heap pointer `Val::PS/PM/PL(p)`. -/
def valPtrOfE (sc : SizeClass) (p : MutExpr Nat) : MutExpr Nat :=
  .construct valEnumName (valPtrCtorOf sc) [p]

def valPSE (p : MutExpr Nat) : MutExpr Nat := valPtrOfE .small p
def valPME (p : MutExpr Nat) : MutExpr Nat := valPtrOfE .medium p
def valPLE (p : MutExpr Nat) : MutExpr Nat := valPtrOfE .large p

/-- Dedicated 4-col live array header `ArrCell::Live(rc, len, data)` (0 tag cols; exact `rc ≥ 1`). -/
def arrCellLiveE (rc len data : MutExpr Nat) : MutExpr Nat :=
  .construct arrCellEnumName "Live" [rc, len, data]

/-- Unboxed empty dynamic array `ArrVal::Arr0`. -/
def arrVal0E : MutExpr Nat := .construct arrValEnumName "Arr0" []

/-- Unboxed non-empty dynamic array `ArrVal::Some(p)`. -/
def arrValSomeE (p : MutExpr Nat) : MutExpr Nat := .construct arrValEnumName "Some" [p]

/-- Reset-shell payload `ObjBodyS/M/L::Shell`. -/
def bodyShellOfE (sc : SizeClass) : MutExpr Nat :=
  .construct (objBodyEnumNameOf sc) "Shell" []

/-- Arity-bucketed constructor payload `ObjBodyS/M/L::A<k>(idxE, args...)`. -/
def bodyArityE (sc : SizeClass) (k : Nat) (idxE : MutExpr Nat) (args : List (MutExpr Nat)) :
    MutExpr Nat :=
  .construct (objBodyEnumNameOf sc) (arityCtorName k) (idxE :: args)

/-- Live heap cell `CellS/M/L::Live(rc, body)` (1-constructor irrefutable cell; exact `rc ≥ 1`). -/
def cellLiveOfE (sc : SizeClass) (rc body : MutExpr Nat) : MutExpr Nat :=
  .construct (cellEnumNameOf sc) "Live" [rc, body]

/-- Unified reset-slot patterns (`OptCell::None`, `SomeS`, `SomeM`, `SomeL`). -/
def pOptNone : MutPattern Nat := .construct optCellEnumName "None" []

def pOptSomeSlotOf (sc : SizeClass) (p : MutPattern Nat) : MutPattern Nat :=
  .construct optCellEnumName (optSomeCtorOf sc) [p]

def pOptSomeS (p : MutPattern Nat) : MutPattern Nat := pOptSomeSlotOf .small p
def pOptSomeM (p : MutPattern Nat) : MutPattern Nat := pOptSomeSlotOf .medium p
def pOptSomeL (p : MutPattern Nat) : MutPattern Nat := pOptSomeSlotOf .large p

def pValN (plo phi : MutPattern Nat) : MutPattern Nat := .construct valEnumName "N" [plo, phi]
def pValE : MutPattern Nat := .construct valEnumName "E" []
def pValC0 (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "C0" [p]
def pValArr0 : MutPattern Nat := .construct valEnumName "Arr0" []
def pValPA (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "PA" [p]

def pValPtrOf (sc : SizeClass) (p : MutPattern Nat) : MutPattern Nat :=
  .construct valEnumName (valPtrCtorOf sc) [p]

def pValPS (p : MutPattern Nat) : MutPattern Nat := pValPtrOf .small p
def pValPM (p : MutPattern Nat) : MutPattern Nat := pValPtrOf .medium p
def pValPL (p : MutPattern Nat) : MutPattern Nat := pValPtrOf .large p

def pArrCellLive (rc len data : MutPattern Nat) : MutPattern Nat :=
  .construct arrCellEnumName "Live" [rc, len, data]

def pArrVal0 : MutPattern Nat := .construct arrValEnumName "Arr0" []
def pArrValSome (p : MutPattern Nat) : MutPattern Nat := .construct arrValEnumName "Some" [p]

def pBodyShellOf (sc : SizeClass) : MutPattern Nat :=
  .construct (objBodyEnumNameOf sc) "Shell" []

def pBodyArity (sc : SizeClass) (k : Nat) (pIdx : MutPattern Nat) (ps : List (MutPattern Nat)) :
    MutPattern Nat :=
  .construct (objBodyEnumNameOf sc) (arityCtorName k) (pIdx :: ps)

def pCellLiveOf (sc : SizeClass) (rc body : MutPattern Nat) : MutPattern Nat :=
  .construct (cellEnumNameOf sc) "Live" [rc, body]

def trapAssert (msg : String) : MutExpr Nat :=
  .assertEq { message := some msg } (litE 0) (litE 1)

def trapUnitE (msg : String) : MutExpr Nat := seqE (trapAssert msg) unitE
def trapValE (msg : String) : MutExpr Nat := seqE (trapAssert msg) valEE
def trapOptCellE (msg : String) : MutExpr Nat := seqE (trapAssert msg) optNoneE
def trapFieldE (msg : String) : MutExpr Nat := seqE (trapAssert msg) (litE 0)
def trapU64E (msg : String) : MutExpr Nat := seqE (trapAssert msg) (.tuple [litE 0, litE 0])
def trapArrValE (msg : String) : MutExpr Nat := seqE (trapAssert msg) arrVal0E

/-- Pure-safe fail-closed trap of type `&mut Cell<sc>` (uses 0 RAM operations so pure
functions with `.ptr sc` results remain demotable to `isMutable := false`). -/
def trapPtrOfE (sc : SizeClass) (msg : String) : MutExpr Nat :=
  seqE (trapAssert msg) (.matchValue valEE [(pValPtrOf sc (.bind "_p"), varE "_p")])

/-- Fail-closed, pure-safe trap expression of type `r.aiurTy`. -/
def trapForRep (r : MutRep) (msg : String) : MutExpr Nat :=
  match r with
  | .irr => trapUnitE msg
  | .u8 | .u16 | .u32 | .enum => trapFieldE msg
  | .u64 => trapU64E msg
  | .ptr sc => trapPtrOfE sc msg
  | .arr => trapArrValE msg
  | .val => trapValE msg

def seqExprs : List (MutExpr Nat) → MutExpr Nat → MutExpr Nat
  | [], cont => cont
  | e :: es, cont => seqE e (seqExprs es cont)

theorem noImmutablePtrs_seqExprs :
    ∀ (ops : List (MutExpr Nat)) (cont : MutExpr Nat),
      (∀ e ∈ ops, noImmutablePtrs e = true) →
      noImmutablePtrs cont = true →
      noImmutablePtrs (seqExprs ops cont) = true
  | [], _, _, hc => hc
  | e :: es, cont, hops, hc => by
    simp only [seqExprs, seqE, noImmutablePtrs_letValue, Bool.and_eq_true]
    exact ⟨hops e List.mem_cons_self,
      noImmutablePtrs_seqExprs es cont (fun x hx => hops x (List.mem_cons_of_mem e hx)) hc⟩

def fieldPatNames (n : Nat) : List String := (List.range n).map fieldPatName
def fieldPats (n : Nat) : List (MutPattern Nat) := (fieldPatNames n).map .bind

/-! ## Runtime Function Names -/

def rtRcIncSName : String := "rt_rc_inc_s"
def rtRcIncMName : String := "rt_rc_inc_m"
def rtRcIncLName : String := "rt_rc_inc_l"
def rtRcIncAName : String := "rt_rc_inc_a"

def rtRcIncNameOf : SizeClass → String
  | .small => rtRcIncSName
  | .medium => rtRcIncMName
  | .large => rtRcIncLName

def rtRcIncName : String := "rt_rc_inc"

def rtRcDecSName : String := "rt_rc_dec_s"
def rtRcDecMName : String := "rt_rc_dec_m"
def rtRcDecLName : String := "rt_rc_dec_l"
def rtRcDecAName : String := "rt_rc_dec_a"

def rtRcDecNameOf : SizeClass → String
  | .small => rtRcDecSName
  | .medium => rtRcDecMName
  | .large => rtRcDecLName

def rtRcDecName : String := "rt_rc_dec"

def rtEnsureUniqueSName : String := "rt_ensure_unique_s"
def rtEnsureUniqueMName : String := "rt_ensure_unique_m"
def rtEnsureUniqueLName : String := "rt_ensure_unique_l"
def rtEnsureUniqueAName : String := "rt_ensure_unique_a"

def rtEnsureUniqueNameOf : SizeClass → String
  | .small => rtEnsureUniqueSName
  | .medium => rtEnsureUniqueMName
  | .large => rtEnsureUniqueLName

def rtEnsureUniqueName : String := "rt_ensure_unique"

def rtArrDecRangeName : String := "rt_arr_dec_range"
def rtArrCopyMoveName : String := "rt_arr_copy_move"
def rtArrCopyIncName : String := "rt_arr_copy_inc"
def rtListLenName : String := "rt_list_len"
def rtListFillIncName : String := "rt_list_fill_inc"
def rtArrToListLoopName : String := "rt_arr_to_list_loop"

def rtArrReplicateName : String := "rt_arr_replicate"
def rtArrSizeName : String := "rt_arr_size"
def rtArrGetU32Name : String := "rt_arr_get_u32"
def rtArrGetName : String := "rt_arr_get"
def rtArrSetName : String := "rt_arr_set"
def rtArrPushName : String := "rt_arr_push"
def rtArrPopName : String := "rt_arr_pop"
def rtArrAppendName : String := "rt_arr_append"
def rtArrExtractName : String := "rt_arr_extract"
def rtArrCopySliceName : String := "rt_arr_copy_slice"
def rtArrOfListName : String := "rt_arr_of_list"
def rtArrToListName : String := "rt_arr_to_list"

/-! ## Pure Recursive Extra `Nat` Primitives (`p_gcd`, `p_pow`, `isMutable := false`) -/

/-- Pure recursive 64-bit Euclidean GCD (`Nat.gcd a b`). -/
def fn_gcd : MutFunction Nat :=
  { name := "p_gcd"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := .tuple [.field, .field]
    isMutable := false
    body :=
      .matchValue (.tuple [varE "b_lo", varE "b_hi"]) [
        (.tuple [.literal 0, .literal 0], .tuple [varE "a_lo", varE "a_hi"]),
        (.wildcard,
          .letValue (.tuple [.bind "r_lo", .bind "r_hi"])
            (.call "p_mod" [varE "a_lo", varE "a_hi", varE "b_lo", varE "b_hi"])
            (.call "p_gcd" [varE "b_lo", varE "b_hi", varE "r_lo", varE "r_hi"]))
      ] }

/-- Pure recursive 64-bit binary exponentiation (`a ^ b`), trapping on overflow (`≥ 2^64`). -/
def fn_pow : MutFunction Nat :=
  { name := "p_pow"
    params := [("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)]
    result := .tuple [.field, .field]
    isMutable := false
    body :=
      .matchValue (varE "b_hi") [
        (.literal 0,
          .matchValue (varE "b_lo") [
            (.literal 0, .tuple [litE 1, litE 0]),
            (.wildcard,
              .letValue (.tuple [.bind "q_lo", .bind "q_hi", .bind "r_lo", .wildcard])
                (.call "p_u64_divmod" [varE "b_lo", litE 0, litE 2, litE 0])
                (.letValue (.tuple [.bind "h_lo", .bind "h_hi"])
                  (.call "p_pow" [varE "a_lo", varE "a_hi", varE "q_lo", varE "q_hi"])
                  (.letValue (.tuple [.bind "s_lo", .bind "s_hi"])
                    (.call "p_mul" [varE "h_lo", varE "h_hi", varE "h_lo", varE "h_hi"])
                    (.matchValue (varE "r_lo") [
                      (.literal 0, .tuple [varE "s_lo", varE "s_hi"]),
                      (.wildcard,
                        .call "p_mul" [varE "s_lo", varE "s_hi", varE "a_lo", varE "a_hi"])
                    ]))))
          ]),
        (.wildcard,
          .matchValue (.tuple [varE "a_lo", varE "a_hi"]) [
            (.tuple [.literal 0, .literal 0], .tuple [litE 0, litE 0]),
            (.tuple [.literal 1, .literal 0], .tuple [litE 1, litE 0]),
            (.wildcard, trapU64E "p_pow: overflow")
          ])
      ] }

/-- Recursive pure extra `Nat` helpers appended after `PrimSpec.primFunctions`. -/
def extraPrimFunctions : List (MutFunction Nat) := [fn_gcd, fn_pow]

/-! ## Arity-Bucketed Body-Field Dispatch for `ObjBodyS/M/L` -/

/-- Generate `ObjBody<sc>::A<k>(_, _f0, ..., _f{k-1}) => rt_rc_dec(_f0); ...; ()`. -/
def decArityArm (sc : SizeClass) (k : Nat) : MutPattern Nat × MutExpr Nat :=
  let fNames := fieldPatNames k
  let decs := fNames.map fun f => .call rtRcDecName [varE f]
  (pBodyArity sc k .wildcard (fieldPats k), seqExprs decs unitE)

/-- Generate `ObjBody<sc>::A<k>(_, _f0, ..., _f{k-1}) => rt_rc_inc(_f0, 1); ...; ()`. -/
def incArityArm (sc : SizeClass) (k : Nat) : MutPattern Nat × MutExpr Nat :=
  let fNames := fieldPatNames k
  let incs := fNames.map fun f => .call rtRcIncName [varE f, litE 1]
  (pBodyArity sc k .wildcard (fieldPats k), seqExprs incs unitE)

/-- Decrement every child field of `bodyVar : ObjBody<sc>` and return `()`.
`ObjBodyS` has 3 arms (`Shell`, `A1`, `A2`); `ObjBodyM` has 4 arms (`Shell`, `A3..A5`);
`ObjBodyL` has `Shell` plus `A<k>` for each `k ∈ largeArities ctors`. -/
def decBodyFieldsOfExpr (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) : MutExpr Nat :=
  match sc with
  | .small =>
    .matchValue (varE bodyVar) [
      (pBodyShellOf .small, unitE),
      decArityArm .small 1,
      decArityArm .small 2
    ]
  | .medium =>
    .matchValue (varE bodyVar) [
      (pBodyShellOf .medium, unitE),
      decArityArm .medium 3,
      decArityArm .medium 4,
      decArityArm .medium 5
    ]
  | .large =>
    .matchValue (varE bodyVar) (
      (pBodyShellOf .large, unitE) ::
      (largeArities ctors).map (decArityArm .large))

/-- Increment every child field of `bodyVar : ObjBody<sc>` by 1 and return `()`. -/
def incBodyFieldsOfExpr (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) : MutExpr Nat :=
  match sc with
  | .small =>
    .matchValue (varE bodyVar) [
      (pBodyShellOf .small, unitE),
      incArityArm .small 1,
      incArityArm .small 2
    ]
  | .medium =>
    .matchValue (varE bodyVar) [
      (pBodyShellOf .medium, unitE),
      incArityArm .medium 3,
      incArityArm .medium 4,
      incArityArm .medium 5
    ]
  | .large =>
    .matchValue (varE bodyVar) (
      (pBodyShellOf .large, unitE) ::
      (largeArities ctors).map (incArityArm .large))

private theorem noImmutablePtrs_decArityArm (sc : SizeClass) (k : Nat) :
    noImmutablePtrs (decArityArm sc k).2 = true := by
  unfold decArityArm
  apply noImmutablePtrs_seqExprs _ _ _ (by simp [unitE])
  intro e he
  rw [List.mem_map] at he
  obtain ⟨f, _, rfl⟩ := he
  simp [varE]

private theorem noImmutablePtrs_incArityArm (sc : SizeClass) (k : Nat) :
    noImmutablePtrs (incArityArm sc k).2 = true := by
  unfold incArityArm
  apply noImmutablePtrs_seqExprs _ _ _ (by simp [unitE])
  intro e he
  rw [List.mem_map] at he
  obtain ⟨f, _, rfl⟩ := he
  simp [varE, litE]

theorem noImmutablePtrs_decBodyFieldsOfExpr (sc : SizeClass)
    (ctors : List IxCC.Lam.CtorInfo) (bodyVar : String) :
    noImmutablePtrs (decBodyFieldsOfExpr sc ctors bodyVar) = true := by
  cases sc with
  | small =>
    simp [decBodyFieldsOfExpr, varE, unitE, noImmutablePtrs_decArityArm]
  | medium =>
    simp [decBodyFieldsOfExpr, varE, unitE, noImmutablePtrs_decArityArm]
  | large =>
    simp only [decBodyFieldsOfExpr, noImmutablePtrs_matchValue, varE, noImmutablePtrs_var,
      true_and, List.mem_cons, List.mem_map]
    rintro arm (rfl | ⟨k, _, rfl⟩)
    · simp [unitE]
    · exact noImmutablePtrs_decArityArm .large k

theorem noImmutablePtrs_incBodyFieldsOfExpr (sc : SizeClass)
    (ctors : List IxCC.Lam.CtorInfo) (bodyVar : String) :
    noImmutablePtrs (incBodyFieldsOfExpr sc ctors bodyVar) = true := by
  cases sc with
  | small =>
    simp [incBodyFieldsOfExpr, varE, unitE, noImmutablePtrs_incArityArm]
  | medium =>
    simp [incBodyFieldsOfExpr, varE, unitE, noImmutablePtrs_incArityArm]
  | large =>
    simp only [incBodyFieldsOfExpr, noImmutablePtrs_matchValue, varE, noImmutablePtrs_var,
      true_and, List.mem_cons, List.mem_map]
    rintro arm (rfl | ⟨k, _, rfl⟩)
    · simp [unitE]
    · exact noImmutablePtrs_incArityArm .large k

/-! ## Core Size-Class + Dedicated `ArrCell` Full-RC Leaking Runtime (`isMutable := true`) -/

/-- `mut fn rt_rc_inc_<sc>(p: &mut Cell<sc>, n: Field) -> ()` -/
def fn_rc_inc_of (sc : SizeClass) : MutFunction Nat :=
  { name := rtRcIncNameOf sc
    params := [("p", mutCellTyOf sc), ("n", .field)]
    result := unitTy
    isMutable := true
    body :=
      .letValue (pCellLiveOf sc (.bind "rc") (.bind "body")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
        (.wildcard,
          letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
          .write (varE "p") (cellLiveOfE sc (varE "rc1") (varE "body")))
      ] }

def fn_rc_inc_s : MutFunction Nat := fn_rc_inc_of .small
def fn_rc_inc_m : MutFunction Nat := fn_rc_inc_of .medium
def fn_rc_inc_l : MutFunction Nat := fn_rc_inc_of .large

/-- `mut fn rt_rc_inc_a(p: &mut ArrCell, n: Field) -> ()` -/
def fn_rc_inc_a : MutFunction Nat :=
  { name := rtRcIncAName
    params := [("p", mutArrCellTy), ("n", .field)]
    result := unitTy
    isMutable := true
    body :=
      .letValue (pArrCellLive (.bind "rc") (.bind "len") (.bind "data")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, seqE (trapAssert "rc_inc_a: zero rc") unitE),
        (.wildcard,
          letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
          .write (varE "p") (arrCellLiveE (varE "rc1") (varE "len") (varE "data")))
      ] }

/-- `mut fn rt_rc_inc(v: Val, n: Field) -> ()` — 5-arm array/size-class dispatcher. -/
def fn_rc_inc : MutFunction Nat :=
  { name := rtRcIncName
    params := [("v", valTy), ("n", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValPA (.bind "p"), .call rtRcIncAName [varE "p", varE "n"]),
        (pValPS (.bind "p"), .call rtRcIncSName [varE "p", varE "n"]),
        (pValPM (.bind "p"), .call rtRcIncMName [varE "p", varE "n"]),
        (pValPL (.bind "p"), .call rtRcIncLName [varE "p", varE "n"]),
        (.wildcard, unitE)
      ] }

/-- `mut fn rt_rc_dec_<sc>(p: &mut Cell<sc>) -> ()`
Matches leaking `HeapModel.PhysState.rcDecList`: when `rc == 1`, decrements children and leaks
cell `p` with zero writes; when `rc > 1`, decrements `rc` in place. -/
def fn_rc_dec_of (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  { name := rtRcDecNameOf sc
    params := [("p", mutCellTyOf sc)]
    result := unitTy
    isMutable := true
    body :=
      .letValue (pCellLiveOf sc (.bind "rc") (.bind "body")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, seqE (trapAssert "rc_dec: zero rc") unitE),
        (.literal 1, decBodyFieldsOfExpr sc ctors "body"),
        (.wildcard,
          .write (varE "p") (cellLiveOfE sc (subE (varE "rc") (litE 1)) (varE "body")))
      ] }

def fn_rc_dec_s : MutFunction Nat := fn_rc_dec_of .small []
def fn_rc_dec_m : MutFunction Nat := fn_rc_dec_of .medium []
def fn_rc_dec_l (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat := fn_rc_dec_of .large ctors

/-- `mut fn rt_rc_dec_a(p: &mut ArrCell) -> ()`
4-col `ArrCell` leaking decrement: when `rc == 1`, decrements elements `0..len` with 0 writes
to `p`; when `rc > 1`, decrements `rc` in place. -/
def fn_rc_dec_a : MutFunction Nat :=
  { name := rtRcDecAName
    params := [("p", mutArrCellTy)]
    result := unitTy
    isMutable := true
    body :=
      .letValue (pArrCellLive (.bind "rc") (.bind "len") (.bind "data")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, seqE (trapAssert "rc_dec_a: zero rc") unitE),
        (.literal 1, .call rtArrDecRangeName [varE "data", litE 0, varE "len"]),
        (.wildcard,
          .write (varE "p") (arrCellLiveE (subE (varE "rc") (litE 1)) (varE "len") (varE "data")))
      ] }

/-- `mut fn rt_rc_dec(v: Val) -> ()` — 5-arm array/size-class dispatcher. -/
def fn_rc_dec : MutFunction Nat :=
  { name := rtRcDecName
    params := [("v", valTy)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValPA (.bind "p"), .call rtRcDecAName [varE "p"]),
        (pValPS (.bind "p"), .call rtRcDecSName [varE "p"]),
        (pValPM (.bind "p"), .call rtRcDecMName [varE "p"]),
        (pValPL (.bind "p"), .call rtRcDecLName [varE "p"]),
        (.wildcard, unitE)
      ] }

/-- `mut fn rt_ensure_unique_<sc>(p: &mut Cell<sc>) -> &mut Cell<sc>`
Returns `p` directly when `rc == 1`, or writes `Live(rc - 1, body)`, retains children, and
allocates a fresh `Live(1, body)` cell inline when `rc > 1`. -/
def fn_ensure_unique_of (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  { name := rtEnsureUniqueNameOf sc
    params := [("p", mutCellTyOf sc)]
    result := mutCellTyOf sc
    isMutable := true
    body :=
      .letValue (pCellLiveOf sc (.bind "rc") (.bind "body")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, trapPtrOfE sc "ensure_unique: zero rc"),
        (.literal 1, varE "p"),
        (.wildcard,
          seqE (.write (varE "p")
            (cellLiveOfE sc (subE (varE "rc") (litE 1)) (varE "body"))) <|
          seqE (incBodyFieldsOfExpr sc ctors "body") <|
          .alloc (cellLiveOfE sc (litE 1) (varE "body")))
      ] }

def fn_ensure_unique_s : MutFunction Nat := fn_ensure_unique_of .small []
def fn_ensure_unique_m : MutFunction Nat := fn_ensure_unique_of .medium []
def fn_ensure_unique_l (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  fn_ensure_unique_of .large ctors

/-- `mut fn rt_ensure_unique_a(p: &mut ArrCell) -> ArrVal`
Returns `ArrVal::Some(p)` when `rc == 1`, or writes `Live(rc - 1, len, data)`, copies and
retains elements into a fresh disjoint `&mut [Val]` slice, and allocates a fresh 4-col
`ArrCell::Live(1, len, new_data)` inline when `rc > 1`. -/
def fn_ensure_unique_a : MutFunction Nat :=
  { name := rtEnsureUniqueAName
    params := [("p", mutArrCellTy)]
    result := arrValTy
    isMutable := true
    body :=
      .letValue (pArrCellLive (.bind "rc") (.bind "len") (.bind "data")) (.read (varE "p")) <|
      .matchValue (varE "rc") [
        (.literal 0, trapArrValE "ensure_unique_a: zero rc"),
        (.literal 1, arrValSomeE (varE "p")),
        (.wildcard,
          seqE (.write (varE "p")
            (arrCellLiveE (subE (varE "rc") (litE 1)) (varE "len") (varE "data"))) <|
          letE "_new_data" (.allocSlice valEE (varE "len")) <|
          seqE (.call rtArrCopyIncName
            [varE "data", varE "_new_data", litE 0, varE "len", litE 0]) <|
          arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "len") (varE "_new_data"))))
      ] }

/-- `mut fn rt_ensure_unique(v: Val) -> Val` — 5-arm array/size-class dispatcher. -/
def fn_ensure_unique : MutFunction Nat :=
  { name := rtEnsureUniqueName
    params := [("v", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValPA (.bind "p"),
          .matchValue (.call rtEnsureUniqueAName [varE "p"]) [
            (pArrVal0, valArr0E),
            (pArrValSome (.bind "q"), valPAE (varE "q"))
          ]),
        (pValPS (.bind "p"), valPSE (.call rtEnsureUniqueSName [varE "p"])),
        (pValPM (.bind "p"), valPME (.call rtEnsureUniqueMName [varE "p"])),
        (pValPL (.bind "p"), valPLE (.call rtEnsureUniqueLName [varE "p"])),
        (.wildcard, varE "v")
      ] }

/-! ## Dynamic `MutSlice<Val>` Array Loop Helpers (`isMutable := true`) -/

/-- `mut fn rt_arr_dec_range(data: &mut [Val], i: Field, stop: Field) -> ()` -/
def fn_arr_dec_range : MutFunction Nat :=
  { name := rtArrDecRangeName
    params := [("data", mutValSliceTy), ("i", .field), ("stop", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (.call "p_blt31" [varE "i", varE "stop"]) [
        (.literal 0, unitE),
        (.wildcard,
          letE "_elem" (.sliceRead (varE "data") (varE "i")) <|
          seqE (.call rtRcDecName [varE "_elem"]) <|
          .call rtArrDecRangeName
            [varE "data", addE (varE "i") (litE 1), varE "stop"])
      ] }

/-- `mut fn rt_arr_copy_move(src: &mut [Val], dst: &mut [Val], i: Field, stop: Field, dst_off: Field) -> ()`
Copies `src[i..stop)` to `dst[dst_off..)` without incrementing element reference counts. -/
def fn_arr_copy_move : MutFunction Nat :=
  { name := rtArrCopyMoveName
    params := [("src", mutValSliceTy), ("dst", mutValSliceTy),
               ("i", .field), ("stop", .field), ("dst_off", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (.call "p_blt31" [varE "i", varE "stop"]) [
        (.literal 0, unitE),
        (.wildcard,
          letE "_elem" (.sliceRead (varE "src") (varE "i")) <|
          seqE (.sliceWrite (varE "dst") (varE "dst_off") (varE "_elem")) <|
          .call rtArrCopyMoveName
            [varE "src", varE "dst", addE (varE "i") (litE 1), varE "stop",
             addE (varE "dst_off") (litE 1)])
      ] }

/-- `mut fn rt_arr_copy_inc(src: &mut [Val], dst: &mut [Val], i: Field, stop: Field, dst_off: Field) -> ()`
Copies `src[i..stop)` to `dst[dst_off..)` while retaining each copied element (`rt_rc_inc(elem, 1)`). -/
def fn_arr_copy_inc : MutFunction Nat :=
  { name := rtArrCopyIncName
    params := [("src", mutValSliceTy), ("dst", mutValSliceTy),
               ("i", .field), ("stop", .field), ("dst_off", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (.call "p_blt31" [varE "i", varE "stop"]) [
        (.literal 0, unitE),
        (.wildcard,
          letE "_elem" (.sliceRead (varE "src") (varE "i")) <|
          seqE (.call rtRcIncName [varE "_elem", litE 1]) <|
          seqE (.sliceWrite (varE "dst") (varE "dst_off") (varE "_elem")) <|
          .call rtArrCopyIncName
            [varE "src", varE "dst", addE (varE "i") (litE 1), varE "stop",
             addE (varE "dst_off") (litE 1)])
      ] }

/-- `mut fn rt_list_len(xs: Val, acc: Field) -> Field`
`List.cons` has arity 2 and therefore lives in `Val::PS` → `CellS::Live(_, ObjBodyS::A2(consIdx, _, _tl))`. -/
def fn_list_len (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtListLenName
    params := [("xs", valTy), ("acc", .field)]
    result := .field
    isMutable := true
    body :=
      match listInfo with
      | none => trapFieldE "list_len: unpinned List constructors"
      | some (nilIdx, consIdx) =>
        .matchValue (varE "xs") [
          (pValC0 (.bind "_tag"),
            .matchValue (varE "_tag") [
              (.literal nilIdx, varE "acc"),
              (.wildcard, trapFieldE "list_len: expected List.nil")
            ]),
          (pValPS (.bind "_p"),
            .letValue (pCellLiveOf .small .wildcard (.bind "_body")) (.read (varE "_p")) <|
            .matchValue (varE "_body") [
              (pBodyArity .small 2 (.literal consIdx) [.wildcard, .bind "_tl"],
                letE "_acc1" (.call "p_add31" [varE "acc", litE 1]) <|
                .call rtListLenName [varE "_tl", varE "_acc1"]),
              (.wildcard, trapFieldE "list_len: expected List.cons")
            ]),
          (.wildcard, trapFieldE "list_len: expected List")
        ] }

/-- `mut fn rt_list_fill_inc(xs: Val, dst: &mut [Val], i: Field) -> ()` -/
def fn_list_fill_inc (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtListFillIncName
    params := [("xs", valTy), ("dst", mutValSliceTy), ("i", .field)]
    result := unitTy
    isMutable := true
    body :=
      match listInfo with
      | none => seqE (trapAssert "list_fill_inc: unpinned List constructors") unitE
      | some (nilIdx, consIdx) =>
        .matchValue (varE "xs") [
          (pValC0 (.bind "_tag"),
            .matchValue (varE "_tag") [
              (.literal nilIdx, unitE),
              (.wildcard, seqE (trapAssert "list_fill_inc: expected List.nil") unitE)
            ]),
          (pValPS (.bind "_p"),
            .letValue (pCellLiveOf .small .wildcard (.bind "_body")) (.read (varE "_p")) <|
            .matchValue (varE "_body") [
              (pBodyArity .small 2 (.literal consIdx) [.bind "_hd", .bind "_tl"],
                seqE (.call rtRcIncName [varE "_hd", litE 1]) <|
                seqE (.sliceWrite (varE "dst") (varE "i") (varE "_hd")) <|
                .call rtListFillIncName [varE "_tl", varE "dst", addE (varE "i") (litE 1)]),
              (.wildcard, seqE (trapAssert "list_fill_inc: expected List.cons") unitE)
            ]),
          (.wildcard, seqE (trapAssert "list_fill_inc: expected List") unitE)
        ] }

/-- `mut fn rt_arr_to_list_loop(data: &mut [Val], i: Field, acc: Val) -> Val`
Walks `data` backwards from `i = len` down to `0`, allocating `ObjBodyS::A2(consIdx, elem, acc)`
cells inline in the `.small` bucket. -/
def fn_arr_to_list_loop (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrToListLoopName
    params := [("data", mutValSliceTy), ("i", .field), ("acc", valTy)]
    result := valTy
    isMutable := true
    body :=
      match listInfo with
      | none => trapValE "arr_to_list_loop: unpinned List constructors"
      | some (_, consIdx) =>
        .matchValue (varE "i") [
          (.literal 0, varE "acc"),
          (.wildcard,
            letE "_i1" (subE (varE "i") (litE 1)) <|
            letE "_elem" (.sliceRead (varE "data") (varE "_i1")) <|
            seqE (.call rtRcIncName [varE "_elem", litE 1]) <|
            letE "_node"
              (valPSE (.alloc (cellLiveOfE .small (litE 1)
                (bodyArityE .small 2 (litE consIdx) [varE "_elem", varE "acc"])))) <|
            .call rtArrToListLoopName [varE "data", varE "_i1", varE "_node"])
        ] }

/-! ## Typed `ArrVal` / `ArrCell` Entry Helpers (`isMutable := true`) -/

/-- Clamp a 64-bit `(xLo, xHi)` natural against a `< 2^31` single-`Field` bound `lenVar`:
returns `min x len < 2^31`. -/
private def clampU64ToLenE (xLo xHi lenVar : String) : MutExpr Nat :=
  .matchValue (.call "p_blt" [varE xLo, varE xHi, varE lenVar, litE 0]) [
    (.literal 1, varE xLo),
    (.wildcard, varE lenVar)
  ]

/-- `mut fn rt_arr_replicate(n_lo: Field, n_hi: Field, v: Val) -> ArrVal` -/
def fn_arr_replicate : MutFunction Nat :=
  { name := rtArrReplicateName
    params := [("n_lo", .field), ("n_hi", .field), ("v", valTy)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (varE "n_hi") [
        (.literal 0,
          seqE (.call "p_range31" [varE "n_lo"]) <|
          .matchValue (varE "n_lo") [
            (.literal 0,
              seqE (.call rtRcDecName [varE "v"]) arrVal0E),
            (.literal 1,
              letE "_data" (.allocSlice (varE "v") (litE 1)) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (litE 1) (varE "_data")))),
            (.wildcard,
              seqE (.call rtRcIncName [varE "v", subE (varE "n_lo") (litE 1)]) <|
              letE "_data" (.allocSlice (varE "v") (varE "n_lo")) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "n_lo") (varE "_data"))))
          ]),
        (.wildcard, trapArrValE "arr_replicate: count >= 2^31")
      ] }

/-- `mut fn rt_arr_size(a: ArrVal) -> Field` (1-col `< 2^31` result, 1 4-col read, 0 `Val` unpacks). -/
def fn_arr_size : MutFunction Nat :=
  { name := rtArrSizeName
    params := [("a", arrValTy)]
    result := .field
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrVal0, litE 0),
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive .wildcard (.bind "_len") .wildcard) (.read (varE "_p")) <|
          varE "_len")
      ] }

/-- `mut fn rt_arr_get_u32(a: ArrVal, idx: Field) -> Val`
O(1) borrowed element read with 1-col `< 2^32` index (no `i_hi == 0` check; `p_blt31_sound_left_u32`
soundly guarantees `idx < len < 2^31` whenever `p_blt31` returns `1`). -/
def fn_arr_get_u32 : MutFunction Nat :=
  { name := rtArrGetU32Name
    params := [("a", arrValTy), ("idx", .field)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive .wildcard (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          .matchValue (.call "p_blt31" [varE "idx", varE "_len"]) [
            (.literal 1, .sliceRead (varE "_data") (varE "idx")),
            (.wildcard, trapValE "arr_get_u32: index out of bounds")
          ]),
        (pArrVal0, trapValE "arr_get_u32: index out of bounds on empty array")
      ] }

/-- `mut fn rt_arr_get(a: ArrVal, i_lo: Field, i_hi: Field) -> Val` (O(1) borrowed element read). -/
def fn_arr_get : MutFunction Nat :=
  { name := rtArrGetName
    params := [("a", arrValTy), ("i_lo", .field), ("i_hi", .field)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive .wildcard (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          .matchValue (varE "i_hi") [
            (.literal 0,
              .matchValue (.call "p_blt31" [varE "i_lo", varE "_len"]) [
                (.literal 1, .sliceRead (varE "_data") (varE "i_lo")),
                (.wildcard, trapValE "arr_get: index out of bounds")
              ]),
            (.wildcard, trapValE "arr_get: index out of bounds")
          ]),
        (pArrVal0, trapValE "arr_get: index out of bounds on empty array")
      ] }

/-- `mut fn rt_arr_set(a: ArrVal, i_lo: Field, i_hi: Field, v: Val) -> ArrVal`
O(1) in-place update when `rc == 1`, and write-first CoW when `rc > 1`. -/
def fn_arr_set : MutFunction Nat :=
  { name := rtArrSetName
    params := [("a", arrValTy), ("i_lo", .field), ("i_hi", .field), ("v", valTy)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive (.bind "_rc") (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          .matchValue (varE "i_hi") [
            (.literal 0,
              .matchValue (.call "p_blt31" [varE "i_lo", varE "_len"]) [
                (.literal 1,
                  .matchValue (varE "_rc") [
                    (.literal 0, trapArrValE "arr_set: zero rc"),
                    (.literal 1,
                      letE "_old" (.sliceRead (varE "_data") (varE "i_lo")) <|
                      seqE (.sliceWrite (varE "_data") (varE "i_lo") (varE "v")) <|
                      seqE (.call rtRcDecName [varE "_old"]) <|
                      arrValSomeE (varE "_p")),
                    (.wildcard,
                      seqE (.write (varE "_p")
                        (arrCellLiveE (subE (varE "_rc") (litE 1)) (varE "_len") (varE "_data"))) <|
                      letE "_new_data" (.allocSlice valEE (varE "_len")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_data", varE "_new_data", litE 0, varE "i_lo", litE 0]) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_data", varE "_new_data",
                         addE (varE "i_lo") (litE 1), varE "_len",
                         addE (varE "i_lo") (litE 1)]) <|
                      seqE (.sliceWrite (varE "_new_data") (varE "i_lo") (varE "v")) <|
                      arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_len") (varE "_new_data"))))
                  ]),
                (.wildcard, trapArrValE "arr_set: index out of bounds")
              ]),
            (.wildcard, trapArrValE "arr_set: index out of bounds")
          ]),
        (pArrVal0, trapArrValE "arr_set: index out of bounds on empty array")
      ] }

/-- `mut fn rt_arr_push(a: ArrVal, v: Val) -> ArrVal`
Amortized O(1) in-place push with 2× geometric growth when `rc == 1`, capacity-4 initial slice on
`Arr0`, and write-first CoW when `rc > 1`. -/
def fn_arr_push : MutFunction Nat :=
  { name := rtArrPushName
    params := [("a", arrValTy), ("v", valTy)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrVal0,
          letE "_data" (.allocSlice valEE (litE 4)) <|
          seqE (.sliceWrite (varE "_data") (litE 0) (varE "v")) <|
          arrValSomeE (.alloc (arrCellLiveE (litE 1) (litE 1) (varE "_data")))),
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive (.bind "_rc") (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          .matchValue (varE "_rc") [
            (.literal 0, trapArrValE "arr_push: zero rc"),
            (.literal 1,
              letE "_len1" (.call "p_add31" [varE "_len", litE 1]) <|
              letE "_cap" (.sliceLen (varE "_data")) <|
              .matchValue (.call "p_blt31" [varE "_len", varE "_cap"]) [
                (.literal 1,
                  seqE (.sliceWrite (varE "_data") (varE "_len") (varE "v")) <|
                  seqE (.write (varE "_p")
                    (arrCellLiveE (litE 1) (varE "_len1") (varE "_data"))) <|
                  arrValSomeE (varE "_p")),
                (.wildcard,
                  letE "_new_cap" (.call "p_add31" [varE "_cap", varE "_cap"]) <|
                  letE "_new_data" (.allocSlice valEE (varE "_new_cap")) <|
                  seqE (.call rtArrCopyMoveName
                    [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                  seqE (.sliceWrite (varE "_new_data") (varE "_len") (varE "v")) <|
                  seqE (.write (varE "_p")
                    (arrCellLiveE (litE 1) (varE "_len1") (varE "_new_data"))) <|
                  arrValSomeE (varE "_p"))
              ]),
            (.wildcard,
              letE "_len1" (.call "p_add31" [varE "_len", litE 1]) <|
              seqE (.write (varE "_p")
                (arrCellLiveE (subE (varE "_rc") (litE 1)) (varE "_len") (varE "_data"))) <|
              letE "_new_data" (.allocSlice valEE (varE "_len1")) <|
              seqE (.call rtArrCopyIncName
                [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
              seqE (.sliceWrite (varE "_new_data") (varE "_len") (varE "v")) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_len1") (varE "_new_data"))))
          ])
      ] }

/-- `mut fn rt_arr_pop(a: ArrVal) -> ArrVal`
O(1) in-place pop when `rc == 1`, write-first CoW when `rc > 1`. -/
def fn_arr_pop : MutFunction Nat :=
  { name := rtArrPopName
    params := [("a", arrValTy)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrVal0, arrVal0E),
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive (.bind "_rc") (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          .matchValue (varE "_rc") [
            (.literal 0, trapArrValE "arr_pop: zero rc"),
            (.literal 1,
              .matchValue (varE "_len") [
                (.literal 0, arrVal0E),
                (.literal 1,
                  letE "_last" (.sliceRead (varE "_data") (litE 0)) <|
                  seqE (.call rtRcDecName [varE "_last"]) arrVal0E),
                (.wildcard,
                  letE "_len1" (subE (varE "_len") (litE 1)) <|
                  letE "_last" (.sliceRead (varE "_data") (varE "_len1")) <|
                  seqE (.sliceWrite (varE "_data") (varE "_len1") valEE) <|
                  seqE (.write (varE "_p")
                    (arrCellLiveE (litE 1) (varE "_len1") (varE "_data"))) <|
                  seqE (.call rtRcDecName [varE "_last"]) <|
                  arrValSomeE (varE "_p"))
              ]),
            (.wildcard,
              seqE (.write (varE "_p")
                (arrCellLiveE (subE (varE "_rc") (litE 1)) (varE "_len") (varE "_data"))) <|
              .matchValue (varE "_len") [
                (.literal 0, arrVal0E),
                (.literal 1, arrVal0E),
                (.wildcard,
                  letE "_len1" (subE (varE "_len") (litE 1)) <|
                  letE "_new_data" (.allocSlice valEE (varE "_len1")) <|
                  seqE (.call rtArrCopyIncName
                    [varE "_data", varE "_new_data", litE 0, varE "_len1", litE 0]) <|
                  arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_len1") (varE "_new_data"))))
              ])
          ])
      ] }

/-- `mut fn rt_arr_append(a: ArrVal, b: ArrVal) -> ArrVal`
Consumes `a` (via direct `rt_rc_dec_a`) and reads `b`. -/
def fn_arr_append : MutFunction Nat :=
  { name := rtArrAppendName
    params := [("a", arrValTy), ("b", arrValTy)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (.tuple [varE "a", varE "b"]) [
        (.tuple [pArrVal0, pArrVal0], arrVal0E),
        (.tuple [pArrVal0, pArrValSome (.bind "_pb")],
          .letValue (pArrCellLive .wildcard (.bind "_lenB") (.bind "_dataB")) (.read (varE "_pb")) <|
          .matchValue (varE "_lenB") [
            (.literal 0, arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_lenB")) <|
              seqE (.call rtArrCopyIncName
                [varE "_dataB", varE "_new_data", litE 0, varE "_lenB", litE 0]) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_lenB") (varE "_new_data"))))
          ]),
        (.tuple [pArrValSome (.bind "_pa"), pArrVal0],
          .letValue (pArrCellLive .wildcard (.bind "_lenA") (.bind "_dataA")) (.read (varE "_pa")) <|
          .matchValue (varE "_lenA") [
            (.literal 0,
              seqE (.call rtRcDecAName [varE "_pa"]) arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_lenA")) <|
              seqE (.call rtArrCopyIncName
                [varE "_dataA", varE "_new_data", litE 0, varE "_lenA", litE 0]) <|
              letE "_res"
                (arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_lenA") (varE "_new_data")))) <|
              seqE (.call rtRcDecAName [varE "_pa"]) <|
              varE "_res")
          ]),
        (.tuple [pArrValSome (.bind "_pa"), pArrValSome (.bind "_pb")],
          .letValue (pArrCellLive .wildcard (.bind "_lenA") (.bind "_dataA")) (.read (varE "_pa")) <|
          .letValue (pArrCellLive .wildcard (.bind "_lenB") (.bind "_dataB")) (.read (varE "_pb")) <|
          letE "_lenT" (.call "p_add31" [varE "_lenA", varE "_lenB"]) <|
          .matchValue (varE "_lenT") [
            (.literal 0,
              seqE (.call rtRcDecAName [varE "_pa"]) arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_lenT")) <|
              seqE (.call rtArrCopyIncName
                [varE "_dataA", varE "_new_data", litE 0, varE "_lenA", litE 0]) <|
              seqE (.call rtArrCopyIncName
                [varE "_dataB", varE "_new_data", litE 0, varE "_lenB", varE "_lenA"]) <|
              letE "_res"
                (arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_lenT") (varE "_new_data")))) <|
              seqE (.call rtRcDecAName [varE "_pa"]) <|
              varE "_res")
          ])
      ] }

/-- `mut fn rt_arr_extract(a: ArrVal, s_lo: Field, s_hi: Field, e_lo: Field, e_hi: Field) -> ArrVal` -/
def fn_arr_extract : MutFunction Nat :=
  { name := rtArrExtractName
    params := [("a", arrValTy),
               ("s_lo", .field), ("s_hi", .field),
               ("e_lo", .field), ("e_hi", .field)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pArrVal0, arrVal0E),
        (pArrValSome (.bind "_p"),
          .letValue (pArrCellLive .wildcard (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
          letE "_start" (clampU64ToLenE "s_lo" "s_hi" "_len") <|
          letE "_stop" (clampU64ToLenE "e_lo" "e_hi" "_len") <|
          .matchValue (.call "p_blt31" [varE "_start", varE "_stop"]) [
            (.literal 0, arrVal0E),
            (.wildcard,
              letE "_out_len" (subE (varE "_stop") (varE "_start")) <|
              letE "_new_data" (.allocSlice valEE (varE "_out_len")) <|
              seqE (.call rtArrCopyIncName
                [varE "_data", varE "_new_data", varE "_start", varE "_stop", litE 0]) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_out_len") (varE "_new_data"))))
          ])
      ] }

/-- `mut fn rt_arr_copy_slice(src: ArrVal, so_lo, so_hi, dst: ArrVal, do_lo, do_hi, len_lo, len_hi) -> ArrVal`
Reads `src` and consumes `dst` (via direct `rt_rc_dec_a`). -/
def fn_arr_copy_slice : MutFunction Nat :=
  { name := rtArrCopySliceName
    params := [("src", arrValTy), ("so_lo", .field), ("so_hi", .field),
               ("dst", arrValTy), ("do_lo", .field), ("do_hi", .field),
               ("len_lo", .field), ("len_hi", .field)]
    result := arrValTy
    isMutable := true
    body :=
      .matchValue (.tuple [varE "src", varE "dst"]) [
        (.tuple [pArrVal0, pArrVal0], arrVal0E),
        (.tuple [pArrVal0, pArrValSome (.bind "_pd")],
          .letValue (pArrCellLive .wildcard (.bind "_dst_len") (.bind "_dst_data"))
            (.read (varE "_pd")) <|
          .matchValue (varE "_dst_len") [
            (.literal 0,
              seqE (.call rtRcDecAName [varE "_pd"]) arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_dst_len")) <|
              seqE (.call rtArrCopyIncName
                [varE "_dst_data", varE "_new_data", litE 0, varE "_dst_len", litE 0]) <|
              letE "_res"
                (arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_dst_len") (varE "_new_data")))) <|
              seqE (.call rtRcDecAName [varE "_pd"]) <|
              varE "_res")
          ]),
        (.tuple [pArrValSome (.bind "_ps"), pArrVal0],
          .letValue (pArrCellLive .wildcard (.bind "_src_len") (.bind "_src_data"))
            (.read (varE "_ps")) <|
          letE "_s0" (clampU64ToLenE "so_lo" "so_hi" "_src_len") <|
          letE "_avail" (subE (varE "_src_len") (varE "_s0")) <|
          letE "_n" (clampU64ToLenE "len_lo" "len_hi" "_avail") <|
          .matchValue (varE "_n") [
            (.literal 0, arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_n")) <|
              seqE (.call rtArrCopyIncName
                [varE "_src_data", varE "_new_data",
                 varE "_s0", addE (varE "_s0") (varE "_n"), litE 0]) <|
              arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_n") (varE "_new_data"))))
          ]),
        (.tuple [pArrValSome (.bind "_ps"), pArrValSome (.bind "_pd")],
          .letValue (pArrCellLive .wildcard (.bind "_src_len") (.bind "_src_data"))
            (.read (varE "_ps")) <|
          .letValue (pArrCellLive .wildcard (.bind "_dst_len") (.bind "_dst_data"))
            (.read (varE "_pd")) <|
          letE "_s0" (clampU64ToLenE "so_lo" "so_hi" "_src_len") <|
          letE "_avail" (subE (varE "_src_len") (varE "_s0")) <|
          letE "_n" (clampU64ToLenE "len_lo" "len_hi" "_avail") <|
          letE "_d0" (clampU64ToLenE "do_lo" "do_hi" "_dst_len") <|
          letE "_mid_end" (.call "p_add31" [varE "_d0", varE "_n"]) <|
          letE "_out_len"
            (.matchValue (.call "p_blt31" [varE "_mid_end", varE "_dst_len"]) [
              (.literal 1, varE "_dst_len"),
              (.wildcard, varE "_mid_end")
            ]) <|
          .matchValue (varE "_out_len") [
            (.literal 0,
              seqE (.call rtRcDecAName [varE "_pd"]) arrVal0E),
            (.wildcard,
              letE "_new_data" (.allocSlice valEE (varE "_out_len")) <|
              seqE (.call rtArrCopyIncName
                [varE "_dst_data", varE "_new_data",
                 litE 0, varE "_d0", litE 0]) <|
              seqE (.call rtArrCopyIncName
                [varE "_src_data", varE "_new_data",
                 varE "_s0", addE (varE "_s0") (varE "_n"), varE "_d0"]) <|
              seqE (.call rtArrCopyIncName
                [varE "_dst_data", varE "_new_data",
                 varE "_mid_end", varE "_dst_len", varE "_mid_end"]) <|
              letE "_res"
                (arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_out_len") (varE "_new_data")))) <|
              seqE (.call rtRcDecAName [varE "_pd"]) <|
              varE "_res")
          ])
      ] }

/-- `mut fn rt_arr_of_list(xs: Val) -> ArrVal` -/
def fn_arr_of_list (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrOfListName
    params := [("xs", valTy)]
    result := arrValTy
    isMutable := true
    body :=
      match listInfo with
      | none => trapArrValE "arr_of_list: unpinned List constructors"
      | some _ =>
        letE "_len" (.call rtListLenName [varE "xs", litE 0]) <|
        .matchValue (varE "_len") [
          (.literal 0, arrVal0E),
          (.wildcard,
            letE "_data" (.allocSlice valEE (varE "_len")) <|
            seqE (.call rtListFillIncName [varE "xs", varE "_data", litE 0]) <|
            arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_len") (varE "_data"))))
        ] }

/-- `mut fn rt_arr_to_list(a: ArrVal) -> Val` -/
def fn_arr_to_list (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrToListName
    params := [("a", arrValTy)]
    result := valTy
    isMutable := true
    body :=
      match listInfo with
      | none => trapValE "arr_to_list: unpinned List constructors"
      | some (nilIdx, _) =>
        .matchValue (varE "a") [
          (pArrVal0, valC0E (litE nilIdx)),
          (pArrValSome (.bind "_p"),
            .letValue (pArrCellLive .wildcard (.bind "_len") (.bind "_data")) (.read (varE "_p")) <|
            .call rtArrToListLoopName [varE "_data", varE "_len", valC0E (litE nilIdx)])
        ] }

/-! ## Complete Runtime Function Inventory & Structural Proofs -/

/-- All 33 Full-RC leaking Perceus and dedicated `ArrCell` / `ArrVal` array runtime helpers
(15 core Perceus + 6 loop helpers + 12 typed `ArrOp` entry helpers). -/
def runtimeFunctions (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) : List (MutFunction Nat) :=
  [ fn_rc_inc_s, fn_rc_inc_m, fn_rc_inc_l, fn_rc_inc_a, fn_rc_inc,
    fn_rc_dec_s, fn_rc_dec_m, fn_rc_dec_l ctors, fn_rc_dec_a, fn_rc_dec,
    fn_ensure_unique_s, fn_ensure_unique_m, fn_ensure_unique_l ctors, fn_ensure_unique_a,
    fn_ensure_unique,
    fn_arr_dec_range, fn_arr_copy_move, fn_arr_copy_inc,
    fn_list_len listInfo, fn_list_fill_inc listInfo, fn_arr_to_list_loop listInfo,
    fn_arr_replicate, fn_arr_size, fn_arr_get_u32, fn_arr_get, fn_arr_set, fn_arr_push,
    fn_arr_pop, fn_arr_append, fn_arr_extract, fn_arr_copy_slice,
    fn_arr_of_list listInfo, fn_arr_to_list listInfo ]

theorem runtimeFunctions_allMutable (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) :
    ∀ func ∈ runtimeFunctions ctors listInfo, func.isMutable = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem noImmutablePtrs_clampU64ToLenE (xLo xHi lenVar : String) :
    noImmutablePtrs (clampU64ToLenE xLo xHi lenVar) = true := by
  simp [clampU64ToLenE, varE, litE]

private theorem noImmutablePtrs_fn_rc_inc_of (sc : SizeClass) :
    noImmutablePtrs (fn_rc_inc_of sc).body = true := by
  simp [fn_rc_inc_of, letE, seqE, trapAssert, varE, litE, cellLiveOfE, unitE]

private theorem noImmutablePtrs_fn_rc_dec_of (sc : SizeClass)
    (ctors : List IxCC.Lam.CtorInfo) :
    noImmutablePtrs (fn_rc_dec_of sc ctors).body = true := by
  simp [fn_rc_dec_of, seqE, trapAssert, varE, litE, subE, cellLiveOfE, unitE,
    noImmutablePtrs_decBodyFieldsOfExpr]

private theorem noImmutablePtrs_fn_ensure_unique_of (sc : SizeClass)
    (ctors : List IxCC.Lam.CtorInfo) :
    noImmutablePtrs (fn_ensure_unique_of sc ctors).body = true := by
  simp [fn_ensure_unique_of, seqE, trapPtrOfE, trapAssert, varE, litE, subE,
    cellLiveOfE, valEE, noImmutablePtrs_incBodyFieldsOfExpr]

theorem runtimeFunctions_noImmutablePtrs (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) :
    ∀ func ∈ runtimeFunctions ctors listInfo, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact noImmutablePtrs_fn_rc_inc_of .small
  · exact noImmutablePtrs_fn_rc_inc_of .medium
  · exact noImmutablePtrs_fn_rc_inc_of .large
  · simp [fn_rc_inc_a, letE, seqE, trapAssert, varE, litE, arrCellLiveE, unitE]
  · simp [fn_rc_inc, varE, unitE]
  · exact noImmutablePtrs_fn_rc_dec_of .small []
  · exact noImmutablePtrs_fn_rc_dec_of .medium []
  · exact noImmutablePtrs_fn_rc_dec_of .large ctors
  · simp [fn_rc_dec_a, seqE, trapAssert, varE, litE, subE, arrCellLiveE, unitE]
  · simp [fn_rc_dec, varE, unitE]
  · exact noImmutablePtrs_fn_ensure_unique_of .small []
  · exact noImmutablePtrs_fn_ensure_unique_of .medium []
  · exact noImmutablePtrs_fn_ensure_unique_of .large ctors
  · simp [fn_ensure_unique_a, letE, seqE, trapArrValE, trapAssert, varE, litE, subE,
      arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · simp [fn_ensure_unique, varE, valArr0E, valPAE, valPSE, valPME, valPLE, valPtrOfE]
  · simp [fn_arr_dec_range, letE, seqE, varE, litE, addE, unitE]
  · simp [fn_arr_copy_move, letE, seqE, varE, litE, addE, unitE]
  · simp [fn_arr_copy_inc, letE, seqE, varE, litE, addE, unitE]
  · cases listInfo with
    | none => simp [fn_list_len, trapFieldE, trapAssert, seqE, litE]
    | some p => simp [fn_list_len, letE, trapFieldE, trapAssert, seqE, varE, litE]
  · cases listInfo with
    | none => simp [fn_list_fill_inc, trapAssert, seqE, litE, unitE]
    | some p => simp [fn_list_fill_inc, trapAssert, seqE, varE, litE, addE, unitE]
  · cases listInfo with
    | none => simp [fn_arr_to_list_loop, trapValE, trapAssert, seqE, litE, valEE]
    | some p =>
      simp [fn_arr_to_list_loop, letE, seqE, varE, litE, subE,
        cellLiveOfE, valPSE, valPtrOfE, bodyArityE]
  · simp [fn_arr_replicate, letE, seqE, trapArrValE, trapAssert, varE, litE, subE,
      arrCellLiveE, arrValSomeE, arrVal0E]
  · simp [fn_arr_size, varE, litE]
  · simp [fn_arr_get_u32, trapValE, trapAssert, seqE, varE, litE, valEE]
  · simp [fn_arr_get, trapValE, trapAssert, seqE, varE, litE, valEE]
  · simp [fn_arr_set, letE, seqE, trapArrValE, trapAssert, varE, litE, addE, subE,
      arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · simp [fn_arr_push, letE, seqE, trapArrValE, trapAssert, varE, litE, subE,
      arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · simp [fn_arr_pop, letE, seqE, trapArrValE, trapAssert, varE, litE, subE,
      arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · simp [fn_arr_append, letE, seqE, varE, litE, arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · simp [fn_arr_extract, letE, seqE, varE, litE, subE, arrCellLiveE, arrValSomeE, arrVal0E,
      valEE, noImmutablePtrs_clampU64ToLenE]
  · simp [fn_arr_copy_slice, letE, seqE, varE, litE, addE, subE, arrCellLiveE, arrValSomeE,
      arrVal0E, valEE, noImmutablePtrs_clampU64ToLenE]
  · cases listInfo with
    | none => simp [fn_arr_of_list, trapArrValE, trapAssert, seqE, litE, arrVal0E]
    | some p =>
      simp [fn_arr_of_list, letE, seqE, varE, litE, arrCellLiveE, arrValSomeE, arrVal0E, valEE]
  · cases listInfo with
    | none => simp [fn_arr_to_list, trapValE, trapAssert, seqE, litE, valEE]
    | some p =>
      simp [fn_arr_to_list, varE, litE, valC0E]

/-! ## Default Pure Primitive Helpers (`PrimSpec` + `extraPrimFunctions`) -/

abbrev primFunctions : List (MutFunction Nat) := PrimSpec.primFunctions
def defaultPrimFns : List (MutFunction Nat) := PrimSpec.primFunctions ++ extraPrimFunctions
abbrev defaultPrimTables : List (MutTable Nat) := PrimSpec.primTables
abbrev defaultPrimMaps : List MutMapDecl := PrimSpec.primMaps

theorem extraPrimFunctions_allPure :
    ∀ func ∈ extraPrimFunctions, func.isMutable = false := by
  intro func hfn
  simp only [extraPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl <;> rfl

theorem defaultPrimFns_allPure :
    ∀ func ∈ defaultPrimFns, func.isMutable = false := by
  intro func hfn
  rw [defaultPrimFns, List.mem_append] at hfn
  rcases hfn with h | h
  · exact PrimSpec.primFunctions_allPure func h
  · exact extraPrimFunctions_allPure func h

theorem primFunctions_noImmutablePtrs :
    ∀ func ∈ PrimSpec.primFunctions, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [PrimSpec.primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [PrimSpec.range16, PrimSpec.pSplit16, PrimSpec.range31, PrimSpec.range32,
      PrimSpec.pAdd31, PrimSpec.pSub31, PrimSpec.pBlt31, PrimSpec.pBle31,
      PrimSpec.pU64OfField, PrimSpec.pFieldOfU64,
      PrimSpec.pU64AddC, PrimSpec.pAdd, PrimSpec.pU64SubB, PrimSpec.pSub,
      PrimSpec.pU64MulW, PrimSpec.pMul, PrimSpec.pPred, PrimSpec.pBeq,
      PrimSpec.pBlt, PrimSpec.pBle, PrimSpec.pU64DivMod, PrimSpec.pDiv, PrimSpec.pMod,
      PrimSpec.pU8Bitops, PrimSpec.pU32Bitops,
      PrimSpec.pLand32, PrimSpec.pLor32, PrimSpec.pXor32,
      PrimSpec.pLand, PrimSpec.pLor, PrimSpec.pXor,
      PrimSpec.pU64Pow2, PrimSpec.pU64ShrK, PrimSpec.pU64ShlK,
      PrimSpec.pShr, PrimSpec.pShl,
      PrimSpec.pMask8, PrimSpec.pMask16, PrimSpec.pMask32,
      PrimSpec.pCheckW8, PrimSpec.pCheckW16, PrimSpec.pCheckW32,
      PrimSpec.pU64AddWrap, PrimSpec.pU64SubWrap, PrimSpec.pU64MulWrap,
      PrimSpec.pU64ShlWrap, PrimSpec.pU64ShrWrap,
      PrimSpec.pDivMod2U32, PrimSpec.pDivMod4U32,
      PrimSpec.pDivMod2U16, PrimSpec.pDivMod4U16, PrimSpec.pMaskU8U32]

theorem extraPrimFunctions_noImmutablePtrs :
    ∀ func ∈ extraPrimFunctions, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [extraPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl
  · simp [fn_gcd, varE]
  · simp [fn_pow, trapU64E, trapAssert, seqE, varE, litE]

theorem defaultPrimFns_noImmutablePtrs :
    ∀ func ∈ defaultPrimFns, noImmutablePtrs func.body = true := by
  intro func hfn
  rw [defaultPrimFns, List.mem_append] at hfn
  rcases hfn with h | h
  · exact primFunctions_noImmutablePtrs func h
  · exact extraPrimFunctions_noImmutablePtrs func h

end IxCCAiur.Mutable
