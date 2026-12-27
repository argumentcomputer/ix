import IxCCAiur.Mutable.Rep
import IxCCAiur.Mutable.PrimSpec

set_option autoImplicit false

/-! # Perceus/FBIP Runtime, Dynamic `MutSlice` Arrays, and Pure Primitives (`IxCCAiur.Mutable.Runtime`)

Emits the Mutable Aiur runtime functions for:
- intrusive reference counting and free-list recycling (`rt_free_push`, `rt_alloc_cell`,
  `rt_rc_inc`, `rt_rc_dec`, `rt_drop_slot`, `rt_ensure_unique`);
- dynamic `MutSlice<Val>` array loop and entry helpers (`rt_arr_dec_range`, `rt_arr_copy_move`,
  `rt_arr_copy_inc`, `rt_list_len`, `rt_list_fill_inc`, `rt_arr_to_list_loop`, and all 12
  list-model `ArrOp` entry helpers `rt_arr_*`);
- pure recursive 64-bit `Nat` primitives (`p_gcd`, `p_pow`, `isMutable := false`), extending
  the 42 certified pure primitives in `IxCCAiur.Mutable.PrimSpec` under global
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

def optNoneE : MutExpr Nat := .construct optCellEnumName "None" []
def optSomeE (p : MutExpr Nat) : MutExpr Nat := .construct optCellEnumName "Some" [p]
def valNE (lo hi : MutExpr Nat) : MutExpr Nat := .construct valEnumName "N" [lo, hi]
def litU64E (n : Nat) : MutExpr Nat := valNE (litE (n % limbLimit)) (litE (n / limbLimit))
def valEE : MutExpr Nat := .construct valEnumName "E" []
def valC0E (tag : MutExpr Nat) : MutExpr Nat := .construct valEnumName "C0" [tag]
def valArr0E : MutExpr Nat := .construct valEnumName "Arr0" []
def valPE (p : MutExpr Nat) : MutExpr Nat := .construct valEnumName "P" [p]
def bodyShellE : MutExpr Nat := .construct objBodyEnumName "Shell" []
def bodyArrE (len data : MutExpr Nat) : MutExpr Nat :=
  .construct objBodyEnumName "Arr" [len, data]
def bodyCtorE (idx : Nat) (args : List (MutExpr Nat)) : MutExpr Nat :=
  .construct objBodyEnumName (bodyCtorName idx) args
def cellLiveE (rc body : MutExpr Nat) : MutExpr Nat := .construct cellEnumName "Live" [rc, body]
def cellFreeE (next : MutExpr Nat) : MutExpr Nat := .construct cellEnumName "Free" [next]

def pOptNone : MutPattern Nat := .construct optCellEnumName "None" []
def pOptSome (p : MutPattern Nat) : MutPattern Nat := .construct optCellEnumName "Some" [p]
def pValN (plo phi : MutPattern Nat) : MutPattern Nat := .construct valEnumName "N" [plo, phi]
def pValE : MutPattern Nat := .construct valEnumName "E" []
def pValC0 (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "C0" [p]
def pValArr0 : MutPattern Nat := .construct valEnumName "Arr0" []
def pValP (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "P" [p]
def pBodyShell : MutPattern Nat := .construct objBodyEnumName "Shell" []
def pBodyArr (plen pdata : MutPattern Nat) : MutPattern Nat :=
  .construct objBodyEnumName "Arr" [plen, pdata]
def pBodyCtor (idx : Nat) (ps : List (MutPattern Nat)) : MutPattern Nat :=
  .construct objBodyEnumName (bodyCtorName idx) ps
def pCellLive (rc body : MutPattern Nat) : MutPattern Nat :=
  .construct cellEnumName "Live" [rc, body]
def pCellFree (next : MutPattern Nat) : MutPattern Nat :=
  .construct cellEnumName "Free" [next]

def trapAssert (msg : String) : MutExpr Nat :=
  .assertEq { message := some msg } (litE 0) (litE 1)

def trapValE (msg : String) : MutExpr Nat := seqE (trapAssert msg) valEE
def trapOptCellE (msg : String) : MutExpr Nat := seqE (trapAssert msg) optNoneE
def trapFieldE (msg : String) : MutExpr Nat := seqE (trapAssert msg) (litE 0)
def trapU64E (msg : String) : MutExpr Nat := seqE (trapAssert msg) (.tuple [litE 0, litE 0])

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

def rtFreePushName : String := "rt_free_push"
def rtAllocCellName : String := "rt_alloc_cell"
def rtRcIncName : String := "rt_rc_inc"
def rtRcDecName : String := "rt_rc_dec"
def rtDropSlotName : String := "rt_drop_slot"
def rtEnsureUniqueName : String := "rt_ensure_unique"

def rtArrDecRangeName : String := "rt_arr_dec_range"
def rtArrCopyMoveName : String := "rt_arr_copy_move"
def rtArrCopyIncName : String := "rt_arr_copy_inc"
def rtListLenName : String := "rt_list_len"
def rtListFillIncName : String := "rt_list_fill_inc"
def rtArrToListLoopName : String := "rt_arr_to_list_loop"

def rtArrEmptyName : String := "rt_arr_empty"
def rtArrReplicateName : String := "rt_arr_replicate"
def rtArrSizeName : String := "rt_arr_size"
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

/-! ## Dynamic Body-Field Dispatch for `ObjBody` -/

/-- Generate `ObjBody::B<idx>(_f0, ..., _f{k-1}) => rt_rc_dec(fl, _f0); ...; cont`
arms for every non-nullary constructor in `ctors`. -/
def decBodyArmsAux :
    Nat → List IxCC.Lam.CtorInfo → String → MutExpr Nat → List (MutPattern Nat × MutExpr Nat)
  | _, [], _, _ => []
  | idx, info :: rest, flVar, cont =>
    if info.arity > 0 then
      let fNames := fieldPatNames info.arity
      let decs := fNames.map fun f => .call rtRcDecName [varE flVar, varE f]
      (pBodyCtor idx (fieldPats info.arity), seqExprs decs cont) ::
        decBodyArmsAux (idx + 1) rest flVar cont
    else
      decBodyArmsAux (idx + 1) rest flVar cont

def decBodyFieldsExpr (ctors : List IxCC.Lam.CtorInfo) (flVar bodyVar : String)
    (cont : MutExpr Nat) : MutExpr Nat :=
  .matchValue (varE bodyVar) (
    (pBodyShell, cont) ::
    (pBodyArr (.bind "_len") (.bind "_data"),
      seqE (.call rtArrDecRangeName [varE flVar, varE "_data", litE 0, varE "_len"]) cont) ::
    decBodyArmsAux 0 ctors flVar cont)

/-- Generate `ObjBody::B<idx>(_f0, ..., _f{k-1}) => rt_rc_inc(_f0, 1); ...; cont`
arms for every non-nullary constructor in `ctors`. -/
def incBodyArmsAux :
    Nat → List IxCC.Lam.CtorInfo → MutExpr Nat → List (MutPattern Nat × MutExpr Nat)
  | _, [], _ => []
  | idx, info :: rest, cont =>
    if info.arity > 0 then
      let fNames := fieldPatNames info.arity
      let incs := fNames.map fun f => .call rtRcIncName [varE f, litE 1]
      (pBodyCtor idx (fieldPats info.arity), seqExprs incs cont) ::
        incBodyArmsAux (idx + 1) rest cont
    else
      incBodyArmsAux (idx + 1) rest cont

def incBodyFieldsExpr (ctors : List IxCC.Lam.CtorInfo) (bodyVar : String)
    (cont : MutExpr Nat) : MutExpr Nat :=
  .matchValue (varE bodyVar) ((pBodyShell, cont) :: incBodyArmsAux 0 ctors cont)

private theorem noImmutablePtrs_decBodyArmsAux :
    ∀ (base : Nat) (ctors : List IxCC.Lam.CtorInfo) (flVar : String) (cont : MutExpr Nat),
      noImmutablePtrs cont = true →
      ∀ arm ∈ decBodyArmsAux base ctors flVar cont, noImmutablePtrs arm.2 = true
  | _, [], _, _, _, _, h => by simp [decBodyArmsAux] at h
  | idx, info :: rest, flVar, cont, hc, arm, harm => by
    unfold decBodyArmsAux at harm
    split at harm
    · rcases List.mem_cons.mp harm with rfl | hrest
      · apply noImmutablePtrs_seqExprs _ _ _ hc
        intro e he
        rw [List.mem_map] at he
        obtain ⟨f, _, rfl⟩ := he
        simp [varE]
      · exact noImmutablePtrs_decBodyArmsAux (idx + 1) rest flVar cont hc arm hrest
    · exact noImmutablePtrs_decBodyArmsAux (idx + 1) rest flVar cont hc arm harm

private theorem noImmutablePtrs_incBodyArmsAux :
    ∀ (base : Nat) (ctors : List IxCC.Lam.CtorInfo) (cont : MutExpr Nat),
      noImmutablePtrs cont = true →
      ∀ arm ∈ incBodyArmsAux base ctors cont, noImmutablePtrs arm.2 = true
  | _, [], _, _, _, h => by simp [incBodyArmsAux] at h
  | idx, info :: rest, cont, hc, arm, harm => by
    unfold incBodyArmsAux at harm
    split at harm
    · rcases List.mem_cons.mp harm with rfl | hrest
      · apply noImmutablePtrs_seqExprs _ _ _ hc
        intro e he
        rw [List.mem_map] at he
        obtain ⟨f, _, rfl⟩ := he
        simp [varE, litE]
      · exact noImmutablePtrs_incBodyArmsAux (idx + 1) rest cont hc arm hrest
    · exact noImmutablePtrs_incBodyArmsAux (idx + 1) rest cont hc arm harm

theorem noImmutablePtrs_decBodyFieldsExpr (ctors : List IxCC.Lam.CtorInfo)
    (flVar bodyVar : String) (cont : MutExpr Nat) (hc : noImmutablePtrs cont = true) :
    noImmutablePtrs (decBodyFieldsExpr ctors flVar bodyVar cont) = true := by
  simp only [decBodyFieldsExpr, noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and]
  intro arm harm
  rcases List.mem_cons.mp harm with rfl | hrest
  · exact hc
  · rcases List.mem_cons.mp hrest with rfl | hrest2
    · simp [seqE, litE, hc]
    · exact noImmutablePtrs_decBodyArmsAux 0 ctors flVar cont hc arm hrest2

theorem noImmutablePtrs_incBodyFieldsExpr (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) (cont : MutExpr Nat) (hc : noImmutablePtrs cont = true) :
    noImmutablePtrs (incBodyFieldsExpr ctors bodyVar cont) = true := by
  simp only [incBodyFieldsExpr, noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and]
  intro arm harm
  rcases List.mem_cons.mp harm with rfl | hrest
  · exact hc
  · exact noImmutablePtrs_incBodyArmsAux 0 ctors cont hc arm hrest

/-! ## Core Perceus RC & Intrusive Free-List Runtime Functions (`isMutable := true`) -/

/-- `mut fn rt_free_push(fl: &mut OptCell, p: &mut Cell) -> ()` -/
def fn_free_push : MutFunction Nat :=
  { name := rtFreePushName
    params := [(flParamName, mutOptCellTy), ("p", mutCellTy)]
    result := unitTy
    isMutable := true
    body :=
      letE "head" (.read (varE flParamName)) <|
      seqE (.write (varE "p") (cellFreeE (varE "head"))) <|
      .write (varE flParamName) (optSomeE (varE "p")) }

/-- `mut fn rt_alloc_cell(fl: &mut OptCell, body: ObjBody) -> Val` -/
def fn_alloc_cell : MutFunction Nat :=
  { name := rtAllocCellName
    params := [(flParamName, mutOptCellTy), ("body", objBodyTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (.read (varE flParamName)) [
        (pOptSome (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellFree (.bind "next"),
              seqE (.write (varE flParamName) (varE "next")) <|
              seqE (.write (varE "p") (cellLiveE (litE 1) (varE "body"))) <|
              valPE (varE "p")),
            (pCellLive .wildcard .wildcard,
              letE "q" (.alloc (cellLiveE (litE 1) (varE "body"))) <|
              valPE (varE "q"))
          ]),
        (pOptNone,
          letE "q" (.alloc (cellLiveE (litE 1) (varE "body"))) <|
          valPE (varE "q"))
      ] }

/-- `mut fn rt_rc_inc(v: Val, n: Field) -> ()` -/
def fn_rc_inc : MutFunction Nat :=
  { name := rtRcIncName
    params := [("v", valTy), ("n", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValP (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLive (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
                (.wildcard,
                  letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
                  .write (varE "p") (cellLiveE (varE "rc1") (varE "body")))
              ]),
            (pCellFree .wildcard, seqE (trapAssert "rc_inc: freed cell") unitE)
          ]),
        (.wildcard, unitE)
      ] }

/-- `mut fn rt_rc_dec(fl: &mut OptCell, v: Val) -> ()` -/
def fn_rc_dec (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  { name := rtRcDecName
    params := [(flParamName, mutOptCellTy), ("v", valTy)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValP (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLive (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_dec: zero rc") unitE),
                (.literal 1,
                  decBodyFieldsExpr ctors flParamName "body"
                    (.call rtFreePushName [varE flParamName, varE "p"])),
                (.wildcard,
                  .write (varE "p") (cellLiveE (subE (varE "rc") (litE 1)) (varE "body")))
              ]),
            (pCellFree .wildcard, seqE (trapAssert "rc_dec: freed cell") unitE)
          ]),
        (.wildcard, unitE)
      ] }

/-- `mut fn rt_drop_slot(fl: &mut OptCell, s: OptCell) -> ()` -/
def fn_drop_slot : MutFunction Nat :=
  { name := rtDropSlotName
    params := [(flParamName, mutOptCellTy), ("s", optCellTy)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (varE "s") [
        (pOptSome (.bind "p"), .call rtFreePushName [varE flParamName, varE "p"]),
        (pOptNone, unitE)
      ] }

/-- `mut fn rt_ensure_unique(fl: &mut OptCell, v: Val) -> Val`
Clones shared (`rc > 1`) array cells with a freshly allocated disjoint `&mut [Val]` slice,
and clones shared constructor cells via `incBodyFieldsExpr`. -/
def fn_ensure_unique (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  { name := rtEnsureUniqueName
    params := [(flParamName, mutOptCellTy), ("v", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "v") [
        (pValP (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLive (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, trapValE "ensure_unique: zero rc"),
                (.literal 1, valPE (varE "p")),
                (.wildcard,
                  .matchValue (varE "body") [
                    (pBodyArr (.bind "_len") (.bind "_data"),
                      letE "_new_data" (.allocSlice valEE (varE "_len")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                      .matchValue (.read (varE "p")) [
                        (pCellLive (.bind "rc1") .wildcard,
                          .matchValue (varE "rc1") [
                            (.literal 0, trapValE "ensure_unique: zero rc1"),
                            (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                            (.wildcard,
                              seqE (.write (varE "p")
                                (cellLiveE (subE (varE "rc1") (litE 1))
                                  (bodyArrE (varE "_len") (varE "_data")))) <|
                              .call rtAllocCellName
                                [varE flParamName, bodyArrE (varE "_len") (varE "_new_data")])
                          ]),
                        (pCellFree .wildcard, trapValE "ensure_unique: freed cell after inc")
                      ]),
                    (.wildcard,
                      incBodyFieldsExpr ctors "body" <|
                      .matchValue (.read (varE "p")) [
                        (pCellLive (.bind "rc1") (.bind "body1"),
                          .matchValue (varE "rc1") [
                            (.literal 0, trapValE "ensure_unique: zero rc1"),
                            (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                            (.wildcard,
                              seqE (.write (varE "p")
                                (cellLiveE (subE (varE "rc1") (litE 1)) (varE "body1"))) <|
                              .call rtAllocCellName [varE flParamName, varE "body1"])
                          ]),
                        (pCellFree .wildcard, trapValE "ensure_unique: freed cell after inc")
                      ])
                  ])
              ]),
            (pCellFree .wildcard, trapValE "ensure_unique: freed cell")
          ]),
        (.wildcard, varE "v")
      ] }

/-! ## Dynamic `MutSlice<Val>` Array Loop Helpers (`isMutable := true`) -/

/-- `mut fn rt_arr_dec_range(fl: &mut OptCell, data: &mut [Val], i: Field, stop: Field) -> ()` -/
def fn_arr_dec_range : MutFunction Nat :=
  { name := rtArrDecRangeName
    params := [(flParamName, mutOptCellTy), ("data", mutValSliceTy),
               ("i", .field), ("stop", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (.call "p_blt31" [varE "i", varE "stop"]) [
        (.literal 0, unitE),
        (.wildcard,
          letE "_elem" (.sliceRead (varE "data") (varE "i")) <|
          seqE (.call rtRcDecName [varE flParamName, varE "_elem"]) <|
          .call rtArrDecRangeName
            [varE flParamName, varE "data", addE (varE "i") (litE 1), varE "stop"])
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

/-- `mut fn rt_list_len(xs: Val, acc: Field) -> Field` -/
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
          (pValP (.bind "_p"),
            .matchValue (.read (varE "_p")) [
              (pCellLive .wildcard (.bind "_body"),
                .matchValue (varE "_body") [
                  (pBodyCtor consIdx [.wildcard, .bind "_tl"],
                    letE "_acc1" (.call "p_add31" [varE "acc", litE 1]) <|
                    .call rtListLenName [varE "_tl", varE "_acc1"]),
                  (.wildcard, trapFieldE "list_len: expected List.cons")
                ]),
              (pCellFree .wildcard, trapFieldE "list_len: freed cell")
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
          (pValP (.bind "_p"),
            .matchValue (.read (varE "_p")) [
              (pCellLive .wildcard (.bind "_body"),
                .matchValue (varE "_body") [
                  (pBodyCtor consIdx [.bind "_hd", .bind "_tl"],
                    seqE (.call rtRcIncName [varE "_hd", litE 1]) <|
                    seqE (.sliceWrite (varE "dst") (varE "i") (varE "_hd")) <|
                    .call rtListFillIncName [varE "_tl", varE "dst", addE (varE "i") (litE 1)]),
                  (.wildcard, seqE (trapAssert "list_fill_inc: expected List.cons") unitE)
                ]),
              (pCellFree .wildcard, seqE (trapAssert "list_fill_inc: freed cell") unitE)
            ]),
          (.wildcard, seqE (trapAssert "list_fill_inc: expected List") unitE)
        ] }

/-- `mut fn rt_arr_to_list_loop(fl: &mut OptCell, data: &mut [Val], i: Field, acc: Val) -> Val`
Walks `data` backwards from `i = len` down to `0`, mirroring `HeapModel.PhysState.allocListStep`. -/
def fn_arr_to_list_loop (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrToListLoopName
    params := [(flParamName, mutOptCellTy), ("data", mutValSliceTy),
               ("i", .field), ("acc", valTy)]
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
              (.call rtAllocCellName [varE flParamName, bodyCtorE consIdx [varE "_elem", varE "acc"]]) <|
            .call rtArrToListLoopName [varE flParamName, varE "data", varE "_i1", varE "_node"])
        ] }

/-! ## Dynamic `MutSlice<Val>` Array Entry Helpers (`isMutable := true`) -/

/-- Clamp a 64-bit `(xLo, xHi)` natural against a `< 2^31` single-`Field` bound `lenVar`:
returns `min x len < 2^31`. -/
private def clampU64ToLenE (xLo xHi lenVar : String) : MutExpr Nat :=
  .matchValue (.call "p_blt" [varE xLo, varE xHi, varE lenVar, litE 0]) [
    (.literal 1, varE xLo),
    (.wildcard, varE lenVar)
  ]

/-- `mut fn rt_arr_empty(cap: Val) -> Val` -/
def fn_arr_empty : MutFunction Nat :=
  { name := rtArrEmptyName
    params := [("cap", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "cap") [
        (pValN .wildcard .wildcard, valArr0E),
        (.wildcard, trapValE "arr_empty: expected Nat capacity")
      ] }

/-- `mut fn rt_arr_replicate(fl: &mut OptCell, n: Val, v: Val) -> Val`
Matches `HeapModel.simHeap_replicate_one_opt_backward` (`n = 1`) and
`HeapModel.simHeap_replicate_opt_backward` (`n > 1`). -/
def fn_arr_replicate : MutFunction Nat :=
  { name := rtArrReplicateName
    params := [(flParamName, mutOptCellTy), ("n", valTy), ("v", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "n") [
        (pValN (.bind "_n_lo") (.bind "_n_hi"),
          .matchValue (varE "_n_hi") [
            (.literal 0,
              seqE (.call "p_range31" [varE "_n_lo"]) <|
              .matchValue (varE "_n_lo") [
                (.literal 0,
                  seqE (.call rtRcDecName [varE flParamName, varE "v"]) valArr0E),
                (.literal 1,
                  letE "_data" (.allocSlice (varE "v") (litE 1)) <|
                  .call rtAllocCellName [varE flParamName, bodyArrE (litE 1) (varE "_data")]),
                (.wildcard,
                  seqE (.call rtRcIncName [varE "v", subE (varE "_n_lo") (litE 1)]) <|
                  letE "_data" (.allocSlice (varE "v") (varE "_n_lo")) <|
                  .call rtAllocCellName [varE flParamName, bodyArrE (varE "_n_lo") (varE "_data")])
              ]),
            (.wildcard, trapValE "arr_replicate: count >= 2^31")
          ]),
        (.wildcard, trapValE "arr_replicate: expected Nat count")
      ] }

/-- `mut fn rt_arr_size(a: Val) -> Val` -/
def fn_arr_size : MutFunction Nat :=
  { name := rtArrSizeName
    params := [("a", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pValArr0, valNE (litE 0) (litE 0)),
        (pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArr (.bind "_len") .wildcard, valNE (varE "_len") (litE 0)),
                (.wildcard, trapValE "arr_size: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_size: freed cell")
          ]),
        (.wildcard, trapValE "arr_size: expected Array")
      ] }

/-- `mut fn rt_arr_get(a: Val, idx: Val) -> Val` (O(1) borrowed element read). -/
def fn_arr_get : MutFunction Nat :=
  { name := rtArrGetName
    params := [("a", valTy), ("idx", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArr (.bind "_len") (.bind "_data"),
                  .matchValue (varE "idx") [
                    (pValN (.bind "_i_lo") (.bind "_i_hi"),
                      .matchValue (varE "_i_hi") [
                        (.literal 0,
                          .matchValue (.call "p_blt31" [varE "_i_lo", varE "_len"]) [
                            (.literal 1, .sliceRead (varE "_data") (varE "_i_lo")),
                            (.wildcard, trapValE "arr_get: index out of bounds")
                          ]),
                        (.wildcard, trapValE "arr_get: index out of bounds")
                      ]),
                    (.wildcard, trapValE "arr_get: expected Nat index")
                  ]),
                (.wildcard, trapValE "arr_get: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_get: freed cell")
          ]),
        (pValArr0, trapValE "arr_get: index out of bounds on empty array"),
        (.wildcard, trapValE "arr_get: expected Array")
      ] }

/-- `mut fn rt_arr_set(fl: &mut OptCell, a: Val, idx: Val, v: Val) -> Val`
O(1) in-place update when `rc == 1` (`simHeap_placeInPlace_backward`), and copy-on-write with
pre-alloc decrement when `rc > 1` (`simHeap_set_cow_decFirst_backward`). -/
def fn_arr_set : MutFunction Nat :=
  { name := rtArrSetName
    params := [(flParamName, mutOptCellTy), ("a", valTy), ("idx", valTy), ("v", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive (.bind "_rc") (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArr (.bind "_len") (.bind "_data"),
                  .matchValue (varE "idx") [
                    (pValN (.bind "_i_lo") (.bind "_i_hi"),
                      .matchValue (varE "_i_hi") [
                        (.literal 0,
                          .matchValue (.call "p_blt31" [varE "_i_lo", varE "_len"]) [
                            (.literal 1,
                              .matchValue (varE "_rc") [
                                (.literal 0, trapValE "arr_set: zero rc"),
                                (.literal 1,
                                  letE "_old" (.sliceRead (varE "_data") (varE "_i_lo")) <|
                                  seqE (.sliceWrite (varE "_data") (varE "_i_lo") (varE "v")) <|
                                  seqE (.call rtRcDecName [varE flParamName, varE "_old"]) <|
                                  valPE (varE "_p")),
                                (.wildcard,
                                  letE "_new_data" (.allocSlice valEE (varE "_len")) <|
                                  seqE (.call rtArrCopyIncName
                                    [varE "_data", varE "_new_data", litE 0, varE "_i_lo", litE 0]) <|
                                  seqE (.call rtArrCopyIncName
                                    [varE "_data", varE "_new_data",
                                     addE (varE "_i_lo") (litE 1), varE "_len",
                                     addE (varE "_i_lo") (litE 1)]) <|
                                  seqE (.sliceWrite (varE "_new_data") (varE "_i_lo") (varE "v")) <|
                                  seqE (.call rtRcDecName [varE flParamName, varE "a"]) <|
                                  .call rtAllocCellName
                                    [varE flParamName, bodyArrE (varE "_len") (varE "_new_data")])
                              ]),
                            (.wildcard, trapValE "arr_set: index out of bounds")
                          ]),
                        (.wildcard, trapValE "arr_set: index out of bounds")
                      ]),
                    (.wildcard, trapValE "arr_set: expected Nat index")
                  ]),
                (.wildcard, trapValE "arr_set: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_set: freed cell")
          ]),
        (pValArr0, trapValE "arr_set: index out of bounds on empty array"),
        (.wildcard, trapValE "arr_set: expected Array")
      ] }

/-- `mut fn rt_arr_push(fl: &mut OptCell, a: Val, v: Val) -> Val`
Amortized O(1) in-place push with 2× geometric growth when `rc == 1`
(`simHeap_placeInPlace_backward`), capacity-4 initial slice on `Arr0`
(`simHeap_push_empty_opt_backward`), and CoW when `rc > 1`
(`simHeap_push_cow_decFirst_backward`). -/
def fn_arr_push : MutFunction Nat :=
  { name := rtArrPushName
    params := [(flParamName, mutOptCellTy), ("a", valTy), ("v", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pValArr0,
          letE "_data" (.allocSlice valEE (litE 4)) <|
          seqE (.sliceWrite (varE "_data") (litE 0) (varE "v")) <|
          .call rtAllocCellName [varE flParamName, bodyArrE (litE 1) (varE "_data")]),
        (pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive (.bind "_rc") (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArr (.bind "_len") (.bind "_data"),
                  .matchValue (varE "_rc") [
                    (.literal 0, trapValE "arr_push: zero rc"),
                    (.literal 1,
                      letE "_len1" (.call "p_add31" [varE "_len", litE 1]) <|
                      letE "_cap" (.sliceLen (varE "_data")) <|
                      .matchValue (.call "p_blt31" [varE "_len", varE "_cap"]) [
                        (.literal 1,
                          seqE (.sliceWrite (varE "_data") (varE "_len") (varE "v")) <|
                          seqE (.write (varE "_p")
                            (cellLiveE (litE 1) (bodyArrE (varE "_len1") (varE "_data")))) <|
                          valPE (varE "_p")),
                        (.wildcard,
                          letE "_new_cap" (.call "p_add31" [varE "_cap", varE "_cap"]) <|
                          letE "_new_data" (.allocSlice valEE (varE "_new_cap")) <|
                          seqE (.call rtArrCopyMoveName
                            [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                          seqE (.sliceWrite (varE "_new_data") (varE "_len") (varE "v")) <|
                          seqE (.write (varE "_p")
                            (cellLiveE (litE 1) (bodyArrE (varE "_len1") (varE "_new_data")))) <|
                          valPE (varE "_p"))
                      ]),
                    (.wildcard,
                      letE "_len1" (.call "p_add31" [varE "_len", litE 1]) <|
                      letE "_new_data" (.allocSlice valEE (varE "_len1")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                      seqE (.sliceWrite (varE "_new_data") (varE "_len") (varE "v")) <|
                      seqE (.call rtRcDecName [varE flParamName, varE "a"]) <|
                      .call rtAllocCellName
                        [varE flParamName, bodyArrE (varE "_len1") (varE "_new_data")])
                  ]),
                (.wildcard, trapValE "arr_push: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_push: freed cell")
          ]),
        (.wildcard, trapValE "arr_push: expected Array")
      ] }

/-- `mut fn rt_arr_pop(fl: &mut OptCell, a: Val) -> Val`
O(1) in-place pop when `rc == 1` (`simHeap_placeInPlace_backward`), releases cell and returns
`Arr0` when `len ≤ 1` (`simHeap_placeEmpty_backward`), and CoW when `rc > 1`
(`simHeap_pop_cow_decFirst_backward`). -/
def fn_arr_pop : MutFunction Nat :=
  { name := rtArrPopName
    params := [(flParamName, mutOptCellTy), ("a", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (varE "a") [
        (pValArr0, valArr0E),
        (pValP (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLive (.bind "_rc") (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArr (.bind "_len") (.bind "_data"),
                  .matchValue (varE "_len") [
                    (.literal 0,
                      seqE (.call rtRcDecName [varE flParamName, varE "a"]) valArr0E),
                    (.literal 1,
                      seqE (.call rtRcDecName [varE flParamName, varE "a"]) valArr0E),
                    (.wildcard,
                      .matchValue (varE "_rc") [
                        (.literal 0, trapValE "arr_pop: zero rc"),
                        (.literal 1,
                          letE "_len1" (subE (varE "_len") (litE 1)) <|
                          letE "_last" (.sliceRead (varE "_data") (varE "_len1")) <|
                          seqE (.sliceWrite (varE "_data") (varE "_len1") valEE) <|
                          seqE (.write (varE "_p")
                            (cellLiveE (litE 1) (bodyArrE (varE "_len1") (varE "_data")))) <|
                          seqE (.call rtRcDecName [varE flParamName, varE "_last"]) <|
                          valPE (varE "_p")),
                        (.wildcard,
                          letE "_len1" (subE (varE "_len") (litE 1)) <|
                          letE "_new_data" (.allocSlice valEE (varE "_len1")) <|
                          seqE (.call rtArrCopyIncName
                            [varE "_data", varE "_new_data", litE 0, varE "_len1", litE 0]) <|
                          seqE (.call rtRcDecName [varE flParamName, varE "a"]) <|
                          .call rtAllocCellName
                            [varE flParamName, bodyArrE (varE "_len1") (varE "_new_data")])
                      ])
                  ]),
                (.wildcard, trapValE "arr_pop: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_pop: freed cell")
          ]),
        (.wildcard, trapValE "arr_pop: expected Array")
      ] }

/-- `mut fn rt_arr_append(fl: &mut OptCell, a: Val, b: Val) -> Val`
Consumes `a` and reads `b` (`arrSig .append`), matching `simHeap_placeCopy_backward`
(`rc_inc` elements, `rt_alloc_cell`, then `rt_rc_dec(fl, a)`). -/
def fn_arr_append : MutFunction Nat :=
  { name := rtArrAppendName
    params := [(flParamName, mutOptCellTy), ("a", valTy), ("b", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (.tuple [varE "a", varE "b"]) [
        (.tuple [pValArr0, pValArr0], valArr0E),
        (.tuple [pValArr0, pValP (.bind "_pb")],
          .matchValue (.read (varE "_pb")) [
            (pCellLive .wildcard (.bind "_bodyB"),
              .matchValue (varE "_bodyB") [
                (pBodyArr (.bind "_lenB") (.bind "_dataB"),
                  .matchValue (varE "_lenB") [
                    (.literal 0, valArr0E),
                    (.wildcard,
                      letE "_new_data" (.allocSlice valEE (varE "_lenB")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_dataB", varE "_new_data", litE 0, varE "_lenB", litE 0]) <|
                      .call rtAllocCellName
                        [varE flParamName, bodyArrE (varE "_lenB") (varE "_new_data")])
                  ]),
                (.wildcard, trapValE "arr_append: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_append: freed cell")
          ]),
        (.tuple [pValP (.bind "_pa"), pValArr0],
          .matchValue (.read (varE "_pa")) [
            (pCellLive .wildcard (.bind "_bodyA"),
              .matchValue (varE "_bodyA") [
                (pBodyArr (.bind "_lenA") (.bind "_dataA"),
                  .matchValue (varE "_lenA") [
                    (.literal 0,
                      seqE (.call rtRcDecName [varE flParamName, varE "a"]) valArr0E),
                    (.wildcard,
                      letE "_new_data" (.allocSlice valEE (varE "_lenA")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_dataA", varE "_new_data", litE 0, varE "_lenA", litE 0]) <|
                      letE "_res"
                        (.call rtAllocCellName
                          [varE flParamName, bodyArrE (varE "_lenA") (varE "_new_data")]) <|
                      seqE (.call rtRcDecName [varE flParamName, varE "a"]) <|
                      varE "_res")
                  ]),
                (.wildcard, trapValE "arr_append: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_append: freed cell")
          ]),
        (.tuple [pValP (.bind "_pa"), pValP (.bind "_pb")],
          .matchValue (.read (varE "_pa")) [
            (pCellLive .wildcard (.bind "_bodyA"),
              .matchValue (varE "_bodyA") [
                (pBodyArr (.bind "_lenA") (.bind "_dataA"),
                  .matchValue (.read (varE "_pb")) [
                    (pCellLive .wildcard (.bind "_bodyB"),
                      .matchValue (varE "_bodyB") [
                        (pBodyArr (.bind "_lenB") (.bind "_dataB"),
                          letE "_lenT" (.call "p_add31" [varE "_lenA", varE "_lenB"]) <|
                          .matchValue (varE "_lenT") [
                            (.literal 0,
                              seqE (.call rtRcDecName [varE flParamName, varE "a"]) valArr0E),
                            (.wildcard,
                              letE "_new_data" (.allocSlice valEE (varE "_lenT")) <|
                              seqE (.call rtArrCopyIncName
                                [varE "_dataA", varE "_new_data", litE 0, varE "_lenA", litE 0]) <|
                              seqE (.call rtArrCopyIncName
                                [varE "_dataB", varE "_new_data", litE 0, varE "_lenB",
                                 varE "_lenA"]) <|
                              letE "_res"
                                (.call rtAllocCellName
                                  [varE flParamName, bodyArrE (varE "_lenT") (varE "_new_data")]) <|
                              seqE (.call rtRcDecName [varE flParamName, varE "a"]) <|
                              varE "_res")
                          ]),
                        (.wildcard, trapValE "arr_append: expected Array")
                      ]),
                    (pCellFree .wildcard, trapValE "arr_append: freed cell")
                  ]),
                (.wildcard, trapValE "arr_append: expected Array")
              ]),
            (pCellFree .wildcard, trapValE "arr_append: freed cell")
          ]),
        (.wildcard, trapValE "arr_append: expected Array pair")
      ] }

/-- `mut fn rt_arr_extract(fl: &mut OptCell, a: Val, start: Val, stop: Val) -> Val`
Reads `a` (consumes nothing) and matches `IxCC.Src.ArraySpec.extractList` for all 64-bit
`start`/`stop` bounds. -/
def fn_arr_extract : MutFunction Nat :=
  { name := rtArrExtractName
    params := [(flParamName, mutOptCellTy), ("a", valTy), ("start", valTy), ("stop", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (.tuple [varE "start", varE "stop"]) [
        (.tuple [pValN (.bind "_s_lo") (.bind "_s_hi"), pValN (.bind "_e_lo") (.bind "_e_hi")],
          .matchValue (varE "a") [
            (pValArr0, valArr0E),
            (pValP (.bind "_p"),
              .matchValue (.read (varE "_p")) [
                (pCellLive .wildcard (.bind "_body"),
                  .matchValue (varE "_body") [
                    (pBodyArr (.bind "_len") (.bind "_data"),
                      letE "_start" (clampU64ToLenE "_s_lo" "_s_hi" "_len") <|
                      letE "_stop" (clampU64ToLenE "_e_lo" "_e_hi" "_len") <|
                      .matchValue (.call "p_blt31" [varE "_start", varE "_stop"]) [
                        (.literal 0, valArr0E),
                        (.wildcard,
                          letE "_out_len" (subE (varE "_stop") (varE "_start")) <|
                          letE "_new_data" (.allocSlice valEE (varE "_out_len")) <|
                          seqE (.call rtArrCopyIncName
                            [varE "_data", varE "_new_data",
                             varE "_start", varE "_stop", litE 0]) <|
                          .call rtAllocCellName
                            [varE flParamName, bodyArrE (varE "_out_len") (varE "_new_data")])
                      ]),
                    (.wildcard, trapValE "arr_extract: expected Array")
                  ]),
                (pCellFree .wildcard, trapValE "arr_extract: freed cell")
              ]),
            (.wildcard, trapValE "arr_extract: expected Array")
          ]),
        (.wildcard, trapValE "arr_extract: expected Nat bounds")
      ] }

/-- `mut fn rt_arr_copy_slice(fl: &mut OptCell, src: Val, src_off: Val, dst: Val, dst_off: Val, len: Val) -> Val`
Reads `src` and consumes `dst` (`arrSig .copySlice`), matching `IxCC.Src.ArraySpec.copySliceList`
and `simHeap_placeCopy_backward` / `simHeap_placeEmpty_backward` for all 64-bit offsets/lengths
(including extending `dst` when `min dstOff dstLen + min len (srcLen - srcOff) > dstLen`). -/
def fn_arr_copy_slice : MutFunction Nat :=
  { name := rtArrCopySliceName
    params := [(flParamName, mutOptCellTy), ("src", valTy), ("src_off", valTy),
               ("dst", valTy), ("dst_off", valTy), ("len", valTy)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (.tuple [varE "src_off", varE "dst_off", varE "len"]) [
        (.tuple [pValN (.bind "_so_lo") (.bind "_so_hi"),
                 pValN (.bind "_do_lo") (.bind "_do_hi"),
                 pValN (.bind "_l_lo") (.bind "_l_hi")],
          .matchValue (.tuple [varE "src", varE "dst"]) [
            (.tuple [pValArr0, pValArr0], valArr0E),
            (.tuple [pValArr0, pValP (.bind "_pd")],
              .matchValue (.read (varE "_pd")) [
                (pCellLive .wildcard (.bind "_bodyD"),
                  .matchValue (varE "_bodyD") [
                    (pBodyArr (.bind "_dst_len") (.bind "_dst_data"),
                      .matchValue (varE "_dst_len") [
                        (.literal 0,
                          seqE (.call rtRcDecName [varE flParamName, varE "dst"]) valArr0E),
                        (.wildcard,
                          letE "_new_data" (.allocSlice valEE (varE "_dst_len")) <|
                          seqE (.call rtArrCopyIncName
                            [varE "_dst_data", varE "_new_data", litE 0, varE "_dst_len", litE 0]) <|
                          letE "_res"
                            (.call rtAllocCellName
                              [varE flParamName, bodyArrE (varE "_dst_len") (varE "_new_data")]) <|
                          seqE (.call rtRcDecName [varE flParamName, varE "dst"]) <|
                          varE "_res")
                      ]),
                    (.wildcard, trapValE "arr_copy_slice: expected Array dst")
                  ]),
                (pCellFree .wildcard, trapValE "arr_copy_slice: freed dst cell")
              ]),
            (.tuple [pValP (.bind "_ps"), pValArr0],
              .matchValue (.read (varE "_ps")) [
                (pCellLive .wildcard (.bind "_bodyS"),
                  .matchValue (varE "_bodyS") [
                    (pBodyArr (.bind "_src_len") (.bind "_src_data"),
                      letE "_s0" (clampU64ToLenE "_so_lo" "_so_hi" "_src_len") <|
                      letE "_avail" (subE (varE "_src_len") (varE "_s0")) <|
                      letE "_n" (clampU64ToLenE "_l_lo" "_l_hi" "_avail") <|
                      .matchValue (varE "_n") [
                        (.literal 0, valArr0E),
                        (.wildcard,
                          letE "_new_data" (.allocSlice valEE (varE "_n")) <|
                          seqE (.call rtArrCopyIncName
                            [varE "_src_data", varE "_new_data",
                             varE "_s0", addE (varE "_s0") (varE "_n"), litE 0]) <|
                          .call rtAllocCellName
                            [varE flParamName, bodyArrE (varE "_n") (varE "_new_data")])
                      ]),
                    (.wildcard, trapValE "arr_copy_slice: expected Array src")
                  ]),
                (pCellFree .wildcard, trapValE "arr_copy_slice: freed src cell")
              ]),
            (.tuple [pValP (.bind "_ps"), pValP (.bind "_pd")],
              .matchValue (.read (varE "_ps")) [
                (pCellLive .wildcard (.bind "_bodyS"),
                  .matchValue (varE "_bodyS") [
                    (pBodyArr (.bind "_src_len") (.bind "_src_data"),
                      .matchValue (.read (varE "_pd")) [
                        (pCellLive .wildcard (.bind "_bodyD"),
                          .matchValue (varE "_bodyD") [
                            (pBodyArr (.bind "_dst_len") (.bind "_dst_data"),
                              letE "_s0" (clampU64ToLenE "_so_lo" "_so_hi" "_src_len") <|
                              letE "_avail" (subE (varE "_src_len") (varE "_s0")) <|
                              letE "_n" (clampU64ToLenE "_l_lo" "_l_hi" "_avail") <|
                              letE "_d0" (clampU64ToLenE "_do_lo" "_do_hi" "_dst_len") <|
                              letE "_mid_end" (.call "p_add31" [varE "_d0", varE "_n"]) <|
                              letE "_out_len"
                                (.matchValue (.call "p_blt31" [varE "_mid_end", varE "_dst_len"]) [
                                  (.literal 1, varE "_dst_len"),
                                  (.wildcard, varE "_mid_end")
                                ]) <|
                              .matchValue (varE "_out_len") [
                                (.literal 0,
                                  seqE (.call rtRcDecName [varE flParamName, varE "dst"]) valArr0E),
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
                                    (.call rtAllocCellName
                                      [varE flParamName,
                                       bodyArrE (varE "_out_len") (varE "_new_data")]) <|
                                  seqE (.call rtRcDecName [varE flParamName, varE "dst"]) <|
                                  varE "_res")
                              ]),
                            (.wildcard, trapValE "arr_copy_slice: expected Array dst")
                          ]),
                        (pCellFree .wildcard, trapValE "arr_copy_slice: freed dst cell")
                      ]),
                    (.wildcard, trapValE "arr_copy_slice: expected Array src")
                  ]),
                (pCellFree .wildcard, trapValE "arr_copy_slice: freed src cell")
              ]),
            (.wildcard, trapValE "arr_copy_slice: expected Array src and dst")
          ]),
        (.wildcard, trapValE "arr_copy_slice: expected Nat offsets and len")
      ] }

/-- `mut fn rt_arr_of_list(fl: &mut OptCell, xs: Val) -> Val` -/
def fn_arr_of_list (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrOfListName
    params := [(flParamName, mutOptCellTy), ("xs", valTy)]
    result := valTy
    isMutable := true
    body :=
      match listInfo with
      | none => trapValE "arr_of_list: unpinned List constructors"
      | some _ =>
        letE "_len" (.call rtListLenName [varE "xs", litE 0]) <|
        .matchValue (varE "_len") [
          (.literal 0, valArr0E),
          (.wildcard,
            letE "_data" (.allocSlice valEE (varE "_len")) <|
            seqE (.call rtListFillIncName [varE "xs", varE "_data", litE 0]) <|
            .call rtAllocCellName [varE flParamName, bodyArrE (varE "_len") (varE "_data")])
        ] }

/-- `mut fn rt_arr_to_list(fl: &mut OptCell, a: Val) -> Val` -/
def fn_arr_to_list (listInfo : Option (Nat × Nat)) : MutFunction Nat :=
  { name := rtArrToListName
    params := [(flParamName, mutOptCellTy), ("a", valTy)]
    result := valTy
    isMutable := true
    body :=
      match listInfo with
      | none => trapValE "arr_to_list: unpinned List constructors"
      | some (nilIdx, _) =>
        .matchValue (varE "a") [
          (pValArr0, valC0E (litE nilIdx)),
          (pValP (.bind "_p"),
            .matchValue (.read (varE "_p")) [
              (pCellLive .wildcard (.bind "_body"),
                .matchValue (varE "_body") [
                  (pBodyArr (.bind "_len") (.bind "_data"),
                    .call rtArrToListLoopName
                      [varE flParamName, varE "_data", varE "_len", valC0E (litE nilIdx)]),
                  (.wildcard, trapValE "arr_to_list: expected Array")
                ]),
              (pCellFree .wildcard, trapValE "arr_to_list: freed cell")
            ]),
          (.wildcard, trapValE "arr_to_list: expected Array")
        ] }

/-! ## Complete Runtime Function Inventory & Structural Proofs -/

/-- All 24 Perceus RC, free-list, and dynamic `MutSlice<Val>` array runtime helpers
(6 core Perceus + 6 loop helpers + 12 `ArrOp` entry helpers). -/
def runtimeFunctions (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) : List (MutFunction Nat) :=
  [ fn_free_push, fn_alloc_cell, fn_rc_inc, fn_rc_dec ctors, fn_drop_slot, fn_ensure_unique ctors,
    fn_arr_dec_range, fn_arr_copy_move, fn_arr_copy_inc,
    fn_list_len listInfo, fn_list_fill_inc listInfo, fn_arr_to_list_loop listInfo,
    fn_arr_empty, fn_arr_replicate, fn_arr_size, fn_arr_get, fn_arr_set, fn_arr_push,
    fn_arr_pop, fn_arr_append, fn_arr_extract, fn_arr_copy_slice,
    fn_arr_of_list listInfo, fn_arr_to_list listInfo ]

theorem runtimeFunctions_allMutable (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) :
    ∀ func ∈ runtimeFunctions ctors listInfo, func.isMutable = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem noImmutablePtrs_clampU64ToLenE (xLo xHi lenVar : String) :
    noImmutablePtrs (clampU64ToLenE xLo xHi lenVar) = true := by
  simp [clampU64ToLenE, varE, litE]

theorem runtimeFunctions_noImmutablePtrs (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat) := none) :
    ∀ func ∈ runtimeFunctions ctors listInfo, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fn_free_push, letE, seqE, varE, cellFreeE, optSomeE]
  · simp [fn_alloc_cell, letE, seqE, varE, litE, cellLiveE, valPE]
  · simp [fn_rc_inc, letE, seqE, trapAssert, varE, litE, cellLiveE, unitE]
  · simp [fn_rc_dec, seqE, trapAssert, varE, litE, subE, cellLiveE, unitE,
      noImmutablePtrs_decBodyFieldsExpr]
  · simp [fn_drop_slot, varE, unitE]
  · simp [fn_ensure_unique, letE, seqE, trapValE, trapAssert, varE, litE, subE, cellLiveE,
      bodyArrE, valPE, valEE, noImmutablePtrs_incBodyFieldsExpr]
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
      simp [fn_arr_to_list_loop, letE, seqE, varE, litE, subE, bodyCtorE]
  · simp [fn_arr_empty, trapValE, trapAssert, seqE, varE, litE, valArr0E, valEE]
  · simp [fn_arr_replicate, letE, seqE, trapValE, trapAssert, varE, litE, subE,
      bodyArrE, valArr0E, valEE]
  · simp [fn_arr_size, trapValE, trapAssert, seqE, varE, litE, valNE, valEE]
  · simp [fn_arr_get, trapValE, trapAssert, seqE, varE, litE, valEE]
  · simp [fn_arr_set, letE, seqE, trapValE, trapAssert, varE, litE, addE,
      bodyArrE, valPE, valEE]
  · simp [fn_arr_push, letE, seqE, trapValE, trapAssert, varE, litE,
      cellLiveE, bodyArrE, valPE, valEE]
  · simp [fn_arr_pop, letE, seqE, trapValE, trapAssert, varE, litE, subE,
      cellLiveE, bodyArrE, valPE, valArr0E, valEE]
  · simp [fn_arr_append, letE, seqE, trapValE, trapAssert, varE, litE,
      bodyArrE, valArr0E, valEE]
  · simp [fn_arr_extract, letE, seqE, trapValE, trapAssert, varE, litE, subE,
      bodyArrE, valArr0E, valEE, noImmutablePtrs_clampU64ToLenE]
  · simp [fn_arr_copy_slice, letE, seqE, trapValE, trapAssert, varE, litE, addE, subE,
      bodyArrE, valArr0E, valEE, noImmutablePtrs_clampU64ToLenE]
  · cases listInfo with
    | none => simp [fn_arr_of_list, trapValE, trapAssert, seqE, litE, valEE]
    | some p => simp [fn_arr_of_list, letE, seqE, varE, litE, bodyArrE, valArr0E, valEE]
  · cases listInfo with
    | none => simp [fn_arr_to_list, trapValE, trapAssert, seqE, litE, valEE]
    | some p =>
      simp [fn_arr_to_list, trapValE, trapAssert, seqE, varE, litE, valC0E, valEE]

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PrimSpec.range16, PrimSpec.pSplit16, PrimSpec.range31, PrimSpec.range32,
      PrimSpec.pAdd31, PrimSpec.pSub31, PrimSpec.pBlt31, PrimSpec.pBle31,
      PrimSpec.pU64OfField, PrimSpec.pFieldOfU64,
      PrimSpec.pU64AddC, PrimSpec.pAdd, PrimSpec.pU64SubB, PrimSpec.pSub,
      PrimSpec.pU64MulW, PrimSpec.pMul, PrimSpec.pPred, PrimSpec.pBeq,
      PrimSpec.pBlt, PrimSpec.pBle, PrimSpec.pU64DivMod, PrimSpec.pDiv, PrimSpec.pMod,
      PrimSpec.pU8Bitops, PrimSpec.pU32Bitops, PrimSpec.pLand, PrimSpec.pLor, PrimSpec.pXor,
      PrimSpec.pU64Pow2, PrimSpec.pShr, PrimSpec.pShl,
      PrimSpec.pMask8, PrimSpec.pMask16, PrimSpec.pMask32,
      PrimSpec.pCheckW8, PrimSpec.pCheckW16, PrimSpec.pCheckW32,
      PrimSpec.pU64AddWrap, PrimSpec.pU64SubWrap, PrimSpec.pU64MulWrap,
      PrimSpec.pU64ShlWrap, PrimSpec.pU64ShrWrap]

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
