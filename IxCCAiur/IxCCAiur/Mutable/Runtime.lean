import IxCCAiur.Mutable.Rep
import IxCCAiur.Mutable.PrimSpec

set_option autoImplicit false

/-! # Perceus/FBIP Runtime and Primitive Helpers (`IxCCAiur.Mutable.Runtime`)

Emits the Mutable Aiur runtime functions for intrusive reference counting and
free-list recycling (every heap helper has `isMutable := true, noMemoize := false`),
and re-exports the certified pure `no_memoize` 31-bit arithmetic primitive helpers,
tables, and maps from `IxCCAiur.Mutable.PrimSpec`.

Zero immutable heap operations (`.store`/`.load`) and zero memoized functions
appear anywhere in `runtimeFunctions` or `primFunctions`.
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
def valNE (n : MutExpr Nat) : MutExpr Nat := .construct valEnumName "N" [n]
def valEE : MutExpr Nat := .construct valEnumName "E" []
def valC0E (tag : MutExpr Nat) : MutExpr Nat := .construct valEnumName "C0" [tag]
def valPE (p : MutExpr Nat) : MutExpr Nat := .construct valEnumName "P" [p]
def bodyShellE : MutExpr Nat := .construct objBodyEnumName "Shell" []
def bodyCtorE (idx : Nat) (args : List (MutExpr Nat)) : MutExpr Nat :=
  .construct objBodyEnumName (bodyCtorName idx) args
def cellLiveE (rc body : MutExpr Nat) : MutExpr Nat := .construct cellEnumName "Live" [rc, body]
def cellFreeE (next : MutExpr Nat) : MutExpr Nat := .construct cellEnumName "Free" [next]

def pOptNone : MutPattern Nat := .construct optCellEnumName "None" []
def pOptSome (p : MutPattern Nat) : MutPattern Nat := .construct optCellEnumName "Some" [p]
def pValN (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "N" [p]
def pValE : MutPattern Nat := .construct valEnumName "E" []
def pValC0 (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "C0" [p]
def pValP (p : MutPattern Nat) : MutPattern Nat := .construct valEnumName "P" [p]
def pBodyShell : MutPattern Nat := .construct objBodyEnumName "Shell" []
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
  .matchValue (varE bodyVar) ((pBodyShell, cont) :: decBodyArmsAux 0 ctors flVar cont)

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
  · exact noImmutablePtrs_decBodyArmsAux 0 ctors flVar cont hc arm hrest

theorem noImmutablePtrs_incBodyFieldsExpr (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) (cont : MutExpr Nat) (hc : noImmutablePtrs cont = true) :
    noImmutablePtrs (incBodyFieldsExpr ctors bodyVar cont) = true := by
  simp only [incBodyFieldsExpr, noImmutablePtrs_matchValue, varE, noImmutablePtrs_var, true_and]
  intro arm harm
  rcases List.mem_cons.mp harm with rfl | hrest
  · exact hc
  · exact noImmutablePtrs_incBodyArmsAux 0 ctors cont hc arm hrest

/-! ## Perceus RC & Intrusive Free-List Runtime Functions (`isMutable := true`) -/

/-- `mut fn rt_free_push(fl: &mut OptCell, p: &mut Cell) -> ()` -/
def fn_free_push : MutFunction Nat :=
  { name := rtFreePushName
    params := [(flParamName, mutOptCellTy), ("p", mutCellTy)]
    result := unitTy
    isMutable := true
    noMemoize := false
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
    noMemoize := false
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
    noMemoize := false
    body :=
      .matchValue (varE "v") [
        (pValP (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLive (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
                (.wildcard,
                  letE "rc1" (.call "p_add" [varE "rc", varE "n"]) <|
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
    noMemoize := false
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
    noMemoize := false
    body :=
      .matchValue (varE "s") [
        (pOptSome (.bind "p"), .call rtFreePushName [varE flParamName, varE "p"]),
        (pOptNone, unitE)
      ] }

/-- `mut fn rt_ensure_unique(fl: &mut OptCell, v: Val) -> Val` -/
def fn_ensure_unique (ctors : List IxCC.Lam.CtorInfo) : MutFunction Nat :=
  { name := rtEnsureUniqueName
    params := [(flParamName, mutOptCellTy), ("v", valTy)]
    result := valTy
    isMutable := true
    noMemoize := false
    body :=
      .matchValue (varE "v") [
        (pValP (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLive (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, trapValE "ensure_unique: zero rc"),
                (.literal 1, valPE (varE "p")),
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
              ]),
            (pCellFree .wildcard, trapValE "ensure_unique: freed cell")
          ]),
        (.wildcard, varE "v")
      ] }

/-- All 6 Perceus RC & free-list runtime helpers for constructor table `ctors`. -/
def runtimeFunctions (ctors : List IxCC.Lam.CtorInfo) : List (MutFunction Nat) :=
  [fn_free_push, fn_alloc_cell, fn_rc_inc, fn_rc_dec ctors, fn_drop_slot, fn_ensure_unique ctors]

theorem runtimeFunctions_allPushLog (ctors : List IxCC.Lam.CtorInfo) :
    ∀ func ∈ runtimeFunctions ctors, func.isMutable = true ∨ func.noMemoize = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl

theorem runtimeFunctions_noImmutablePtrs (ctors : List IxCC.Lam.CtorInfo) :
    ∀ func ∈ runtimeFunctions ctors, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [fn_free_push, letE, seqE, varE, cellFreeE, optSomeE]
  · simp [fn_alloc_cell, letE, seqE, varE, litE, cellLiveE, valPE]
  · simp [fn_rc_inc, letE, seqE, trapAssert, varE, litE, cellLiveE, unitE]
  · simp [fn_rc_dec, seqE, trapAssert, varE, litE, subE, cellLiveE, unitE,
      noImmutablePtrs_decBodyFieldsExpr]
  · simp [fn_drop_slot, varE, unitE]
  · simp [fn_ensure_unique, seqE, trapValE, trapAssert, varE, litE, subE, cellLiveE, valPE,
      valEE, noImmutablePtrs_incBodyFieldsExpr]

/-! ## Default Pure `no_memoize` Primitive Helpers (`PrimSpec`) -/

abbrev primFunctions : List (MutFunction Nat) := PrimSpec.primFunctions
abbrev defaultPrimFns : List (MutFunction Nat) := PrimSpec.primFunctions
abbrev defaultPrimTables : List (MutTable Nat) := PrimSpec.primTables
abbrev defaultPrimMaps : List MutMapDecl := PrimSpec.primMaps

theorem primFunctions_allPushLog :
    ∀ func ∈ PrimSpec.primFunctions, func.isMutable = true ∨ func.noMemoize = true :=
  fun func hfn => Or.inr (PrimSpec.primFunctions_allNoMemo func hfn).2

theorem primFunctions_noImmutablePtrs :
    ∀ func ∈ PrimSpec.primFunctions, noImmutablePtrs func.body = true := by
  intro func hfn
  simp only [PrimSpec.primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [PrimSpec.range31, PrimSpec.pAdd, PrimSpec.pSub, PrimSpec.pMul, PrimSpec.pPred,
      PrimSpec.pBeq, PrimSpec.pBle, PrimSpec.pBlt, PrimSpec.pDiv, PrimSpec.pMod]

end IxCCAiur.Mutable
