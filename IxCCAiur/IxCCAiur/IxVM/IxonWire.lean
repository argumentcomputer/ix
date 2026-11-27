import IxCCAiur.IxVM.Wire
import IxCK.Kernel.Checker

/-! # Pure First-Order Ixon v5 Codec, RoleTable & AssumptionTree (`IxCCAiur.IxVM.IxonWire`)

Pure, total, Mathlib-free, first-order Ixon v5 constant decoder/serializer,
pure list-based `RoleTable` decoder & well-formedness validator, pure
`AssumptionTree` Merkle verifier, and direct `WConstant → Ix.Kernel` lowering.

## Design
* **Zero `EStateM` / `GetM` / `StateM` closures**: every parser returns a
  monomorphic parse-result structure over `Wire.ByteList`, avoiding the ANF
  defunctionalization blowup of monadic `Ixon.deConstant`.
* **Zero `Std.HashMap` / `Std.HashSet` / `USize` / `Array`**: all lookup tables
  (`sharing`, `refs`, `univs`, `RoleTable` bindings, assumption-tree leaves) use
  pure lists and structural recursion with explicit byte/step fuel.
* **Zero `Nat` literals `≥ 2^56`**: 64-bit TagN payloads use split `(lo32, hi32)`
  32-bit words via `Wire.parseTagN{0,2,4}`.
* **Exact wire fidelity**: matches `IxCK/Ixon/Codec.lean`,
  `IxCK/Kernel/Ixon/RoleTable.lean`, `IxVM/IxVM/Source/KernelRoleSpec.lean`,
  `IxVM/IxVM/Source/KernelRoles.lean`, and `IxVM/IxVM/Source/KernelClaim.lean`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.IxonWire

open Ix.Kernel
open IxCCAiur.IxVM.Wire

/-! ## Section 1: Monomorphic Ixon v5 Wire AST -/

/-- Monomorphic list of `ByteList`s (32-byte addresses, leaves, etc.). -/
inductive ByteListList where
  | nil
  | cons (head : ByteList) (tail : ByteListList)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 universe term. -/
inductive WUniv where
  | zero
  | succ (u : WUniv)
  | max (a b : WUniv)
  | imax (a b : WUniv)
  | var (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 expression term. -/
inductive WExpr where
  | sort (uIdx : Nat)
  | var (bvar : Nat)
  | ref (refIdx : Nat) (univIdxs : NatList)
  | recur (recIdx : Nat) (univIdxs : NatList)
  | prj (typeRefIdx : Nat) (fieldIdx : Nat) (val : WExpr)
  | str (blobRefIdx : Nat)
  | nat (blobRefIdx : Nat)
  | app (fn arg : WExpr)
  | lam (ty body : WExpr)
  | all (ty body : WExpr)
  | letE (nonDep : Bool) (modeCode : Nat) (ty val body : WExpr)
  | share (idx : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order definition kind (`0 = defn`, `1 = opaq`, `2 = thm`). -/
inductive WDefKind where
  | defn | opaq | thm
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order definition safety (`0 = unsaf`, `1 = safe`, `2 = part`). -/
inductive WDefSafety where
  | unsaf | safe | part
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 definition record. -/
structure WDef where
  kind : WDefKind
  safety : WDefSafety
  assertsCode : Nat
  lvls : Nat
  typ : WExpr
  value : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 recursor rule. -/
structure WRecRule where
  fields : Nat
  rhs : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 recursor record. -/
structure WRec where
  k : Bool
  isUnsafe : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  typ : WExpr
  rules : List WRecRule
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 axiom record. -/
structure WAxiom where
  isUnsafe : Bool
  lvls : Nat
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 quotient record. -/
structure WQuot where
  kind : Ix.Kernel.QuotKind
  lvls : Nat
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 constructor record. -/
structure WCtor where
  isUnsafe : Bool
  lvls : Nat
  cidx : Nat
  params : Nat
  fields : Nat
  listedModes : Bool
  fieldModes : NatList
  typ : WExpr
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 inductive record. -/
structure WInd where
  isUnsafe : Bool
  lvls : Nat
  params : Nat
  indices : Nat
  typ : WExpr
  ctors : List WCtor
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 mutual-block member. -/
inductive WMutConst where
  | defn (d : WDef)
  | indc (i : WInd)
  | recr (r : WRec)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 constant-info payload. -/
inductive WConstInfo where
  | defn (d : WDef)
  | recr (r : WRec)
  | axio (a : WAxiom)
  | quot (q : WQuot)
  | cPrj (idx cidx : Nat) (block : ByteList)
  | rPrj (idx : Nat) (block : ByteList)
  | iPrj (idx : Nat) (block : ByteList)
  | dPrj (idx : Nat) (block : ByteList)
  | muts (members : List WMutConst)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 binder-data node. -/
inductive WBinderNode where
  | never (modeCode : Nat)
  | zero (modeCode : Nat)
  | ifAllZero (params : NatList) (modeCode : Nat)
  | share (variant : Nat)
  | undecided (modeCode : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 binder-data block. -/
structure WBinderBlock where
  shared : Bool
  index : Nat
  variant : Nat
  nodes : List WBinderNode
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First-order Ixon v5 top-level constant record. -/
structure WConstant where
  info : WConstInfo
  sharing : List WExpr
  refs : List ByteList
  univs : List WUniv
  binders : List WBinderBlock
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Section 2: Small List & TagN Helpers -/

/-- Reverse-append for `NatList`. -/
def natListRevAppend : NatList → NatList → NatList
  | .nil, acc => acc
  | .cons x xs, acc => natListRevAppend xs (.cons x acc)

/-- Reverse a `NatList`. -/
def natListReverse (xs : NatList) : NatList :=
  natListRevAppend xs .nil

/-- Convert a `NatList` to a `List Nat`. -/
def natListToList : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: natListToList xs

/-- Length of a `NatList`. -/
def natListLen : NatList → Nat
  | .nil => 0
  | .cons _ xs => Nat.succ (natListLen xs)

/-- Direct structural equality on `NatList` (nested 1-arg `match`, zero `match_1` wildcard closures). -/
def natListEq (xs ys : NatList) : Bool :=
  match xs with
  | .nil =>
    match ys with
    | .nil => true
    | .cons _ _ => false
  | .cons a as =>
    match ys with
    | .nil => false
    | .cons b bs =>
      match Nat.beq a b with
      | true => natListEq as bs
      | false => false

/-- Check membership in a `ByteListList`. -/
def byteListInList (target : ByteList) : ByteListList → Bool
  | .nil => false
  | .cons h t =>
    match byteListEq target h with
    | true => true
    | false => byteListInList target t

/-- Append two `ByteListList`s. -/
def byteListListAppend : ByteListList → ByteListList → ByteListList
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (byteListListAppend xs ys)

/-- Check membership of a `ByteList` in a `List ByteList`. -/
def memByteList (target : ByteList) : List ByteList → Bool
  | [] => false
  | h :: t => byteListEq target h || memByteList target t

/-- Check that all `ByteList`s in a list are pairwise distinct. -/
def nodupByteLists : List ByteList → Bool
  | [] => true
  | h :: t => !memByteList h t && nodupByteLists t

/-- Read a `TagN(0)` integer guaranteed to fit in 32 bits (`hi32 == 0`). -/
structure ParseSmallNat where
  ok : Bool
  val : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse a `TagN(0)` index/count `< 2^32`. -/
def parseTagN0Small (s : ByteList) : ParseSmallNat :=
  let t := parseTagN0 s
  if t.ok && t.hi32 == 0 then
    { ok := true, val := t.lo32, rest := t.rest }
  else
    { ok := false, val := 0, rest := s }

/-- Parse `count` small `TagN(0)` values into a `NatList`. -/
structure ParseNatList where
  ok : Bool
  vals : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseTagN0ListAux (acc : NatList) : Nat → ByteList → ParseNatList
  | 0, s => { ok := true, vals := natListReverse acc, rest := s }
  | n + 1, s =>
    let p := parseTagN0Small s
    if p.ok then parseTagN0ListAux (.cons p.val acc) n p.rest
    else { ok := false, vals := .nil, rest := s }

def parseTagN0List (n : Nat) (s : ByteList) : ParseNatList :=
  parseTagN0ListAux .nil n s

/-! ## Section 3: First-Order Ixon v5 Decoders -/

/-- Add `k` `.succ` layers outside `base`. -/
def wUnivAddSucc : Nat → WUniv → WUniv
  | 0, base => base
  | k + 1, base => .succ (wUnivAddSucc k base)

/-- Parse result for `WUniv`. -/
structure ParseWUniv where
  ok : Bool
  val : WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- First-order structurally recursive Ixon v5 universe decoder (`IxCK/Ixon/Codec.lean:473-498`). -/
def parseWUnivFuel : Nat → ByteList → ParseWUniv
  | 0, s => { ok := false, val := .zero, rest := s }
  | fuel + 1, s =>
    let fail : ParseWUniv := { ok := false, val := .zero, rest := s }
    let t := parseTagN2 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => fail
    | true =>
      match t.flag with
      | 0 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := true, val := .zero, rest := t.rest }
        | false =>
          let base := parseWUnivFuel fuel t.rest
          match base.ok with
          | true => { ok := true, val := wUnivAddSucc t.lo32 base.val, rest := base.rest }
          | false => fail
      | 1 =>
        let a := parseWUnivFuel fuel t.rest
        match a.ok with
        | false => fail
        | true =>
          let b := parseWUnivFuel fuel a.rest
          match b.ok with
          | true => { ok := true, val := .max a.val b.val, rest := b.rest }
          | false => fail
      | 2 =>
        let a := parseWUnivFuel fuel t.rest
        match a.ok with
        | false => fail
        | true =>
          let b := parseWUnivFuel fuel a.rest
          match b.ok with
          | true => { ok := true, val := .imax a.val b.val, rest := b.rest }
          | false => fail
      | 3 => { ok := true, val := .var t.lo32, rest := t.rest }
      | _ => fail

/-- Parse result for `WExpr`. -/
structure ParseWExpr where
  ok : Bool
  val : WExpr
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Parse result for a list of `WExpr`. -/
structure ParseWExprList where
  ok : Bool
  vals : List WExpr
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Fold a binder telescope `binders` (outer-to-inner) around `body`. -/
def foldWLam : List WExpr → WExpr → WExpr
  | [], body => body
  | ty :: rest, body => .lam ty (foldWLam rest body)

/-- Fold a forall telescope `binders` (outer-to-inner) around `body`. -/
def foldWAll : List WExpr → WExpr → WExpr
  | [], body => body
  | ty :: rest, body => .all ty (foldWAll rest body)

/-- Fold an application spine `args` (left-to-right) onto `base`. -/
def foldWApp : WExpr → List WExpr → WExpr
  | base, [] => base
  | base, a :: rest => foldWApp (.app base a) rest

/-- True iff `e` is `.app`. -/
def wExprIsApp : WExpr → Bool
  | .app _ _ => true
  | _ => false

/-- True iff `e` is `.lam`. -/
def wExprIsLam : WExpr → Bool
  | .lam _ _ => true
  | _ => false

/-- True iff `e` is `.all`. -/
def wExprIsAll : WExpr → Bool
  | .all _ _ => true
  | _ => false

mutual

/-- First-order structurally recursive Ixon v5 expression decoder (`IxCK/Ixon/Codec.lean:783-848`). -/
def parseWExprFuel : Nat → ByteList → ParseWExpr
  | 0, s => { ok := false, val := .sort 0, rest := s }
  | fuel + 1, s =>
    let t := parseTagN4 s
    match t.ok && Nat.beq t.hi32 0 with
    | false => { ok := false, val := .sort 0, rest := s }
    | true =>
      match t.flag with
      | 0 => { ok := true, val := .sort t.lo32, rest := t.rest }
      | 1 => { ok := true, val := .var t.lo32, rest := t.rest }
      | 2 =>
        let pRef := parseTagN0Small t.rest
        match pRef.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pUs := parseTagN0List t.lo32 pRef.rest
          match pUs.ok with
          | true => { ok := true, val := .ref pRef.val pUs.vals, rest := pUs.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 3 =>
        let pRec := parseTagN0Small t.rest
        match pRec.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pUs := parseTagN0List t.lo32 pRec.rest
          match pUs.ok with
          | true => { ok := true, val := .recur pRec.val pUs.vals, rest := pUs.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 4 =>
        let pTy := parseTagN0Small t.rest
        match pTy.ok with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let pVal := parseWExprFuel fuel pTy.rest
          match pVal.ok with
          | true => { ok := true, val := .prj pTy.val t.lo32 pVal.val, rest := pVal.rest }
          | false => { ok := false, val := .sort 0, rest := s }
      | 5 => { ok := true, val := .str t.lo32, rest := t.rest }
      | 6 => { ok := true, val := .nat t.lo32, rest := t.rest }
      | 7 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false =>
          let pBase := parseWExprFuel fuel t.rest
          match pBase.ok && !wExprIsApp pBase.val with
          | false => { ok := false, val := .sort 0, rest := s }
          | true =>
            let pArgs := parseWExprListFuel fuel t.lo32 pBase.rest
            match pArgs.ok with
            | true => { ok := true, val := foldWApp pBase.val pArgs.vals, rest := pArgs.rest }
            | false => { ok := false, val := .sort 0, rest := s }
      | 8 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false =>
          let pBinders := parseWExprListFuel fuel t.lo32 t.rest
          match pBinders.ok with
          | false => { ok := false, val := .sort 0, rest := s }
          | true =>
            let pBody := parseWExprFuel fuel pBinders.rest
            match pBody.ok && !wExprIsLam pBody.val with
            | false => { ok := false, val := .sort 0, rest := s }
            | true => { ok := true, val := foldWLam pBinders.vals pBody.val, rest := pBody.rest }
      | 9 =>
        match Nat.beq t.lo32 0 with
        | true => { ok := false, val := .sort 0, rest := s }
        | false =>
          let pBinders := parseWExprListFuel fuel t.lo32 t.rest
          match pBinders.ok with
          | false => { ok := false, val := .sort 0, rest := s }
          | true =>
            let pBody := parseWExprFuel fuel pBinders.rest
            match pBody.ok && !wExprIsAll pBody.val with
            | false => { ok := false, val := .sort 0, rest := s }
            | true => { ok := true, val := foldWAll pBinders.vals pBody.val, rest := pBody.rest }
      | 10 =>
        match Nat.blt t.lo32 16 with
        | false => { ok := false, val := .sort 0, rest := s }
        | true =>
          let nonDep := Nat.beq (t.lo32 % 2) 1
          let modeCode := t.lo32 / 2
          let pTy := parseWExprFuel fuel t.rest
          match pTy.ok with
          | false => { ok := false, val := .sort 0, rest := s }
          | true =>
            let pVal := parseWExprFuel fuel pTy.rest
            match pVal.ok with
            | false => { ok := false, val := .sort 0, rest := s }
            | true =>
              let pBody := parseWExprFuel fuel pVal.rest
              match pBody.ok with
              | true => { ok := true, val := .letE nonDep modeCode pTy.val pVal.val pBody.val, rest := pBody.rest }
              | false => { ok := false, val := .sort 0, rest := s }
      | 11 => { ok := true, val := .share t.lo32, rest := t.rest }
      | _ => { ok := false, val := .sort 0, rest := s }

/-- Parse `count` expressions sequentially under shared recursion fuel. -/
def parseWExprListFuel : Nat → Nat → ByteList → ParseWExprList
  | _, 0, s => { ok := true, vals := [], rest := s }
  | 0, _ + 1, s => { ok := false, vals := [], rest := s }
  | fuel + 1, n + 1, s =>
    let pHead := parseWExprFuel fuel s
    match pHead.ok with
    | false => { ok := false, vals := [], rest := s }
    | true =>
      let pTail := parseWExprListFuel fuel n pHead.rest
      match pTail.ok with
      | true => { ok := true, vals := pHead.val :: pTail.vals, rest := pTail.rest }
      | false => { ok := false, vals := [], rest := s }

end

/-- Valid `DefAsserts` 4-bit code (`IxCK/Ixon/Types/Modes.lean:354-365`): `{0, 1, 2, 4, 5, 6}`. -/
def validDefAssertsCode (c : Nat) : Bool :=
  c == 0 || c == 1 || c == 2 || c == 4 || c == 5 || c == 6

/-- Valid `AllMode` 5-bit code (`IxCK/Ixon/Types/Modes.lean:167-171`): `< 32` and `c % 8 != 7`. -/
def validAllModeCode (c : Nat) : Bool :=
  c < 32 && c % 8 != 7

/-- Parse result for `WDef`. -/
structure ParseWDef where
  ok : Bool
  val : WDef
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWDef (fuel : Nat) (s : ByteList) : ParseWDef :=
  let fail : ParseWDef := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok with
  | false => fail
  | true =>
    let b := pFlags.val
    let kindCode := (b / 4) % 4
    let safetyCode := b % 4
    let assertsCode := b / 16
    match Nat.ble kindCode 2 && Nat.ble safetyCode 2 && validDefAssertsCode assertsCode with
    | false => fail
    | true =>
      let kind : WDefKind := match kindCode with | 0 => .defn | 1 => .opaq | _ => .thm
      let safety : WDefSafety := match safetyCode with | 0 => .unsaf | 1 => .safe | _ => .part
      let pLvls := parseTagN0Small pFlags.rest
      match pLvls.ok with
      | false => fail
      | true =>
        let pTyp := parseWExprFuel fuel pLvls.rest
        match pTyp.ok with
        | false => fail
        | true =>
          let pVal := parseWExprFuel fuel pTyp.rest
          match pVal.ok with
          | false => fail
          | true =>
            { ok := true
              val := { kind, safety, assertsCode, lvls := pLvls.val, typ := pTyp.val, value := pVal.val }
              rest := pVal.rest }

structure ParseWRecRules where
  ok : Bool
  vals : List WRecRule
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRecRules (fuel : Nat) : Nat → ByteList → ParseWRecRules
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWRecRules := { ok := false, vals := [], rest := s }
    let pFields := parseTagN0Small s
    match pFields.ok with
    | false => fail
    | true =>
      let pRhs := parseWExprFuel fuel pFields.rest
      match pRhs.ok with
      | false => fail
      | true =>
        let pRest := parseWRecRules fuel n pRhs.rest
        match pRest.ok with
        | false => fail
        | true =>
          { ok := true, vals := { fields := pFields.val, rhs := pRhs.val } :: pRest.vals, rest := pRest.rest }

structure ParseWRec where
  ok : Bool
  val : WRec
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWRec (fuel : Nat) (s : ByteList) : ParseWRec :=
  let fail : ParseWRec := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let k := Nat.beq (pFlags.val % 2) 1
    let isUnsafe := Nat.beq ((pFlags.val / 2) % 2) 1
    let pLvls := parseTagN0Small pFlags.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let pMotives := parseTagN0Small pIndices.rest
          match pMotives.ok with
          | false => fail
          | true =>
            let pMinors := parseTagN0Small pMotives.rest
            match pMinors.ok with
            | false => fail
            | true =>
              let pTyp := parseWExprFuel fuel pMinors.rest
              match pTyp.ok with
              | false => fail
              | true =>
                let pNumRules := parseTagN0Small pTyp.rest
                match pNumRules.ok with
                | false => fail
                | true =>
                  let pRules := parseWRecRules fuel pNumRules.val pNumRules.rest
                  match pRules.ok with
                  | false => fail
                  | true =>
                    { ok := true
                      val := {
                        k, isUnsafe, lvls := pLvls.val, params := pParams.val,
                        indices := pIndices.val, motives := pMotives.val,
                        minors := pMinors.val, typ := pTyp.val, rules := pRules.vals
                      }
                      rest := pRules.rest }

structure ParseWAxiom where
  ok : Bool
  val : WAxiom
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWAxiom (fuel : Nat) (s : ByteList) : ParseWAxiom :=
  let fail : ParseWAxiom := { ok := false, val := default, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pTyp := parseWExprFuel fuel pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true
          val := { isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val, typ := pTyp.val }
          rest := pTyp.rest }

structure ParseWQuot where
  ok : Bool
  val : WQuot
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWQuot (fuel : Nat) (s : ByteList) : ParseWQuot :=
  let fail : ParseWQuot := { ok := false, val := default, rest := s }
  let pK := parseU8 s
  match pK.ok && Nat.ble pK.val 3 with
  | false => fail
  | true =>
    let kind : Ix.Kernel.QuotKind :=
      match pK.val with
      | 0 => .type
      | 1 => .ctor
      | 2 => .lift
      | _ => .ind
    let pLvls := parseTagN0Small pK.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pTyp := parseWExprFuel fuel pLvls.rest
      match pTyp.ok with
      | false => fail
      | true =>
        { ok := true, val := { kind, lvls := pLvls.val, typ := pTyp.val }, rest := pTyp.rest }

structure ParseFieldModes where
  ok : Bool
  anyShared : Bool
  modes : NatList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseFieldModesAux (acc : NatList) (anyShared : Bool) : Nat → ByteList → ParseFieldModes
  | 0, s => { ok := anyShared, anyShared, modes := natListReverse acc, rest := s }
  | n + 1, s =>
    let p := parseU8 s
    match p.ok && Nat.ble p.val 1 with
    | false => { ok := false, anyShared := false, modes := .nil, rest := s }
    | true => parseFieldModesAux (.cons p.val acc) (anyShared || Nat.beq p.val 1) n p.rest

structure ParseWCtor where
  ok : Bool
  val : WCtor
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtor (fuel : Nat) (s : ByteList) : ParseWCtor :=
  let fail : ParseWCtor := { ok := false, val := default, rest := s }
  let pFlags := parseU8 s
  match pFlags.ok && Nat.ble pFlags.val 3 with
  | false => fail
  | true =>
    let isUnsafe := Nat.beq (pFlags.val % 2) 1
    let listedModes := Nat.beq ((pFlags.val / 2) % 2) 1
    let pLvls := parseTagN0Small pFlags.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pCidx := parseTagN0Small pLvls.rest
      match pCidx.ok with
      | false => fail
      | true =>
        let pParams := parseTagN0Small pCidx.rest
        match pParams.ok with
        | false => fail
        | true =>
          let pFields := parseTagN0Small pParams.rest
          match pFields.ok with
          | false => fail
          | true =>
            let pModes : ParseFieldModes :=
              match listedModes with
              | true => parseFieldModesAux .nil false pFields.val pFields.rest
              | false => { ok := true, anyShared := false, modes := .nil, rest := pFields.rest }
            match pModes.ok with
            | false => fail
            | true =>
              let pTyp := parseWExprFuel fuel pModes.rest
              match pTyp.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe, lvls := pLvls.val, cidx := pCidx.val,
                    params := pParams.val, fields := pFields.val,
                    listedModes, fieldModes := pModes.modes, typ := pTyp.val
                  }
                  rest := pTyp.rest }

structure ParseWCtors where
  ok : Bool
  vals : List WCtor
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWCtors (fuel : Nat) : Nat → ByteList → ParseWCtors
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWCtors := { ok := false, vals := [], rest := s }
    let pC := parseWCtor fuel s
    match pC.ok with
    | false => fail
    | true =>
      let pRest := parseWCtors fuel n pC.rest
      match pRest.ok with
      | false => fail
      | true => { ok := true, vals := pC.val :: pRest.vals, rest := pRest.rest }

structure ParseWInd where
  ok : Bool
  val : WInd
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWInd (fuel : Nat) (s : ByteList) : ParseWInd :=
  let fail : ParseWInd := { ok := false, val := default, rest := s }
  let pU := parseU8 s
  match pU.ok && Nat.ble pU.val 1 with
  | false => fail
  | true =>
    let pLvls := parseTagN0Small pU.rest
    match pLvls.ok with
    | false => fail
    | true =>
      let pParams := parseTagN0Small pLvls.rest
      match pParams.ok with
      | false => fail
      | true =>
        let pIndices := parseTagN0Small pParams.rest
        match pIndices.ok with
        | false => fail
        | true =>
          let pTyp := parseWExprFuel fuel pIndices.rest
          match pTyp.ok with
          | false => fail
          | true =>
            let pNumCtors := parseTagN0Small pTyp.rest
            match pNumCtors.ok with
            | false => fail
            | true =>
              let pCtors := parseWCtors fuel pNumCtors.val pNumCtors.rest
              match pCtors.ok with
              | false => fail
              | true =>
                { ok := true
                  val := {
                    isUnsafe := Nat.beq pU.val 1, lvls := pLvls.val,
                    params := pParams.val, indices := pIndices.val,
                    typ := pTyp.val, ctors := pCtors.vals
                  }
                  rest := pCtors.rest }

structure ParseWMutConsts where
  ok : Bool
  vals : List WMutConst
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWMutConsts (fuel : Nat) : Nat → ByteList → ParseWMutConsts
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWMutConsts := { ok := false, vals := [], rest := s }
    let pTag := parseU8 s
    match pTag.ok with
    | false => fail
    | true =>
      match pTag.val with
      | 0 =>
        let pD := parseWDef fuel pTag.rest
        match pD.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pD.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .defn pD.val :: pRest.vals, rest := pRest.rest }
      | 1 =>
        let pI := parseWInd fuel pTag.rest
        match pI.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pI.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .indc pI.val :: pRest.vals, rest := pRest.rest }
      | 2 =>
        let pR := parseWRec fuel pTag.rest
        match pR.ok with
        | false => fail
        | true =>
          let pRest := parseWMutConsts fuel n pR.rest
          match pRest.ok with
          | false => fail
          | true => { ok := true, vals := .recr pR.val :: pRest.vals, rest := pRest.rest }
      | _ => fail

structure ParseWConstInfo where
  ok : Bool
  val : WConstInfo
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWConstFlag13 (fuel tag : Nat) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, rest := s }
  match tag with
  | 0 =>
    let p := parseWDef fuel s
    match p.ok with
    | true => { ok := true, val := .defn p.val, rest := p.rest }
    | false => fail
  | 1 =>
    let p := parseWRec fuel s
    match p.ok with
    | true => { ok := true, val := .recr p.val, rest := p.rest }
    | false => fail
  | 2 =>
    let p := parseWAxiom fuel s
    match p.ok with
    | true => { ok := true, val := .axio p.val, rest := p.rest }
    | false => fail
  | 3 =>
    let p := parseWQuot fuel s
    match p.ok with
    | true => { ok := true, val := .quot p.val, rest := p.rest }
    | false => fail
  | 4 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pCidx := parseTagN0Small pIdx.rest
      match pCidx.ok with
      | false => fail
      | true =>
        let pBlk := parseAddrBytes pCidx.rest
        match pBlk.ok with
        | true => { ok := true, val := .cPrj pIdx.val pCidx.val pBlk.addrBytes, rest := pBlk.rest }
        | false => fail
  | 5 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrBytes pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .rPrj pIdx.val pBlk.addrBytes, rest := pBlk.rest }
      | false => fail
  | 6 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrBytes pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .iPrj pIdx.val pBlk.addrBytes, rest := pBlk.rest }
      | false => fail
  | 7 =>
    let pIdx := parseTagN0Small s
    match pIdx.ok with
    | false => fail
    | true =>
      let pBlk := parseAddrBytes pIdx.rest
      match pBlk.ok with
      | true => { ok := true, val := .dPrj pIdx.val pBlk.addrBytes, rest := pBlk.rest }
      | false => fail
  | _ => fail

def parseWConstInfo (fuel : Nat) (s : ByteList) : ParseWConstInfo :=
  let fail : ParseWConstInfo := { ok := false, val := default, rest := s }
  let t := parseTagN4 s
  match t.ok && Nat.beq t.hi32 0 with
  | false => fail
  | true =>
    match t.flag with
    | 12 =>
      -- FLAG_MUTS (0xC)
      let pMuts := parseWMutConsts fuel t.lo32 t.rest
      match pMuts.ok with
      | true => { ok := true, val := .muts pMuts.vals, rest := pMuts.rest }
      | false => fail
    | 13 =>
      -- FLAG (0xD)
      parseWConstFlag13 fuel t.lo32 t.rest
    | _ => fail

structure ParseAddrList where
  ok : Bool
  vals : List ByteList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseAddrList : Nat → ByteList → ParseAddrList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pA := parseAddrBytes s
    if !pA.ok then { ok := false, vals := [], rest := s }
    else
      let pRest := parseAddrList n pA.rest
      if pRest.ok then { ok := true, vals := pA.addrBytes :: pRest.vals, rest := pRest.rest }
      else { ok := false, vals := [], rest := s }

structure ParseWUnivList where
  ok : Bool
  vals : List WUniv
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWUnivList (fuel : Nat) : Nat → ByteList → ParseWUnivList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pU := parseWUnivFuel fuel s
    if !pU.ok then { ok := false, vals := [], rest := s }
    else
      let pRest := parseWUnivList fuel n pU.rest
      if pRest.ok then { ok := true, vals := pU.val :: pRest.vals, rest := pRest.rest }
      else { ok := false, vals := [], rest := s }

structure ParseWBinderNode where
  ok : Bool
  val : WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNode (s : ByteList) : ParseWBinderNode :=
  let fail : ParseWBinderNode := { ok := false, val := .never 0, rest := s }
  let pB := parseU8 s
  match pB.ok with
  | false => fail
  | true =>
    match Nat.beq pB.val 3 with
    | true =>
      let pV := parseTagN0Small pB.rest
      match pV.ok with
      | true => { ok := true, val := .share pV.val, rest := pV.rest }
      | false => fail
    | false =>
      let modeCode := pB.val / 8
      let tag := pB.val % 8
      match validAllModeCode modeCode with
      | false => fail
      | true =>
        match tag with
        | 0 => { ok := true, val := .never modeCode, rest := pB.rest }
        | 1 => { ok := true, val := .zero modeCode, rest := pB.rest }
        | 2 =>
          let pCnt := parseTagN0Small pB.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pPs := parseTagN0List pCnt.val pCnt.rest
            match pPs.ok with
            | true => { ok := true, val := .ifAllZero pPs.vals modeCode, rest := pPs.rest }
            | false => fail
        | 4 => { ok := true, val := .undecided modeCode, rest := pB.rest }
        | _ => fail

structure ParseWBinderNodeList where
  ok : Bool
  vals : List WBinderNode
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderNodeList : Nat → ByteList → ParseWBinderNodeList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWBinderNodeList := { ok := false, vals := [], rest := s }
    let pN := parseWBinderNode s
    match pN.ok with
    | false => fail
    | true =>
      let pRest := parseWBinderNodeList n pN.rest
      match pRest.ok with
      | true => { ok := true, vals := pN.val :: pRest.vals, rest := pRest.rest }
      | false => fail

structure ParseWBinderBlockList where
  ok : Bool
  vals : List WBinderBlock
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseWBinderBlockList : Nat → ByteList → ParseWBinderBlockList
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let fail : ParseWBinderBlockList := { ok := false, vals := [], rest := s }
    let pShared := parseU8 s
    match pShared.ok && Nat.ble pShared.val 1 with
    | false => fail
    | true =>
      let pIdx := parseTagN0Small pShared.rest
      match pIdx.ok with
      | false => fail
      | true =>
        let pVar := parseTagN0Small pIdx.rest
        match pVar.ok with
        | false => fail
        | true =>
          let pCnt := parseTagN0Small pVar.rest
          match pCnt.ok with
          | false => fail
          | true =>
            let pNodes := parseWBinderNodeList pCnt.val pCnt.rest
            match pNodes.ok with
            | false => fail
            | true =>
              let pRest := parseWBinderBlockList n pNodes.rest
              match pRest.ok with
              | false => fail
              | true =>
                let blk : WBinderBlock := {
                  shared := Nat.beq pShared.val 1, index := pIdx.val,
                  variant := pVar.val, nodes := pNodes.vals
                }
                { ok := true, vals := blk :: pRest.vals, rest := pRest.rest }

/-- Parse one complete canonical Ixon v5 `WConstant`, rejecting trailing bytes
(explicit 2-arm `match` — zero `if !p.ok` default-arm chains). -/
def parseWConstantExact (bs : ByteList) : Option WConstant :=
  let fuel := Nat.succ (byteListLen bs)
  let pInfo := parseWConstInfo fuel bs
  match pInfo.ok with
  | false => none
  | true =>
    let pNumShare := parseTagN0Small pInfo.rest
    match pNumShare.ok with
    | false => none
    | true =>
      let pSharing := parseWExprListFuel fuel pNumShare.val pNumShare.rest
      match pSharing.ok with
      | false => none
      | true =>
        let pNumRefs := parseTagN0Small pSharing.rest
        match pNumRefs.ok with
        | false => none
        | true =>
          let pRefs := parseAddrList pNumRefs.val pNumRefs.rest
          match pRefs.ok with
          | false => none
          | true =>
            let pNumUnivs := parseTagN0Small pRefs.rest
            match pNumUnivs.ok with
            | false => none
            | true =>
              let pUnivs := parseWUnivList fuel pNumUnivs.val pNumUnivs.rest
              match pUnivs.ok with
              | false => none
              | true =>
                let pNumBinders := parseTagN0Small pUnivs.rest
                match pNumBinders.ok with
                | false => none
                | true =>
                  let pBinders := parseWBinderBlockList pNumBinders.val pNumBinders.rest
                  match pBinders.ok with
                  | false => none
                  | true =>
                    match pBinders.rest with
                    | .nil =>
                      some {
                        info := pInfo.val
                        sharing := pSharing.vals
                        refs := pRefs.vals
                        univs := pUnivs.vals
                        binders := pBinders.vals
                      }
                    | .cons _ _ => none

/-! ## Section 4: First-Order Canonical Serializers (`TagN`, `WExpr`, `WBinderBlock`, Projections) -/

/-- Prepend `k` little-endian bytes of `v` onto `rest`. -/
def prependTrimmedLE : Nat → Nat → ByteList → ByteList
  | 0, _, rest => rest
  | k + 1, v, rest => .cons (v % 256) (prependTrimmedLE k (v / 256) rest)

/-- Compute the header byte `(flag * shift + payload) % 256` (top-level, zero local closure). -/
def tagNHdr (flag shift payload : Nat) : Nat :=
  (flag * shift + payload) % 256

/-- Encode a `< 2^32` TagN value for fixed `(f, flag, r1, r2, r3, r4)` into `rest`. -/
def prependTagNSmall (f flag v r1 r2 r3 r4 : Nat) (rest : ByteList) : ByteList :=
  let shift := match f with | 0 => 256 | 2 => 64 | _ => 16
  let lead := shift / 2
  let mbit := shift / 4
  match Nat.blt v r1 with
  | true => .cons (tagNHdr flag shift v) rest
  | false =>
    match Nat.blt v r2 with
    | true =>
      let off := v - r1
      .cons (tagNHdr flag shift (lead + off / 256)) (.cons (off % 256) rest)
    | false =>
      match Nat.blt v r3 with
      | true => .cons (tagNHdr flag shift (lead + mbit)) (prependTrimmedLE 2 (v - r2) rest)
      | false =>
        match Nat.blt v r4 with
        | true => .cons (tagNHdr flag shift (lead + mbit + 1)) (prependTrimmedLE 3 (v - r3) rest)
        | false => .cons (tagNHdr flag shift (lead + mbit + 2)) (prependTrimmedLE 4 (v - r4) rest)

/-- Prepend a canonical `TagN(0)` integer (`< 2^32`) onto `rest`. -/
def prependTagN0 (v : Nat) (rest : ByteList) : ByteList :=
  prependTagNSmall 0 0 v 128 16512 82048 16859264 rest

/-- Prepend a canonical `TagN(4)` integer (`< 2^32`) onto `rest`. -/
def prependTagN4 (flag v : Nat) (rest : ByteList) : ByteList :=
  prependTagNSmall 4 flag v 8 1032 66568 16843784 rest

/-- Prepend a `NatList` as consecutive `TagN(0)` integers onto `rest`. -/
def prependTagN0List : NatList → ByteList → ByteList
  | .nil, rest => rest
  | .cons x xs, rest => prependTagN0 x (prependTagN0List xs rest)

/-- Collect a lambda telescope (`WExpr.lam` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectLamFuel : Nat → WExpr → List WExpr × WExpr
  | 0, e => ([], e)
  | fuel + 1, e =>
    match e with
    | .lam ty body =>
      let (bs, base) := wExprCollectLamFuel fuel body
      (ty :: bs, base)
    | _ => ([], e)

/-- Collect a forall telescope (`WExpr.all` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAllFuel : Nat → WExpr → List WExpr × WExpr
  | 0, e => ([], e)
  | fuel + 1, e =>
    match e with
    | .all ty body =>
      let (bs, base) := wExprCollectAllFuel fuel body
      (ty :: bs, base)
    | _ => ([], e)

/-- Collect an application spine (`WExpr.app` chain) using `Nat` fuel (zero `WExpr.rec`). -/
def wExprCollectAppFuel : Nat → List WExpr → WExpr → List WExpr × WExpr
  | 0, acc, e => (acc, e)
  | fuel + 1, acc, e =>
    match e with
    | .app f a => wExprCollectAppFuel fuel (a :: acc) f
    | _ => (acc, e)

mutual

/-- Canonical Ixon v5 `WExpr` serializer (exact mirror of `IxCK/Ixon/Codec.lean:putExpr`,
strictly `Nat`-fuel recursive — zero `WExpr.rec`). -/
def prependWExprFuel : Nat → WExpr → ByteList → ByteList
  | 0, _, rest => rest
  | fuel + 1, e, rest =>
    match e with
    | .sort idx => prependTagN4 0 idx rest
    | .var idx => prependTagN4 1 idx rest
    | .ref refIdx us =>
      prependTagN4 2 (natListLen us) (prependTagN0 refIdx (prependTagN0List us rest))
    | .recur recIdx us =>
      prependTagN4 3 (natListLen us) (prependTagN0 recIdx (prependTagN0List us rest))
    | .prj tyIdx fIdx val =>
      prependTagN4 4 fIdx (prependTagN0 tyIdx (prependWExprFuel fuel val rest))
    | .str idx => prependTagN4 5 idx rest
    | .nat idx => prependTagN4 6 idx rest
    | .app f a =>
      let (args, base) := wExprCollectAppFuel fuel [a] f
      prependTagN4 7 args.length (prependWExprFuel fuel base (prependWExprListFuel fuel args rest))
    | .lam ty body =>
      let (bs, base) := wExprCollectLamFuel fuel body
      let binders := ty :: bs
      prependTagN4 8 binders.length (prependWExprListFuel fuel binders (prependWExprFuel fuel base rest))
    | .all ty body =>
      let (bs, base) := wExprCollectAllFuel fuel body
      let binders := ty :: bs
      prependTagN4 9 binders.length (prependWExprListFuel fuel binders (prependWExprFuel fuel base rest))
    | .letE nonDep modeCode ty val body =>
      let hdr := (match nonDep with | true => 1 | false => 0) + 2 * modeCode
      prependTagN4 10 hdr
        (prependWExprFuel fuel ty (prependWExprFuel fuel val (prependWExprFuel fuel body rest)))
    | .share idx => prependTagN4 11 idx rest

def prependWExprListFuel : Nat → List WExpr → ByteList → ByteList
  | _, [], rest => rest
  | 0, _, rest => rest
  | fuel + 1, e :: es, rest => prependWExprFuel fuel e (prependWExprListFuel fuel es rest)

end

/-- Serialize a `WExpr` into canonical Ixon v5 bytes (`Reveal` `expr_addr` preimage,
zero `WExpr.rec`). -/
def serWExpr (e : WExpr) : ByteList :=
  prependWExprFuel 4096 e .nil

/-- Serialize one `WBinderNode` onto `rest`. -/
def prependWBinderNode : WBinderNode → ByteList → ByteList
  | .never m, rest => .cons (m * 8) rest
  | .zero m, rest => .cons (1 + m * 8) rest
  | .ifAllZero ps m, rest => .cons (2 + m * 8) (prependTagN0 (natListLen ps) (prependTagN0List ps rest))
  | .share v, rest => .cons 3 (prependTagN0 v rest)
  | .undecided m, rest => .cons (4 + m * 8) rest

def prependWBinderNodeList : List WBinderNode → ByteList → ByteList
  | [], rest => rest
  | n :: ns, rest => prependWBinderNode n (prependWBinderNodeList ns rest)

def prependWBinderBlock (b : WBinderBlock) (rest : ByteList) : ByteList :=
  .cons (if b.shared then 1 else 0) <|
  prependTagN0 b.index <|
  prependTagN0 b.variant <|
  prependTagN0 b.nodes.length <|
  prependWBinderNodeList b.nodes rest

def prependWBinderBlocks : List WBinderBlock → ByteList → ByteList
  | [], rest => rest
  | b :: bs, rest => prependWBinderBlock b (prependWBinderBlocks bs rest)

/-- Serialize a binder-data section (`Reveal` `section_addr` preimage). -/
def serWBinderBlocks (bs : List WBinderBlock) : ByteList :=
  prependTagN0 bs.length (prependWBinderBlocks bs .nil)

/-- Serialize an empty-table projection record (`cPrj`/`rPrj`/`iPrj`/`dPrj`)
matching `Ingress::projection_addr` for reconstructing omitted projection addresses. -/
def serWProjConstant (variant idx : Nat) (optCidx : Option Nat) (blockAddr : ByteList) : ByteList :=
  let tail : ByteList := byteListAppend blockAddr (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))
  match optCidx with
  | some cidx => prependTagN4 13 variant (prependTagN0 idx (prependTagN0 cidx tail))
  | none => prependTagN4 13 variant (prependTagN0 idx tail)

/-! ## Section 5: Pure List-Based `RoleTable` Decoder, Validator & Spec Constants -/

/-- One role binding entry (`roleIdx` in `Role.all`, 32-byte `addr`). -/
structure WRoleBinding where
  roleIdx : Nat
  addr : ByteList
  deriving BEq, DecidableEq, Repr

/-- One role evidence item (`0 = defeq`, `1 || addr32 = proof`). -/
inductive WRoleEvidence where
  | defeq
  | proof (addr : ByteList)
  deriving BEq, DecidableEq, Repr

/-- One role's evidence list. -/
structure WRoleEvEntry where
  roleIdx : Nat
  items : List WRoleEvidence
  deriving BEq, DecidableEq, Repr

/-- Pure list-based decoded `RoleTable` (zero `Std.HashSet`, zero `Array`). -/
structure WRoleTable where
  version : Nat
  bound : List WRoleBinding
  evidence : List WRoleEvEntry
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Balanced binary-tree chunks for `roleOfIdx?` (`0 .. 107`), keeping each
constant tiny (zero `O(N²)` `Nat`-literal `match_1` eliminator). -/
def roleOfIdx0 (i : Nat) : Role :=
  match Nat.blt i 7 with
  | true =>
    match Nat.blt i 4 with
    | true =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .nat | false => .natZero
      | false => match Nat.blt i 3 with | true => .natSucc | false => .natRec
    | false =>
      match Nat.blt i 6 with
      | true => match Nat.blt i 5 with | true => .bool | false => .boolFalse
      | false => .boolTrue
  | false =>
    match Nat.blt i 11 with
    | true =>
      match Nat.blt i 9 with
      | true => match Nat.blt i 8 with | true => .boolRec | false => .eq
      | false => match Nat.blt i 10 with | true => .eqRefl | false => .eqRec
    | false =>
      match Nat.blt i 13 with
      | true => match Nat.blt i 12 with | true => .punit | false => .punitUnit
      | false => .punitRec

def roleOfIdx1 (i : Nat) : Role :=
  match Nat.blt i 21 with
  | true =>
    match Nat.blt i 18 with
    | true =>
      match Nat.blt i 16 with
      | true => match Nat.blt i 15 with | true => .empty | false => .emptyRec
      | false => match Nat.blt i 17 with | true => .false | false => .falseRec
    | false =>
      match Nat.blt i 20 with
      | true => match Nat.blt i 19 with | true => .true | false => .trueIntro
      | false => .and
  | false =>
    match Nat.blt i 25 with
    | true =>
      match Nat.blt i 23 with
      | true => match Nat.blt i 22 with | true => .andIntro | false => .andRec
      | false => match Nat.blt i 24 with | true => .iff | false => .iffIntro
    | false =>
      match Nat.blt i 27 with
      | true => match Nat.blt i 26 with | true => .iffRec | false => .nonempty
      | false => .nonemptyIntro

def roleOfIdx2 (i : Nat) : Role :=
  match Nat.blt i 35 with
  | true =>
    match Nat.blt i 32 with
    | true =>
      match Nat.blt i 30 with
      | true => match Nat.blt i 29 with | true => .nonemptyRec | false => .list
      | false => match Nat.blt i 31 with | true => .listNil | false => .listCons
    | false =>
      match Nat.blt i 34 with
      | true => match Nat.blt i 33 with | true => .quot | false => .quotMk
      | false => .quotLift
  | false =>
    match Nat.blt i 39 with
    | true =>
      match Nat.blt i 37 with
      | true => match Nat.blt i 36 with | true => .quotInd | false => .quotSound
      | false => match Nat.blt i 38 with | true => .string | false => .stringOfList
    | false =>
      match Nat.blt i 41 with
      | true => match Nat.blt i 40 with | true => .char | false => .charOfNat
      | false => .natPred

def roleOfIdx3 (i : Nat) : Role :=
  match Nat.blt i 49 with
  | true =>
    match Nat.blt i 46 with
    | true =>
      match Nat.blt i 44 with
      | true => match Nat.blt i 43 with | true => .natAdd | false => .natSub
      | false => match Nat.blt i 45 with | true => .natMul | false => .natPow
    | false =>
      match Nat.blt i 48 with
      | true => match Nat.blt i 47 with | true => .natBeq | false => .natBle
      | false => .natDiv
  | false =>
    match Nat.blt i 53 with
    | true =>
      match Nat.blt i 51 with
      | true => match Nat.blt i 50 with | true => .natMod | false => .natGcd
      | false => match Nat.blt i 52 with | true => .natLand | false => .natLor
    | false =>
      match Nat.blt i 55 with
      | true => match Nat.blt i 54 with | true => .natXor | false => .natShiftLeft
      | false => .natShiftRight

def roleOfIdx4 (i : Nat) : Role :=
  match Nat.blt i 63 with
  | true =>
    match Nat.blt i 60 with
    | true =>
      match Nat.blt i 58 with
      | true => match Nat.blt i 57 with | true => .propext | false => .choice
      | false => match Nat.blt i 59 with | true => .sorryAx | false => .decidable
    | false =>
      match Nat.blt i 62 with
      | true => match Nat.blt i 61 with | true => .decidableIsTrue | false => .decidableIsFalse
      | false => .notProp
  | false =>
    match Nat.blt i 67 with
    | true =>
      match Nat.blt i 65 with
      | true => match Nat.blt i 64 with | true => .ofDecideEqTrue | false => .ofDecideEqFalse
      | false => match Nat.blt i 66 with | true => .decidableDecide | false => .natLe
    | false =>
      match Nat.blt i 69 with
      | true => match Nat.blt i 68 with | true => .natDecEq | false => .natDecLe
      | false => .natDecLt

def roleOfIdx5 (i : Nat) : Role :=
  match Nat.blt i 77 with
  | true =>
    match Nat.blt i 74 with
    | true =>
      match Nat.blt i 72 with
      | true => match Nat.blt i 71 with | true => .int | false => .intOfNat
      | false => match Nat.blt i 73 with | true => .intNegSucc | false => .intNegOfNat
    | false =>
      match Nat.blt i 76 with
      | true => match Nat.blt i 75 with | true => .intSubNatNat | false => .intNeg
      | false => .intAdd
  | false =>
    match Nat.blt i 81 with
    | true =>
      match Nat.blt i 79 with
      | true => match Nat.blt i 78 with | true => .intSub | false => .intMul
      | false => match Nat.blt i 80 with | true => .intNatAbs | false => .intEdiv
    | false =>
      match Nat.blt i 83 with
      | true => match Nat.blt i 82 with | true => .intEmod | false => .intPow
      | false => .bitVec

def roleOfIdx6 (i : Nat) : Role :=
  match Nat.blt i 91 with
  | true =>
    match Nat.blt i 88 with
    | true =>
      match Nat.blt i 86 with
      | true => match Nat.blt i 85 with | true => .bitVecOfNat | false => .bitVecToNat
      | false => match Nat.blt i 87 with | true => .bitVecUlt | false => .stringDecEq
    | false =>
      match Nat.blt i 90 with
      | true => match Nat.blt i 89 with | true => .byteArray | false => .byteArrayEmpty
      | false => .stringToByteArray
  | false =>
    match Nat.blt i 95 with
    | true =>
      match Nat.blt i 93 with
      | true => match Nat.blt i 92 with | true => .listAppend | false => .stringAppend
      | false => match Nat.blt i 94 with | true => .ifThenElse | false => .intLe
    | false =>
      match Nat.blt i 97 with
      | true => match Nat.blt i 96 with | true => .intDecEq | false => .intDecLe
      | false => .intDecLt

def roleOfIdx7 (i : Nat) : Role :=
  match Nat.blt i 103 with
  | true =>
    match Nat.blt i 101 with
    | true =>
      match Nat.blt i 99 with
      | true => .intBmod
      | false => match Nat.blt i 100 with | true => .intBdiv | false => .charUtf8Size
    | false => match Nat.blt i 102 with | true => .stringUtf8ByteSize | false => .stringBack
  | false =>
    match Nat.blt i 106 with
    | true =>
      match Nat.blt i 104 with
      | true => .trustCompiler
      | false => match Nat.blt i 105 with | true => .reduceBool | false => .reduceNat
    | false => match Nat.blt i 107 with | true => .ofReduceBool | false => .ofReduceNat

/-- O(log 108) = 7-comparison role lookup by index in `Ix.Kernel.Role.all` (`0 .. 107`). -/
def roleOfIdx? (i : Nat) : Option Role :=
  match Nat.blt i 108 with
  | false => none
  | true =>
    let r : Role :=
      match Nat.blt i 56 with
      | true =>
        match Nat.blt i 28 with
        | true => match Nat.blt i 14 with | true => roleOfIdx0 i | false => roleOfIdx1 i
        | false => match Nat.blt i 42 with | true => roleOfIdx2 i | false => roleOfIdx3 i
      | false =>
        match Nat.blt i 84 with
        | true => match Nat.blt i 70 with | true => roleOfIdx4 i | false => roleOfIdx5 i
        | false => match Nat.blt i 98 with | true => roleOfIdx6 i | false => roleOfIdx7 i
    some r

/-- Direct O(1) index of `r` in `Ix.Kernel.Role.all` (`0 .. 107`, zero list scan). -/
def roleIdx : Role → Nat
  | .nat => 0 | .natZero => 1 | .natSucc => 2 | .natRec => 3
  | .bool => 4 | .boolFalse => 5 | .boolTrue => 6 | .boolRec => 7
  | .eq => 8 | .eqRefl => 9 | .eqRec => 10
  | .punit => 11 | .punitUnit => 12 | .punitRec => 13
  | .empty => 14 | .emptyRec => 15 | .false => 16 | .falseRec => 17
  | .true => 18 | .trueIntro => 19
  | .and => 20 | .andIntro => 21 | .andRec => 22
  | .iff => 23 | .iffIntro => 24 | .iffRec => 25
  | .nonempty => 26 | .nonemptyIntro => 27 | .nonemptyRec => 28
  | .list => 29 | .listNil => 30 | .listCons => 31
  | .quot => 32 | .quotMk => 33 | .quotLift => 34 | .quotInd => 35 | .quotSound => 36
  | .string => 37 | .stringOfList => 38 | .char => 39 | .charOfNat => 40
  | .natPred => 41 | .natAdd => 42 | .natSub => 43 | .natMul => 44
  | .natPow => 45 | .natBeq => 46 | .natBle => 47
  | .natDiv => 48 | .natMod => 49 | .natGcd => 50
  | .natLand => 51 | .natLor => 52 | .natXor => 53
  | .natShiftLeft => 54 | .natShiftRight => 55
  | .propext => 56 | .choice => 57 | .sorryAx => 58
  | .decidable => 59 | .decidableIsTrue => 60 | .decidableIsFalse => 61
  | .notProp => 62 | .ofDecideEqTrue => 63 | .ofDecideEqFalse => 64
  | .decidableDecide => 65 | .natLe => 66
  | .natDecEq => 67 | .natDecLe => 68 | .natDecLt => 69
  | .int => 70 | .intOfNat => 71 | .intNegSucc => 72
  | .intNegOfNat => 73 | .intSubNatNat => 74 | .intNeg => 75
  | .intAdd => 76 | .intSub => 77 | .intMul => 78
  | .intNatAbs => 79 | .intEdiv => 80 | .intEmod => 81 | .intPow => 82
  | .bitVec => 83 | .bitVecOfNat => 84 | .bitVecToNat => 85 | .bitVecUlt => 86
  | .stringDecEq => 87 | .byteArray => 88 | .byteArrayEmpty => 89
  | .stringToByteArray => 90 | .listAppend => 91 | .stringAppend => 92
  | .ifThenElse => 93 | .intLe => 94
  | .intDecEq => 95 | .intDecLe => 96 | .intDecLt => 97
  | .intBmod => 98 | .intBdiv => 99
  | .charUtf8Size => 100 | .stringUtf8ByteSize => 101 | .stringBack => 102
  | .trustCompiler => 103 | .reduceBool => 104 | .reduceNat => 105
  | .ofReduceBool => 106 | .ofReduceNat => 107

/-- Check strictly ascending role indices `< 108` over `List WRoleBinding`. -/
def strictAscBindings (minNext : Nat) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    Nat.ble minNext b.roleIdx && Nat.blt b.roleIdx 108 && strictAscBindings (Nat.succ b.roleIdx) rest

/-- Check strictly ascending role indices `< 108` over `List WRoleEvEntry`. -/
def strictAscEvEntries (minNext : Nat) : List WRoleEvEntry → Bool
  | [] => true
  | e :: rest =>
    Nat.ble minNext e.roleIdx && Nat.blt e.roleIdx 108 && strictAscEvEntries (Nat.succ e.roleIdx) rest

/-- Structural membership in `List Nat` (zero `BEq` closures). -/
def natInList (x : Nat) : List Nat → Bool
  | [] => false
  | h :: t => if Nat.beq h x then true else natInList x t

def bindingRoleIdxs : List WRoleBinding → List Nat
  | [] => []
  | b :: rest => b.roleIdx :: bindingRoleIdxs rest

def bindingAddrs : List WRoleBinding → List ByteList
  | [] => []
  | b :: rest => b.addr :: bindingAddrs rest

def evRoleIdxs : List WRoleEvEntry → List Nat
  | [] => []
  | e :: rest => e.roleIdx :: evRoleIdxs rest

def allRoleIdxsIn (boundIdxs : List Nat) : List Role → Bool
  | [] => true
  | r :: rest => natInList (roleIdx r) boundIdxs && allRoleIdxsIn boundIdxs rest

structure ParseRoleBindings where
  ok : Bool
  vals : List WRoleBinding
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleBindings : Nat → ByteList → ParseRoleBindings
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pR := parseU8 s
    if !pR.ok || !(pR.val < 108) then { ok := false, vals := [], rest := s }
    else
      let pA := parseAddrBytes pR.rest
      if !pA.ok then { ok := false, vals := [], rest := s }
      else
        let pRest := parseRoleBindings n pA.rest
        if pRest.ok then
          { ok := true, vals := { roleIdx := pR.val, addr := pA.addrBytes } :: pRest.vals, rest := pRest.rest }
        else { ok := false, vals := [], rest := s }

structure ParseRoleEvItems where
  ok : Bool
  vals : List WRoleEvidence
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvItems : Nat → ByteList → ParseRoleEvItems
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pTag := parseU8 s
    if !pTag.ok then { ok := false, vals := [], rest := s }
    else if pTag.val == 0 then
      let pRest := parseRoleEvItems n pTag.rest
      if pRest.ok then { ok := true, vals := .defeq :: pRest.vals, rest := pRest.rest }
      else { ok := false, vals := [], rest := s }
    else if pTag.val == 1 then
      let pA := parseAddrBytes pTag.rest
      if !pA.ok then { ok := false, vals := [], rest := s }
      else
        let pRest := parseRoleEvItems n pA.rest
        if pRest.ok then { ok := true, vals := .proof pA.addrBytes :: pRest.vals, rest := pRest.rest }
        else { ok := false, vals := [], rest := s }
    else { ok := false, vals := [], rest := s }

structure ParseRoleEvEntries where
  ok : Bool
  vals : List WRoleEvEntry
  rest : ByteList
  deriving BEq, DecidableEq, Repr

def parseRoleEvEntries : Nat → ByteList → ParseRoleEvEntries
  | 0, s => { ok := true, vals := [], rest := s }
  | n + 1, s =>
    let pR := parseU8 s
    if !pR.ok || !(pR.val < 108) then { ok := false, vals := [], rest := s }
    else
      let pK := parseU8 pR.rest
      if !pK.ok then { ok := false, vals := [], rest := s }
      else
        let pItems := parseRoleEvItems pK.val pK.rest
        if !pItems.ok then { ok := false, vals := [], rest := s }
        else
          let pRest := parseRoleEvEntries n pItems.rest
          if pRest.ok then
            { ok := true, vals := { roleIdx := pR.val, items := pItems.vals } :: pRest.vals, rest := pRest.rest }
          else { ok := false, vals := [], rest := s }

/-- Canonical first-order decoder of the `0xE8 0x03` role-table binding section
(`IxCK/Kernel/Ixon/RoleTable.lean:181-194`), rejecting trailing bytes and
non-ascending role indices. -/
def parseWRoleTableExact (bs : ByteList) : Option WRoleTable :=
  match bs with
  | .cons b0 (.cons b1 (.cons ver (.cons n rest0))) =>
    if !Nat.beq b0 0xE8 || !Nat.beq b1 0x03 then none
    else
      let pBound := parseRoleBindings n rest0
      if !pBound.ok then none
      else
        match pBound.rest with
        | .cons m rest1 =>
          let pEv := parseRoleEvEntries m rest1
          if !pEv.ok then none
          else
            match pEv.rest with
            | .nil =>
              if strictAscBindings 0 pBound.vals && strictAscEvEntries 0 pEv.vals then
                some { version := ver, bound := pBound.vals, evidence := pEv.vals }
              else none
            | .cons _ _ => none
        | .nil => none
  | _ => none

def lookupBoundAddrAux (rIdx : Nat) : List WRoleBinding → Option ByteList
  | [] => none
  | b :: rest => if Nat.beq b.roleIdx rIdx then some b.addr else lookupBoundAddrAux rIdx rest

/-- Look up the bound 32-byte address for role index `rIdx`. -/
def lookupBoundAddr (t : WRoleTable) (rIdx : Nat) : Option ByteList :=
  lookupBoundAddrAux rIdx t.bound

def lookupRoleByAddrAux (a : ByteList) : List WRoleBinding → Option Role
  | [] => none
  | b :: rest => if byteListEq b.addr a then roleOfIdx? b.roleIdx else lookupRoleByAddrAux a rest

/-- Look up the `Role` bound to a 32-byte address `a`. -/
def lookupRoleByAddr (t : WRoleTable) (a : ByteList) : Option Role :=
  lookupRoleByAddrAux a t.bound

/-- Check whether one `WRoleEvidence` is allowed by `Spec.evidenceAllowed`'s entry. -/
def wEvidenceAllowedBy : WRoleEvidence → Option Bool → Bool
  | _, none => true
  | .defeq, some b => b
  | .proof _, some b => !b

def wEvidenceMatchesAllowed : List WRoleEvidence → List (Option Bool) → Bool
  | [], [] => true
  | e :: es, k :: ks => wEvidenceAllowedBy e k && wEvidenceMatchesAllowed es ks
  | _, _ => false

def checkBindingsClosure (boundIdxs : List Nat) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      allRoleIdxsIn boundIdxs r.block &&
      allRoleIdxsIn boundIdxs r.deps &&
      checkBindingsClosure boundIdxs rest

def checkEvEntriesValid (boundIdxs : List Nat) : List WRoleEvEntry → Bool
  | [] => true
  | entry :: rest =>
    natInList entry.roleIdx boundIdxs &&
    match roleOfIdx? entry.roleIdx with
    | none => false
    | some r =>
      let kinds := ((Role.spec (md := .anon)) r).evidenceAllowed
      !kinds.isEmpty && wEvidenceMatchesAllowed entry.items kinds &&
      checkEvEntriesValid boundIdxs rest

def checkBindingsHaveEv (evIdxs : List Nat) : List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      (((Role.spec (md := .anon)) r).evidenceAllowed.isEmpty || natInList b.roleIdx evIdxs) &&
      checkBindingsHaveEv evIdxs rest

/-- Pure list-based `RoleTable.check` (zero `Std.HashSet`, zero `.map`/`.all`/`.find?`
closures; exact mirror of `IxCK/Kernel/Ixon/RoleTable.lean:486-511`):
* `t.version == Ix.Kernel.specVersion` (`4`);
* strictly ascending distinct role indices `< 108`;
* injective addresses (no address bound to two roles);
* closure under `Role.block` and `Role.deps`;
* evidence entries exactly match the bound roles whose `Role.spec` has
  equations (`Spec.evidenceAllowed`). -/
def checkWRoleTable (t : WRoleTable) : Bool :=
  let boundIdxs := bindingRoleIdxs t.bound
  let evIdxs := evRoleIdxs t.evidence
  Nat.beq t.version Ix.Kernel.specVersion &&
  strictAscBindings 0 t.bound &&
  strictAscEvEntries 0 t.evidence &&
  nodupByteLists (bindingAddrs t.bound) &&
  checkBindingsClosure boundIdxs t.bound &&
  checkEvEntriesValid boundIdxs t.evidence &&
  checkBindingsHaveEv evIdxs t.bound

/-- Exact 32-byte `IxVM` role-specification digest (`KernelRoleSpec.lean:25`). -/
def specDigestBytes : ByteList :=
  .cons 124 (.cons 137 (.cons 75 (.cons 130 (.cons 182 (.cons 185 (.cons 131 (.cons 200
  (.cons 17 (.cons 155 (.cons 228 (.cons 250 (.cons 112 (.cons 242 (.cons 86 (.cons 223
  (.cons 44 (.cons 118 (.cons 202 (.cons 139 (.cons 203 (.cons 208 (.cons 15 (.cons 211
  (.cons 39 (.cons 86 (.cons 197 (.cons 36 (.cons 97 (.cons 141 (.cons 222 (.cons 162 .nil)))))))))))))))))))))))))))))))

/-! ## Section 6: Pure `AssumptionTree` Merkle Decoder & Verifier (`KernelClaim.lean:346-398`) -/

/-- Zero 32-byte digest for padding nodes in an `AssumptionTree`. -/
def zeroAddr32 : ByteList :=
  .cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))))))))))))))))))))))))))))))

/-- Monomorphic parse result for an `AssumptionTree` subtree. -/
structure ParseATree where
  ok : Bool
  rootHash : ByteList
  leaves : ByteListList
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- First-order structurally recursive `AssumptionTree` Merkle body parser
parameterized by a pure 32-byte hash function `hashFn`.
* tag `0`: leaf `addr32`, hash = `hashFn (0x00 :: addr32)`, leaves = `[addr32]`.
* tag `1`: padding, hash = `[0; 32]`, leaves = `[]`.
* tag `2`: internal node, hash = `hashFn (0x01 :: lh ++ rh)`, leaves = `ll ++ rl`. -/
def parseATreeBodyFuel (hashFn : ByteList → ByteList) : Nat → ByteList → ParseATree
  | 0, s => { ok := false, rootHash := .nil, leaves := .nil, rest := s }
  | fuel + 1, s =>
    let pTag := parseU8 s
    if !pTag.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
    else if pTag.val == 0 then
      let pA := parseAddrBytes pTag.rest
      if !pA.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
      else
        let h := hashFn (.cons 0 pA.addrBytes)
        { ok := true, rootHash := h, leaves := .cons pA.addrBytes .nil, rest := pA.rest }
    else if pTag.val == 1 then
      { ok := true, rootHash := zeroAddr32, leaves := .nil, rest := pTag.rest }
    else if pTag.val == 2 then
      let pL := parseATreeBodyFuel hashFn fuel pTag.rest
      if !pL.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
      else
        let pR := parseATreeBodyFuel hashFn fuel pL.rest
        if !pR.ok then { ok := false, rootHash := .nil, leaves := .nil, rest := s }
        else
          let h := hashFn (.cons 1 (byteListAppend pL.rootHash pR.rootHash))
          { ok := true, rootHash := h, leaves := byteListListAppend pL.leaves pR.leaves, rest := pR.rest }
    else
      { ok := false, rootHash := .nil, leaves := .nil, rest := s }

/-- Verify an `AssumptionTree` blob (`0xE2` leading TagN byte, exact EOF,
recomputed Merkle root == `expectedRoot`), returning its leaf list. -/
def verifyAssumptionTreeWith (hashFn : ByteList → ByteList)
    (expectedRoot rawBytes : ByteList) : Option ByteListList :=
  match rawBytes with
  | .cons tag rest =>
    if tag != 226 then none
    else
      let fuel := byteListLen rest + 1
      let p := parseATreeBodyFuel hashFn fuel rest
      if !p.ok then none
      else
        match p.rest with
        | .nil =>
          if byteListEq p.rootHash expectedRoot then some p.leaves else none
        | .cons _ _ => none
  | .nil => none

/-! ## Section 7: Pure First-Order `WConstant → Ix.Kernel` Lowering -/

/-- Convert a decoded `WUniv` directly to an `Ix.Kernel.Level`. -/
def wUnivToLevel : WUniv → Ix.Kernel.Level
  | .zero => .zero
  | .succ u => .succ (wUnivToLevel u)
  | .max a b => .max (wUnivToLevel a) (wUnivToLevel b)
  | .imax a b => .imax (wUnivToLevel a) (wUnivToLevel b)
  | .var idx => .param idx

/-- Decode a canonical little-endian natural-number literal blob (`Ix.Kernel.Reader.canonicalNatural`:
non-empty, and no trailing zero byte unless the blob is `[0]`). -/
def decodeNatBlobAux (mult acc : Nat) : ByteList → Option Nat
  | .nil => none
  | .cons b .nil =>
    if b == 0 && mult > 1 then none
    else some (acc + b * mult)
  | .cons b rest =>
    decodeNatBlobAux (mult * 256) (acc + b * mult) rest

/-- Decode a canonical natural-number literal blob to `Nat`. -/
def canonicalNatBlob? (bs : ByteList) : Option Nat :=
  decodeNatBlobAux 1 0 bs

/-- Decode a UTF-8 byte list into a `String` for `.lit (.strVal s)`. -/
def decodeStringBlob? (bs : ByteList) : Option String :=
  String.fromUTF8? (byteArrayOfByteList bs)

/-- Positional level parameter list `[0, 1, ..., n - 1]`. -/
def levelParamsRangeAux (i : Nat) : Nat → List LevelParam
  | 0 => []
  | n + 1 => i :: levelParamsRangeAux (i + 1) n

def levelParamsRange (n : Nat) : List LevelParam :=
  levelParamsRangeAux 0 n

/-- Authenticated literal blob entry shared between `IxonWire` and `ClaimVerify`. -/
structure BlobEntry where
  addr : ByteList
  bytes : ByteList
  deriving BEq, DecidableEq, Repr

def nthLevel? : List Ix.Kernel.Level → Nat → Option Ix.Kernel.Level
  | [], _ => none
  | u :: _, 0 => some u
  | _ :: us, n + 1 => nthLevel? us n

def nthKey? : List (Key .anon) → Nat → Option (Key .anon)
  | [], _ => none
  | k :: _, 0 => some k
  | _ :: ks, n + 1 => nthKey? ks n

def nthWExpr? : List WExpr → Nat → Option WExpr
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: es, n + 1 => nthWExpr? es n

def nthByteList? : List ByteList → Nat → Option ByteList
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, n + 1 => nthByteList? bs n

def findBlobBytes (a : ByteList) : List BlobEntry → Option ByteList
  | [] => none
  | lb :: rest => if byteListEq lb.addr a then some lb.bytes else findBlobBytes a rest

def mapWUnivs : List WUniv → List Ix.Kernel.Level
  | [] => []
  | u :: rest => wUnivToLevel u :: mapWUnivs rest

/-- Resolve a `NatList` of universe-table indices via `univs`. -/
def resolveUnivIdxs (univs : List Ix.Kernel.Level) : NatList → Option (List Ix.Kernel.Level)
  | .nil => some []
  | .cons idx rest =>
    match nthLevel? univs idx, resolveUnivIdxs univs rest with
    | some u, some us => some (u :: us)
    | _, _ => none

/-- Convert an `Ixon` address into an `Ix.Kernel.Key .anon`, renaming any address
bound in `roleTable` to its `roleKey`. -/
def keyOfAddrBytes (roleTable : WRoleTable) (addrBytes : ByteList) : Key .anon :=
  match lookupRoleByAddr roleTable addrBytes with
  | some r => roleKey r
  | none => .id (addressOfByteList addrBytes)

def mapRefKeys (roleTable : WRoleTable) : List ByteList → List (Key .anon)
  | [] => []
  | a :: rest => keyOfAddrBytes roleTable a :: mapRefKeys roleTable rest

/-- Pure first-order conversion of a `WExpr` to `Ix.Kernel.Expr .anon` with
bounded sharing-table expansion (`fuel`), role renaming, and direct literal blob
lookup (zero higher-order closure parameters, zero `GetElem?`). -/
def wExprToKernelExprFuel
    (sharing : List WExpr)
    (refs : List ByteList)
    (refKeys : List (Key .anon))
    (recurKeys : List (Key .anon))
    (univs : List Ix.Kernel.Level)
    (blobs : List BlobEntry) :
    Nat → WExpr → Option (Ix.Kernel.Expr .anon)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .sort uIdx =>
      match nthLevel? univs uIdx with
      | some u => some (.sort u)
      | none => none
    | .var i => some (.bvar i)
    | .ref rIdx us =>
      match nthKey? refKeys rIdx, resolveUnivIdxs univs us with
      | some k, some ls => some (.const k ls)
      | _, _ => none
    | .recur rIdx us =>
      match nthKey? recurKeys rIdx, resolveUnivIdxs univs us with
      | some k, some ls => some (.const k ls)
      | _, _ => none
    | .prj tyIdx fIdx val =>
      match nthKey? refKeys tyIdx,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel val with
      | some k, some v => some (.proj k fIdx v)
      | _, _ => none
    | .nat bIdx =>
      match nthByteList? refs bIdx with
      | none => none
      | some a =>
        match findBlobBytes a blobs with
        | none => none
        | some bs =>
          match canonicalNatBlob? bs with
          | some n => some (.lit (.natVal n))
          | none => none
    | .str bIdx =>
      match nthByteList? refs bIdx with
      | none => none
      | some a =>
        match findBlobBytes a blobs with
        | none => none
        | some bs =>
          match decodeStringBlob? bs with
          | some s => some (.lit (.strVal s))
          | none => none
    | .app f a =>
      match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel f,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel a with
      | some kf, some ka => some (.app kf ka)
      | _, _ => none
    | .lam ty body =>
      match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel ty,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel body with
      | some kt, some kb => some (.lam kt kb BinderMeta.leanNever)
      | _, _ => none
    | .all ty body =>
      match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel ty,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel body with
      | some kt, some kb => some (.forallE kt kb BinderMeta.leanNever)
      | _, _ => none
    | .letE nonDep _ ty val body =>
      match wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel ty,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel val,
            wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel body with
      | some kt, some kv, some kb => some (.letE kt kv kb { nonDep })
      | _, _, _ => none
    | .share idx =>
      match nthWExpr? sharing idx with
      | some se => wExprToKernelExprFuel sharing refs refKeys recurKeys univs blobs fuel se
      | none => none

/-- Decode a singleton `WConstant` (`defn`, `axio`, `quot`) into one
`Ix.Kernel.Declaration .anon` (returns `none` for unsafe/partial definitions or
malformed tables; strictly first-order, zero closure parameters). -/
def wSingletonToDecl
    (roleTable : WRoleTable)
    (selfAddr : ByteList)
    (c : WConstant)
    (hint : ReducibilityHint)
    (blobs : List BlobEntry) :
    Option (Declaration .anon) :=
  let selfKey := keyOfAddrBytes roleTable selfAddr
  let refKeys := mapRefKeys roleTable c.refs
  let univs := mapWUnivs c.univs
  let exprFuel := 1024 + c.sharing.length
  match c.info with
  | .defn d =>
    match d.kind with
    | .defn =>
      match d.safety with
      | .safe =>
        match wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.typ,
              wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.value with
        | some kt, some kv =>
          some (.defnDecl ⟨selfKey, levelParamsRange d.lvls, kt⟩ kv hint)
        | _, _ => none
      | _ => none
    | .thm =>
      match wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.typ,
            wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.value with
      | some kt, some kv =>
        some (.thmDecl ⟨selfKey, levelParamsRange d.lvls, kt⟩ kv)
      | _, _ => none
    | .opaq =>
      match d.safety with
      | .unsaf => none
      | _ =>
        match wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.typ,
              wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel d.value with
        | some kt, some kv =>
          some (.opaqueDecl ⟨selfKey, levelParamsRange d.lvls, kt⟩ kv)
        | _, _ => none
  | .axio a =>
    if a.isUnsafe then none
    else
      match wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel a.typ with
      | some kt => some (.axiomDecl ⟨selfKey, levelParamsRange a.lvls, kt⟩)
      | none => none
  | .quot q =>
    match wExprToKernelExprFuel c.sharing c.refs refKeys [selfKey] univs blobs exprFuel q.typ with
    | some kt => some (.quotDecl q.kind ⟨selfKey, levelParamsRange q.lvls, kt⟩)
    | none => none
  | _ => none

/-! ## Section 8: Pure `#guard` Round-Trip & Fixture Self-Tests -/

-- TagN0 / TagN4 roundtrip across rung boundaries
#guard (parseTagN0 (prependTagN0 0 .nil)).lo32 == 0
#guard (parseTagN0 (prependTagN0 127 .nil)).lo32 == 127
#guard (parseTagN0 (prependTagN0 128 .nil)).lo32 == 128
#guard (parseTagN0 (prependTagN0 16512 .nil)).lo32 == 16512
#guard (parseTagN0 (prependTagN0 82048 .nil)).lo32 == 82048
#guard (parseTagN4 (prependTagN4 14 4 .nil)).flag == 14
#guard (parseTagN4 (prependTagN4 14 4 .nil)).lo32 == 4
#guard (parseTagN4 (prependTagN4 14 10 .nil)).lo32 == 10

-- WExpr canonical roundtrip for polymorphic identity
private def sampleIdTy : WExpr := .all (.sort 0) (.all (.var 0) (.var 1))
private def sampleIdVal : WExpr := .lam (.sort 0) (.lam (.var 0) (.var 0))
#guard (parseWExprFuel 32 (serWExpr sampleIdTy)).ok == true
#guard (parseWExprFuel 32 (serWExpr sampleIdTy)).val == sampleIdTy
#guard (parseWExprFuel 32 (serWExpr sampleIdVal)).ok == true
#guard (parseWExprFuel 32 (serWExpr sampleIdVal)).val == sampleIdVal

-- Canonical natural-number literal decoding
#guard canonicalNatBlob? (byteListOfNatList [0]) == some 0
#guard canonicalNatBlob? (byteListOfNatList [5]) == some 5
#guard canonicalNatBlob? (byteListOfNatList [0, 1]) == some 256
#guard canonicalNatBlob? .nil == none
#guard canonicalNatBlob? (byteListOfNatList [0, 0]) == none
#guard canonicalNatBlob? (byteListOfNatList [5, 0]) == none

-- Empty RoleTable (v4, 0 bindings, 0 evidence) decodes and passes checkWRoleTable
private def emptyRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 4, 0, 0]
#guard match parseWRoleTableExact emptyRoleTableBytes with
  | some t => checkWRoleTable t
  | none => false

-- Wrong version RoleTable fails checkWRoleTable
private def badVerRoleTableBytes : ByteList := byteListOfNatList [0xE8, 0x03, 3, 0, 0]
#guard match parseWRoleTableExact badVerRoleTableBytes with
  | some t => !checkWRoleTable t
  | none => false

-- End-to-end pure decode -> wSingletonToDecl -> unmodified Ix.Kernel.checkDeclsPure!
private def sampleIdBytes : ByteList :=
  -- TagN4(13, 0) = 0xD0 (DEFN), flags = 0x01 (defn=0, safe=1, asserts=0), lvls = 1
  -- typ = sampleIdTy, val = sampleIdVal
  -- sharing = 0, refs = 0, univs = 1 (.var 0 = TagN2(3, 0) = 0xC0), binders = 0
  .cons 0xD0 <| .cons 0x01 <| .cons 0x01 <|
  prependWExprFuel 16 sampleIdTy <|
  prependWExprFuel 16 sampleIdVal <|
  byteListOfNatList [0, 0, 1, 0xC0, 0]

#guard match parseWConstantExact sampleIdBytes with
  | none => false
  | some c =>
    match wSingletonToDecl default (byteListOfWords 1 0 0 0 0 0 0 0) c (.regular 1) [] with
    | none => false
    | some d =>
      match checkDeclsPure .verified (fueledOps .verified 64) [] [d] with
      | .ok _ => true
      | .error _ => false

-- O(1) roleIdx / roleOfIdx? exact bijection with Ix.Kernel.Role.all (0..107)
#guard Role.all.length == 108
#guard Role.all.zipIdx.all (fun p => roleIdx p.1 == p.2 && roleOfIdx? p.2 == some p.1)
#guard (roleOfIdx? 108).isNone

end IxCCAiur.IxVM.IxonWire
