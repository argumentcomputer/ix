import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Src.Syntax
import IxCC.Src.Hints
import IxCC.Src.Relevance.Check

/-!
# Clean First-Order `Src` IR Codecs (`IxCC.Bootstrap.SelfHost.SrcCodec`)

Lossless binary codecs for:
- `IngressOut` (Stage 0 `StageIngress` → Stage 1 `StageSrcCheck`):
  raw `Src.Program`, `proposals`, `names`, `nUser`, `natEntries`, `natDiags`, `natRepEqns`.
- `SrcCheckedOut` (Stage 1 `StageSrcCheck` → Stage 2 `StageErase`):
  lazified/checked `Src.Program`, `Src.Relevance.Checked`, `reachedCount`, `names`, `nUser`,
  `natEntries`, `natDiags`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.SrcCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Src
open IxCC.Src.Relevance
open IxCC.Ixon (Address Univ DefKind DefinitionSafety QuotKind)

structure IngressOut where
  cmd        : UInt8
  flags      : UInt8
  packTail   : ByteArray
  names      : List String
  nUser      : Nat
  natEntries : List IxCC.Lam.Prim
  natDiags   : List (Option IxCC.Lam.Prim × String)
  natRepEqns : List (ArrayOp × Nat)
  natCands   : Array (Address × Address) := #[]
  proposals  : Array Proposal
  program    : IxCC.Src.Program
  deriving Inhabited

structure SrcCheckedOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  names        : List String
  nUser        : Nat
  natEntries   : List IxCC.Lam.Prim
  natDiags     : List (Option IxCC.Lam.Prim × String)
  reachedCount : Nat
  program      : IxCC.Src.Program
  checked      : IxCC.Src.Relevance.Checked
  deriving Inhabited

/-! ## Primitives, Addresses, Modes, Univs, Terms, Decls -/

def wAddr (w : WBuf) (a : Address) : WBuf := wAppend w a.hash

def rAddr (b : ByteArray) (off : Nat) : RRes Address :=
  if off + 64 ≤ b.size then
    match Address.ofBytes? (sliceBytes b off (off + 64)) with
    | some a => .ok a (off + 64)
    | none => .err "src: bad address"
  else .err "src: EOF reading address"

private def wCRef (w : WBuf) : CRef → WBuf
  | .member blk i => wNat64 (wAddr (w.push 0) blk) i
  | .ctor blk i c => wNat64 (wNat64 (wAddr (w.push 1) blk) i) c

private def rCRef (b : ByteArray) (off : Nat) : RRes CRef :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rAddr b o with
    | .err e => .err e
    | .ok blk o1 => match rNat64 b o1 with | .err e => .err e | .ok i o2 => .ok (.member blk i) o2
  | .ok 1 o =>
    match rAddr b o with
    | .err e => .err e
    | .ok blk o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok i o2 => match rNat64 b o2 with | .err e => .err e | .ok c o3 => .ok (.ctor blk i c) o3
  | .ok t _ => .err s!"src: bad cref tag {t}"

private def wNat64ListElems (w : WBuf) : List Nat → WBuf
  | [] => w
  | x :: rest => wNat64ListElems (wNat64 w x) rest

private def wNat64List (w : WBuf) (xs : List Nat) : WBuf :=
  wNat64ListElems (wNat64 w xs.length) xs

private def wOptNat64 (w : WBuf) : Option Nat → WBuf
  | none => w.push 0
  | some n => wNat64 (w.push 1) n

private def wOptAddr (w : WBuf) : Option Address → WBuf
  | none => w.push 0
  | some a => wAddr (w.push 1) a

private def wOptString (w : WBuf) : Option String → WBuf
  | none => w.push 0
  | some s => wString (w.push 1) s

private def wOptBigNat (w : WBuf) : Option Nat → WBuf
  | none => w.push 0
  | some n => wBigNat (w.push 1) n

private def wOptPrim (w : WBuf) : Option IxCC.Lam.Prim → WBuf
  | none => w.push 0
  | some p => wPrim (w.push 1) p

private def wBoolListElems (w : WBuf) : List Bool → WBuf
  | [] => w
  | x :: rest => wBoolListElems (wBool w x) rest

private def wBoolList (w : WBuf) (xs : List Bool) : WBuf :=
  wBoolListElems (wNat64 w xs.length) xs

private def wStringListElems (w : WBuf) : List String → WBuf
  | [] => w
  | x :: rest => wStringListElems (wString w x) rest

private def wStringList (w : WBuf) (xs : List String) : WBuf :=
  wStringListElems (wNat64 w xs.length) xs

private def wPrimListElems (w : WBuf) : List IxCC.Lam.Prim → WBuf
  | [] => w
  | x :: rest => wPrimListElems (wPrim w x) rest

private def wPrimList (w : WBuf) (xs : List IxCC.Lam.Prim) : WBuf :=
  wPrimListElems (wNat64 w xs.length) xs

private def wBigNatListElems (w : WBuf) : List Nat → WBuf
  | [] => w
  | x :: rest => wBigNatListElems (wBigNat w x) rest

private def wBigNatList (w : WBuf) (xs : List Nat) : WBuf :=
  wBigNatListElems (wNat64 w xs.length) xs

private def wUniv (w : WBuf) : Univ → WBuf
  | .zero => w.push 0
  | .succ u => wUniv (w.push 1) u
  | .max a b => wUniv (wUniv (w.push 2) a) b
  | .imax a b => wUniv (wUniv (w.push 3) a) b
  | .var i => wVarU64 (w.push 4) i

private def wUnivListElems (w : WBuf) : List Univ → WBuf
  | [] => w
  | u :: rest => wUnivListElems (wUniv w u) rest

private def wUnivList (w : WBuf) (xs : List Univ) : WBuf :=
  wUnivListElems (wNat64 w xs.length) xs

private def rUniv (b : ByteArray) : Nat → Nat → RRes Univ
  | 0, _ => .err "src: univ fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => .ok .zero o
    | .ok 1 o => match rUniv b fuel o with | .err e => .err e | .ok u o1 => .ok (.succ u) o1
    | .ok 2 o =>
      match rUniv b fuel o with
      | .err e => .err e
      | .ok u1 o1 => match rUniv b fuel o1 with | .err e => .err e | .ok u2 o2 => .ok (.max u1 u2) o2
    | .ok 3 o =>
      match rUniv b fuel o with
      | .err e => .err e
      | .ok u1 o1 => match rUniv b fuel o1 with | .err e => .err e | .ok u2 o2 => .ok (.imax u1 u2) o2
    | .ok 4 o => match rVarU64 b o with | .err e => .err e | .ok i o1 => .ok (.var i) o1
    | .ok t _ => .err s!"src: bad univ tag {t}"

private def wPropWhen (w : WBuf) : PropWhen → WBuf
  | .never => w.push 0
  | .allZero ps => wNat64List (w.push 1) ps

private def rPropWhen (b : ByteArray) (off : Nat) : RRes PropWhen :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .never o
  | .ok 1 o => match rList rNat64 b o with | .err e => .err e | .ok ps o1 => .ok (.allZero ps) o1
  | .ok t _ => .err s!"src: bad propWhen tag {t}"

private def wRel (w : WBuf) : Rel → WBuf
  | .rel => w.push 0
  | .proof pw => wPropWhen (w.push 1) pw
  | .type => w.push 2

private def rRel (b : ByteArray) (off : Nat) : RRes Rel :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .rel o
  | .ok 1 o => match rPropWhen b o with | .err e => .err e | .ok pw o1 => .ok (.proof pw) o1
  | .ok 2 o => .ok .type o
  | .ok t _ => .err s!"src: bad rel tag {t}"

private def wSrcMode (w : WBuf) : Mode → WBuf
  | .strict => w.push 0 | .byName => w.push 1

private def rSrcMode (b : ByteArray) (off : Nat) : RRes Mode :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .strict o | .ok 1 o => .ok .byName o
  | .ok t _ => .err s!"src: bad mode tag {t}"

private def wBinder (w : WBuf) (bd : Binder) : WBuf :=
  wPropWhen (wRel (wU8 w bd.mode.toCode) bd.rel) bd.propWhen

private def rBinder (b : ByteArray) (off : Nat) : RRes Binder :=
  match rU8 b off with
  | .err e => .err e
  | .ok mc o1 =>
    match _root_.Ixon.AllMode.ofCode? mc with
    | none => .err s!"src: bad allMode {mc}"
    | some mode =>
      match rRel b o1 with
      | .err e => .err e
      | .ok r o2 =>
        match rPropWhen b o2 with
        | .err e => .err e
        | .ok propWhen o3 => .ok { mode, rel := r, propWhen } o3

private def wTerm (w : WBuf) : Term → WBuf
  | .var i => wNat64 (w.push 0) i
  | .sort u => wUniv (w.push 1) u
  | .const c us => wUnivList (wNat64 (w.push 2) c) us
  | .app f a m r => wRel (wSrcMode (wTerm (wTerm (w.push 3) f) a) m) r
  | .lam bd d t => wTerm (wTerm (wBinder (w.push 4) bd) d) t
  | .pi bd d t => wTerm (wTerm (wBinder (w.push 5) bd) d) t
  | .letE nd lm r ty v bd => wTerm (wTerm (wTerm (wRel (wLetMode (wBool (w.push 6) nd) lm) r) ty) v) bd
  | .proj s f e => wTerm (wNat64 (wNat64 (w.push 7) s) f) e
  | .natLit n => wBigNat (w.push 8) n
  | .strLit s => wString (w.push 9) s

private def rTerm (b : ByteArray) : Nat → Nat → RRes Term
  | 0, _ => .err "src: term fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.var i) o1
    | .ok 1 o => match rUniv b 512 o with | .err e => .err e | .ok u o1 => .ok (.sort u) o1
    | .ok 2 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok c o1 =>
        match rList (rUniv · 512 ·) b o1 with
        | .err e => .err e
        | .ok us o2 => .ok (.const c us) o2
    | .ok 3 o =>
      match rTerm b fuel o with
      | .err e => .err e
      | .ok f o1 =>
        match rTerm b fuel o1 with
        | .err e => .err e
        | .ok a o2 =>
          match rSrcMode b o2 with
          | .err e => .err e
          | .ok m o3 =>
            match rRel b o3 with
            | .err e => .err e
            | .ok r o4 => .ok (.app f a m r) o4
    | .ok 4 o =>
      match rBinder b o with
      | .err e => .err e
      | .ok bd o1 =>
        match rTerm b fuel o1 with
        | .err e => .err e
        | .ok d o2 =>
          match rTerm b fuel o2 with
          | .err e => .err e
          | .ok body o3 => .ok (.lam bd d body) o3
    | .ok 5 o =>
      match rBinder b o with
      | .err e => .err e
      | .ok bd o1 =>
        match rTerm b fuel o1 with
        | .err e => .err e
        | .ok d o2 =>
          match rTerm b fuel o2 with
          | .err e => .err e
          | .ok cod o3 => .ok (.pi bd d cod) o3
    | .ok 6 o =>
      match rBool b o with
      | .err e => .err e
      | .ok nd o1 =>
        match rLetMode b o1 with
        | .err e => .err e
        | .ok lm o2 =>
          match rRel b o2 with
          | .err e => .err e
          | .ok r o3 =>
            match rTerm b fuel o3 with
            | .err e => .err e
            | .ok ty o4 =>
              match rTerm b fuel o4 with
              | .err e => .err e
              | .ok val o5 =>
                match rTerm b fuel o5 with
                | .err e => .err e
                | .ok body o6 => .ok (.letE nd lm r ty val body) o6
    | .ok 7 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok s o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok f o2 =>
          match rTerm b fuel o2 with
          | .err e => .err e
          | .ok e o3 => .ok (.proj s f e) o3
    | .ok 8 o => match rBigNat b o with | .err e => .err e | .ok n o1 => .ok (.natLit n) o1
    | .ok 9 o => match rString b o with | .err e => .err e | .ok s o1 => .ok (.strLit s) o1
    | .ok t _ => .err s!"src: bad term tag {t}"

private def wSTerm (w : WBuf) : STerm → WBuf
  | .var i => wNat64 (w.push 0) i
  | .sort u => wUniv (w.push 1) u
  | .const c us => wUnivList (wNat64 (w.push 2) c) us
  | .app f a m r => wRel (wSrcMode (wSTerm (wSTerm (w.push 3) f) a) m) r
  | .lam bd d t => wSTerm (wSTerm (wBinder (w.push 4) bd) d) t
  | .pi bd d t => wSTerm (wSTerm (wBinder (w.push 5) bd) d) t
  | .letE nd lm r ty v bd => wSTerm (wSTerm (wSTerm (wRel (wLetMode (wBool (w.push 6) nd) lm) r) ty) v) bd
  | .proj s f e => wSTerm (wNat64 (wNat64 (w.push 7) s) f) e
  | .natLit n => wBigNat (w.push 8) n
  | .strLit s => wString (w.push 9) s
  | .ref i => wNat64 (w.push 10) i

private def wSTermListElems (w : WBuf) : List STerm → WBuf
  | [] => w
  | t :: rest => wSTermListElems (wSTerm w t) rest

private def wSTermList (w : WBuf) (xs : List STerm) : WBuf :=
  wSTermListElems (wNat64 w xs.length) xs

private def rSTerm (b : ByteArray) : Nat → Nat → RRes STerm
  | 0, _ => .err "src: sterm fuel"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.var i) o1
    | .ok 1 o => match rUniv b 512 o with | .err e => .err e | .ok u o1 => .ok (.sort u) o1
    | .ok 2 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok c o1 =>
        match rList (rUniv · 512 ·) b o1 with
        | .err e => .err e
        | .ok us o2 => .ok (.const c us) o2
    | .ok 3 o =>
      match rSTerm b fuel o with
      | .err e => .err e
      | .ok f o1 =>
        match rSTerm b fuel o1 with
        | .err e => .err e
        | .ok a o2 =>
          match rSrcMode b o2 with
          | .err e => .err e
          | .ok m o3 =>
            match rRel b o3 with
            | .err e => .err e
            | .ok r o4 => .ok (.app f a m r) o4
    | .ok 4 o =>
      match rBinder b o with
      | .err e => .err e
      | .ok bd o1 =>
        match rSTerm b fuel o1 with
        | .err e => .err e
        | .ok d o2 =>
          match rSTerm b fuel o2 with
          | .err e => .err e
          | .ok body o3 => .ok (.lam bd d body) o3
    | .ok 5 o =>
      match rBinder b o with
      | .err e => .err e
      | .ok bd o1 =>
        match rSTerm b fuel o1 with
        | .err e => .err e
        | .ok d o2 =>
          match rSTerm b fuel o2 with
          | .err e => .err e
          | .ok cod o3 => .ok (.pi bd d cod) o3
    | .ok 6 o =>
      match rBool b o with
      | .err e => .err e
      | .ok nd o1 =>
        match rLetMode b o1 with
        | .err e => .err e
        | .ok lm o2 =>
          match rRel b o2 with
          | .err e => .err e
          | .ok r o3 =>
            match rSTerm b fuel o3 with
            | .err e => .err e
            | .ok ty o4 =>
              match rSTerm b fuel o4 with
              | .err e => .err e
              | .ok val o5 =>
                match rSTerm b fuel o5 with
                | .err e => .err e
                | .ok body o6 => .ok (.letE nd lm r ty val body) o6
    | .ok 7 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok s o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok f o2 =>
          match rSTerm b fuel o2 with
          | .err e => .err e
          | .ok e o3 => .ok (.proj s f e) o3
    | .ok 8 o => match rBigNat b o with | .err e => .err e | .ok n o1 => .ok (.natLit n) o1
    | .ok 9 o => match rString b o with | .err e => .err e | .ok s o1 => .ok (.strLit s) o1
    | .ok 10 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.ref i) o1
    | .ok t _ => .err s!"src: bad sterm tag {t}"

private def wShared (w : WBuf) (s : Shared) : WBuf :=
  wSTerm (wSTermList w s.entries) s.root

private def rShared (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Shared :=
  match rList (rSTerm · fuel ·) b off with
  | .err e => .err e
  | .ok entries o1 =>
    match rSTerm b fuel o1 with
    | .err e => .err e
    | .ok root o2 => .ok { entries, root } o2

private def wRule (w : WBuf) (r : Rule) : WBuf :=
  wTerm (wNat64 (wNat64 w r.ctor) r.fields) r.rhs

private def wRuleListElems (w : WBuf) : List Rule → WBuf
  | [] => w
  | r :: rest => wRuleListElems (wRule w r) rest

private def wRuleList (w : WBuf) (xs : List Rule) : WBuf :=
  wRuleListElems (wNat64 w xs.length) xs

private def rRule (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Rule :=
  match rNat64 b off with
  | .err e => .err e
  | .ok ctor o1 =>
    match rNat64 b o1 with
    | .err e => .err e
    | .ok fields o2 =>
      match rTerm b fuel o2 with
      | .err e => .err e
      | .ok rhs o3 => .ok { ctor, fields, rhs } o3

private def defKindOf : UInt8 → Option DefKind
  | 0 => some .defn | 1 => some .opaq | 2 => some .thm | _ => none

private def safetyOf : UInt8 → Option DefinitionSafety
  | 0 => some .unsaf | 1 => some .safe | 2 => some .part | _ => none

private def quotKindOf : UInt8 → Option QuotKind
  | 0 => some .type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none

private def wDecl (w : WBuf) : Decl → WBuf
  | .defn dk s lv ty val =>
    wTerm (wTerm (wNat64 (wU8 (wU8 (w.push 0) dk.toBits) s.toBits) lv) ty) val
  | .induct sf lv ps is ty cs =>
    wNat64List (wTerm (wNat64 (wNat64 (wNat64 (wBool (w.push 1) sf) lv) ps) is) ty) cs
  | .ctor sf lv ind ci ps fs ty =>
    wTerm (wNat64 (wNat64 (wNat64 (wNat64 (wNat64 (wBool (w.push 2) sf) lv) ind) ci) ps) fs) ty
  | .recr sf k lv ps mo mi is ind rs ty =>
    let w := wNat64 (wNat64 (wNat64 (wNat64 (wNat64 (wNat64 (wBool (wBool (w.push 3) sf) k) lv) ps) mo) mi) is) ind
    wTerm (wRuleList w rs) ty
  | .quot qk lv ty => wTerm (wNat64 (wU8 (w.push 4) qk.toBits) lv) ty
  | .axio sf lv ty => wTerm (wNat64 (wBool (w.push 5) sf) lv) ty
  | .thm s lv ty prf => wShared (wTerm (wNat64 (wU8 (w.push 6) s.toBits) lv) ty) prf

private def rDecl (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Decl :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok dkc o1 =>
      match rU8 b o1 with
      | .err e => .err e
      | .ok sc o2 =>
        match defKindOf dkc, safetyOf sc with
        | some dk, some s =>
          match rNat64 b o2 with
          | .err e => .err e
          | .ok lv o3 =>
            match rTerm b fuel o3 with
            | .err e => .err e
            | .ok ty o4 =>
              match rTerm b fuel o4 with
              | .err e => .err e
              | .ok val o5 => .ok (.defn dk s lv ty val) o5
        | _, _ => .err "src: bad defn bits"
  | .ok 1 o =>
    match rBool b o with
    | .err e => .err e
    | .ok sf o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok lv o2 =>
        match rNat64 b o2 with
        | .err e => .err e
        | .ok ps o3 =>
          match rNat64 b o3 with
          | .err e => .err e
          | .ok is o4 =>
            match rTerm b fuel o4 with
            | .err e => .err e
            | .ok ty o5 =>
              match rList rNat64 b o5 with
              | .err e => .err e
              | .ok cs o6 => .ok (.induct sf lv ps is ty cs) o6
  | .ok 2 o =>
    match rBool b o with
    | .err e => .err e
    | .ok sf o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok lv o2 =>
        match rNat64 b o2 with
        | .err e => .err e
        | .ok ind o3 =>
          match rNat64 b o3 with
          | .err e => .err e
          | .ok ci o4 =>
            match rNat64 b o4 with
            | .err e => .err e
            | .ok ps o5 =>
              match rNat64 b o5 with
              | .err e => .err e
              | .ok fs o6 =>
                match rTerm b fuel o6 with
                | .err e => .err e
                | .ok ty o7 => .ok (.ctor sf lv ind ci ps fs ty) o7
  | .ok 3 o =>
    match rBool b o with
    | .err e => .err e
    | .ok sf o1 =>
      match rBool b o1 with
      | .err e => .err e
      | .ok k o2 =>
        match rNat64 b o2 with
        | .err e => .err e
        | .ok lv o3 =>
          match rNat64 b o3 with
          | .err e => .err e
          | .ok ps o4 =>
            match rNat64 b o4 with
            | .err e => .err e
            | .ok mo o5 =>
              match rNat64 b o5 with
              | .err e => .err e
              | .ok mi o6 =>
                match rNat64 b o6 with
                | .err e => .err e
                | .ok is o7 =>
                  match rNat64 b o7 with
                  | .err e => .err e
                  | .ok ind o8 =>
                    match rList (rRule · fuel ·) b o8 with
                    | .err e => .err e
                    | .ok rs o9 =>
                      match rTerm b fuel o9 with
                      | .err e => .err e
                      | .ok ty o10 => .ok (.recr sf k lv ps mo mi is ind rs ty) o10
  | .ok 4 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok qkc o1 =>
      match quotKindOf qkc with
      | none => .err "src: bad quotKind"
      | some qk =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok lv o2 =>
          match rTerm b fuel o2 with
          | .err e => .err e
          | .ok ty o3 => .ok (.quot qk lv ty) o3
  | .ok 5 o =>
    match rBool b o with
    | .err e => .err e
    | .ok sf o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok lv o2 =>
        match rTerm b fuel o2 with
        | .err e => .err e
        | .ok ty o3 => .ok (.axio sf lv ty) o3
  | .ok 6 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok sc o1 =>
      match safetyOf sc with
      | none => .err "src: bad thm safety"
      | some s =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok lv o2 =>
          match rTerm b fuel o2 with
          | .err e => .err e
          | .ok ty o3 =>
            match rShared b fuel o3 with
            | .err e => .err e
            | .ok prf o4 => .ok (.thm s lv ty prf) o4
  | .ok t _ => .err s!"src: bad decl tag {t}"

private def wConstPair (w : WBuf) (p : CId × ConstEntry) : WBuf :=
  wDecl (wAddr (wCRef (wNat64 w p.1) p.2.ref) p.2.addr) p.2.decl

private def rConstPair (b : ByteArray) (fuel : Nat) (off : Nat) : RRes (CId × ConstEntry) :=
  match rNat64 b off with
  | .err e => .err e
  | .ok c o1 =>
    match rCRef b o1 with
    | .err e => .err e
    | .ok ref o2 =>
      match rAddr b o2 with
      | .err e => .err e
      | .ok addr o3 =>
        match rDecl b fuel o3 with
        | .err e => .err e
        | .ok decl o4 => .ok (c, { ref, addr, decl }) o4

/-! ## `Table`, `Pins`, `Known`, `Program`, `Proposal`, `Checked` -/

private def primOpCode : PrimOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .pow => 5 | .gcd => 6 | .beq => 7 | .ble => 8 | .land => 9
  | .lor => 10 | .xor => 11 | .shiftLeft => 12 | .shiftRight => 13 | .pred => 14

private def primOpOfCode : UInt8 → Option PrimOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div | 4 => some .mod
  | 5 => some .pow | 6 => some .gcd | 7 => some .beq | 8 => some .ble | 9 => some .land
  | 10 => some .lor | 11 => some .xor | 12 => some .shiftLeft | 13 => some .shiftRight
  | 14 => some .pred | _ => none

private def widthCode : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def widthOfCode : UInt8 → Option Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def wWordOp (w : WBuf) : WordOp → WBuf
  | .add => w.push 0 | .sub => w.push 1 | .mul => w.push 2 | .div => w.push 3
  | .mod => w.push 4 | .land => w.push 5 | .lor => w.push 6 | .xor => w.push 7
  | .shiftLeft => w.push 8 | .shiftRight => w.push 9 | .complement => w.push 10
  | .neg => w.push 11 | .decEq => w.push 12 | .decLt => w.push 13 | .decLe => w.push 14
  | .ofNat => w.push 15 | .toNat => w.push 16
  | .convert wd => (w.push 17).push (widthCode wd)
  | .clz64 => w.push 18 | .mulWideLo => w.push 19 | .mulWideHi => w.push 20
  | .divWideQ => w.push 21 | .divWideR => w.push 22 | .addCarryLo => w.push 23
  | .addCarryOut => w.push 24 | .subBorrowLo => w.push 25 | .subBorrowOut => w.push 26

private def rWordOp (b : ByteArray) (off : Nat) : RRes WordOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .add o | .ok 1 o => .ok .sub o | .ok 2 o => .ok .mul o
  | .ok 3 o => .ok .div o | .ok 4 o => .ok .mod o | .ok 5 o => .ok .land o
  | .ok 6 o => .ok .lor o | .ok 7 o => .ok .xor o | .ok 8 o => .ok .shiftLeft o
  | .ok 9 o => .ok .shiftRight o | .ok 10 o => .ok .complement o | .ok 11 o => .ok .neg o
  | .ok 12 o => .ok .decEq o | .ok 13 o => .ok .decLt o | .ok 14 o => .ok .decLe o
  | .ok 15 o => .ok .ofNat o | .ok 16 o => .ok .toNat o
  | .ok 17 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok c o1 => match widthOfCode c with | some wd => .ok (.convert wd) o1 | none => .err "src: bad wd"
  | .ok 18 o => .ok .clz64 o | .ok 19 o => .ok .mulWideLo o | .ok 20 o => .ok .mulWideHi o
  | .ok 21 o => .ok .divWideQ o | .ok 22 o => .ok .divWideR o | .ok 23 o => .ok .addCarryLo o
  | .ok 24 o => .ok .addCarryOut o | .ok 25 o => .ok .subBorrowLo o
  | .ok 26 o => .ok .subBorrowOut o
  | .ok t _ => .err s!"src: bad wordOp {t}"

def arrayOpCode : ArrayOp → UInt8
  | .mk => 0 | .emptyWithCapacity => 1 | .size => 2 | .getInternal => 3
  | .getD => 4 | .set => 5 | .setIfInBounds => 6 | .push => 7
  | .pop => 8 | .extract => 9 | .copySlice => 10 | .swap => 11
  | .toLimbs => 12 | .ofLimbs => 13

private def arrayOpOfCode : UInt8 → Option ArrayOp
  | 0 => some .mk | 1 => some .emptyWithCapacity | 2 => some .size
  | 3 => some .getInternal | 4 => some .getD | 5 => some .set
  | 6 => some .setIfInBounds | 7 => some .push | 8 => some .pop
  | 9 => some .extract | 10 => some .copySlice | 11 => some .swap
  | 12 => some .toLimbs | 13 => some .ofLimbs | _ => none

private def limbOpCode : LimbOp → UInt8
  | .addCarry64 => 0 | .subBorrow64 => 1 | .mulWide64 => 2 | .divWide64 => 3 | .clz64 => 4

private def limbOpOfCode : UInt8 → Option LimbOp
  | 0 => some .addCarry64 | 1 => some .subBorrow64 | 2 => some .mulWide64
  | 3 => some .divWide64 | 4 => some .clz64 | _ => none

private def wResolve (w : WBuf) : Resolve → WBuf
  | .prim op => wU8 (w.push 0) (primOpCode op)
  | .csimp g us thm => wNat64 (wUnivList (wNat64 (w.push 1) g) us) thm
  | .eqn thm body => wTerm (wNat64 (w.push 2) thm) body
  | .case rec => wNat64 (w.push 3) rec
  | .word wd op thm => wNat64 (wWordOp (wU8 (w.push 4) (widthCode wd)) op) thm
  | .array op thm => wNat64 (wU8 (w.push 5) (arrayOpCode op)) thm
  | .limb op thm => wNat64 (wU8 (w.push 6) (limbOpCode op)) thm

private def rResolve (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Resolve :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok c o1 => match primOpOfCode c with | some op => .ok (.prim op) o1 | none => .err "src: bad primOp"
  | .ok 1 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok g o1 =>
      match rList (rUniv · 512 ·) b o1 with
      | .err e => .err e
      | .ok us o2 => match rNat64 b o2 with | .err e => .err e | .ok thm o3 => .ok (.csimp g us thm) o3
  | .ok 2 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok thm o1 => match rTerm b fuel o1 with | .err e => .err e | .ok bd o2 => .ok (.eqn thm bd) o2
  | .ok 3 o => match rNat64 b o with | .err e => .err e | .ok r o1 => .ok (.case r) o1
  | .ok 4 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok wc o1 =>
      match widthOfCode wc with
      | none => .err "src: bad res wd"
      | some wd =>
        match rWordOp b o1 with
        | .err e => .err e
        | .ok op o2 => match rNat64 b o2 with | .err e => .err e | .ok thm o3 => .ok (.word wd op thm) o3
  | .ok 5 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok ac o1 =>
      match arrayOpOfCode ac with
      | none => .err "src: bad arrOp"
      | some op => match rNat64 b o1 with | .err e => .err e | .ok thm o2 => .ok (.array op thm) o2
  | .ok 6 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok lc o1 =>
      match limbOpOfCode lc with
      | none => .err "src: bad limbOp"
      | some op => match rNat64 b o1 with | .err e => .err e | .ok thm o2 => .ok (.limb op thm) o2
  | .ok t _ => .err s!"src: bad resolve tag {t}"

private def wFieldSrc (w : WBuf) : FieldSrc → WBuf
  | .index i => wNat64 (w.push 0) i
  | .proof => w.push 1

private def rFieldSrc (b : ByteArray) (off : Nat) : RRes FieldSrc :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.index i) o1
  | .ok 1 o => .ok .proof o
  | .ok t _ => .err s!"src: bad fieldSrc {t}"

private def wFieldSrcListElems (w : WBuf) : List FieldSrc → WBuf
  | [] => w
  | f :: rest => wFieldSrcListElems (wFieldSrc w f) rest

private def wFieldSrcList (w : WBuf) (xs : List FieldSrc) : WBuf :=
  wFieldSrcListElems (wNat64 w xs.length) xs

private def wRecKind (w : WBuf) : RecKind → WBuf
  | .ordinary => w.push 0
  | .subsingleton pw fs => wFieldSrcList (wPropWhen (w.push 1) pw) fs
  | .empty => w.push 2

private def rRecKind (b : ByteArray) (off : Nat) : RRes RecKind :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .ordinary o
  | .ok 1 o =>
    match rPropWhen b o with
    | .err e => .err e
    | .ok pw o1 => match rList rFieldSrc b o1 with | .err e => .err e | .ok fs o2 => .ok (.subsingleton pw fs) o2
  | .ok 2 o => .ok .empty o
  | .ok t _ => .err s!"src: bad recKind {t}"

private def wGuess (w : WBuf) (g : GuessEntry) : WBuf :=
  wOptNat64 (wNat64 (wNat64 (wNat64 w g.checker) g.arity) g.thm) g.comp?

private def rGuess (b : ByteArray) (off : Nat) : RRes GuessEntry :=
  match rNat64 b off with
  | .err e => .err e
  | .ok checker o1 =>
    match rNat64 b o1 with
    | .err e => .err e
    | .ok arity o2 =>
      match rNat64 b o2 with
      | .err e => .err e
      | .ok thm o3 =>
        match rOption rNat64 b o3 with
        | .err e => .err e
        | .ok comp? o4 => .ok { checker, arity, thm, comp? } o4

private def rPair {α β : Type} (fa : ByteArray → Nat → RRes α) (fb : ByteArray → Nat → RRes β)
    (b : ByteArray) (off : Nat) : RRes (α × β) :=
  match fa b off with
  | .err e => .err e
  | .ok a o1 => match fb b o1 with | .err e => .err e | .ok x o2 => .ok (a, x) o2

private def wResolvePairsElems (w : WBuf) : List (Nat × Resolve) → WBuf
  | [] => w
  | (k, v) :: rest => wResolvePairsElems (wResolve (wNat64 w k) v) rest

private def wRecKindPairsElems (w : WBuf) : List (Nat × RecKind) → WBuf
  | [] => w
  | (k, v) :: rest => wRecKindPairsElems (wRecKind (wNat64 w k) v) rest

private def wNatPairElems (w : WBuf) : List (Nat × Nat) → WBuf
  | [] => w
  | (k, v) :: rest => wNatPairElems (wNat64 (wNat64 w k) v) rest

private def wNatUnitKeysElems (w : WBuf) : List (Nat × Unit) → WBuf
  | [] => w
  | (k, _) :: rest => wNatUnitKeysElems (wNat64 w k) rest

private def wGuessPairsElems (w : WBuf) : List (Nat × GuessEntry) → WBuf
  | [] => w
  | (k, v) :: rest => wGuessPairsElems (wGuess (wNat64 w k) v) rest

private def wTable (w : WBuf) (t : Table) : WBuf :=
  let resL := t.resolve.toList
  let w := wResolvePairsElems (wNat64 w resL.length) resL
  let rkL := t.recKind.toList
  let w := wRecKindPairsElems (wNat64 w rkL.length) rkL
  let lzL := t.lazy.toList
  let w := wNatPairElems (wNat64 w lzL.length) lzL
  let inlL := t.inline.toList
  let w := wNatUnitKeysElems (wNat64 w inlL.length) inlL
  let opqL := t.opaqueByValue.toList
  let w := wNatUnitKeysElems (wNat64 w opqL.length) opqL
  let gsL := t.guess.toList
  wGuessPairsElems (wNat64 w gsL.length) gsL

private def rTable (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Table :=
  match rList (rPair rNat64 (rResolve · fuel ·)) b off with
  | .err e => .err e
  | .ok res o1 =>
    match rList (rPair rNat64 rRecKind) b o1 with
    | .err e => .err e
    | .ok rk o2 =>
      match rList (rPair rNat64 rNat64) b o2 with
      | .err e => .err e
      | .ok lz o3 =>
        match rList rNat64 b o3 with
        | .err e => .err e
        | .ok inl o4 =>
          match rList rNat64 b o4 with
          | .err e => .err e
          | .ok opq o5 =>
            match rList (rPair rNat64 rGuess) b o5 with
            | .err e => .err e
            | .ok gs o6 =>
              .ok {
                resolve := NatMap.ofList res
                recKind := NatMap.ofList rk
                lazy := NatMap.ofList lz
                inline := inl.foldl NatSet.insert .leaf
                opaqueByValue := opq.foldl NatSet.insert .leaf
                guess := NatMap.ofList gs } o6

private def wPrimBigNatElems (w : WBuf) : List (PrimOp × Nat) → WBuf
  | [] => w
  | (op, n) :: rest => wPrimBigNatElems (wBigNat (wU8 w (primOpCode op)) n) rest

private def wWidthBigNatElems (w : WBuf) : List (Width × Nat) → WBuf
  | [] => w
  | (wd, n) :: rest => wWidthBigNatElems (wBigNat (wU8 w (widthCode wd)) n) rest

private def wWordOpBigNatElems (w : WBuf) : List ((Width × WordOp) × Nat) → WBuf
  | [] => w
  | ((wd, op), n) :: rest => wWordOpBigNatElems (wBigNat (wWordOp (wU8 w (widthCode wd)) op) n) rest

def wPins (w : WBuf) (p : Pins) : WBuf :=
  let w := wOptBigNat w p.nat
  let w := wOptBigNat w p.natZero
  let w := wOptBigNat w p.natSucc
  let w := wOptBigNat w p.natRec
  let w := wOptBigNat w p.bool
  let w := wOptBigNat w p.boolTrue
  let w := wOptBigNat w p.boolFalse
  let w := wOptBigNat w p.eq
  let w := wOptBigNat w p.decIsFalse
  let w := wOptBigNat w p.decIsTrue
  let w := wPrimBigNatElems (wNat64 w p.prims.length) p.prims
  let w := wBigNatList w p.stdAxioms
  let w := wBigNatList w p.opaqueByValue
  let w := wOptBigNat w p.natLe
  let w := wWidthBigNatElems (wNat64 w p.wordTypes.length) p.wordTypes
  let w := wWidthBigNatElems (wNat64 w p.wordCtors.length) p.wordCtors
  let w := wOptBigNat w p.bitVecOfFin
  let w := wOptBigNat w p.finMk
  let w := wWordOpBigNatElems (wNat64 w p.wordOps.length) p.wordOps
  let w := wOptBigNat w p.arrayMk
  let w := wOptBigNat w p.listNil
  let w := wOptBigNat w p.listCons
  let w := wOptBigNat w p.prodMk
  let w := wOptBigNat w p.stringOfByteArray
  wOptBigNat w p.byteArrayMk

private def rPrimOp (b : ByteArray) (off : Nat) : RRes PrimOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match primOpOfCode c with | some op => .ok op o | none => .err "src: bad primOp"

private def rWidth (b : ByteArray) (off : Nat) : RRes Width :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match widthOfCode c with | some wd => .ok wd o | none => .err "src: bad width"

def rPins (b : ByteArray) (off : Nat) : RRes Pins :=
  match rOption rBigNat b off with
  | .err e => .err e | .ok nat o1 => match rOption rBigNat b o1 with
  | .err e => .err e | .ok natZero o2 => match rOption rBigNat b o2 with
  | .err e => .err e | .ok natSucc o3 => match rOption rBigNat b o3 with
  | .err e => .err e | .ok natRec o4 => match rOption rBigNat b o4 with
  | .err e => .err e | .ok bool o5 => match rOption rBigNat b o5 with
  | .err e => .err e | .ok boolTrue o6 => match rOption rBigNat b o6 with
  | .err e => .err e | .ok boolFalse o7 => match rOption rBigNat b o7 with
  | .err e => .err e | .ok eq o8 => match rOption rBigNat b o8 with
  | .err e => .err e | .ok decIsFalse o9 => match rOption rBigNat b o9 with
  | .err e => .err e | .ok decIsTrue o10 => match rList (rPair rPrimOp rBigNat) b o10 with
  | .err e => .err e | .ok prims o11 => match rList rBigNat b o11 with
  | .err e => .err e | .ok stdAxioms o12 => match rList rBigNat b o12 with
  | .err e => .err e | .ok opaqueByValue o13 => match rOption rBigNat b o13 with
  | .err e => .err e | .ok natLe o14 => match rList (rPair rWidth rBigNat) b o14 with
  | .err e => .err e | .ok wordTypes o15 => match rList (rPair rWidth rBigNat) b o15 with
  | .err e => .err e | .ok wordCtors o16 => match rOption rBigNat b o16 with
  | .err e => .err e | .ok bitVecOfFin o17 => match rOption rBigNat b o17 with
  | .err e => .err e | .ok finMk o18 => match rList (rPair (rPair rWidth rWordOp) rBigNat) b o18 with
  | .err e => .err e | .ok wordOps o19 => match rOption rBigNat b o19 with
  | .err e => .err e | .ok arrayMk o20 => match rOption rBigNat b o20 with
  | .err e => .err e | .ok listNil o21 => match rOption rBigNat b o21 with
  | .err e => .err e | .ok listCons o22 => match rOption rBigNat b o22 with
  | .err e => .err e | .ok prodMk o23 => match rOption rBigNat b o23 with
  | .err e => .err e | .ok stringOfByteArray o24 => match rOption rBigNat b o24 with
  | .err e => .err e | .ok byteArrayMk o25 =>
    .ok { nat, natZero, natSucc, natRec, bool, boolTrue, boolFalse, eq, decIsFalse, decIsTrue,
          prims, stdAxioms, opaqueByValue, natLe, wordTypes, wordCtors, bitVecOfFin, finMk,
          wordOps, arrayMk, listNil, listCons, prodMk, stringOfByteArray, byteArrayMk } o25

private def wWidthNatElems (w : WBuf) : List (Width × Nat) → WBuf
  | [] => w
  | (wd, n) :: rest => wWidthNatElems (wNat64 (wU8 w (widthCode wd)) n) rest

private def wKnown (w : WBuf) (k : Known) : WBuf :=
  let w := wOptNat64 w k.nat
  let w := wOptNat64 w k.natZero
  let w := wOptNat64 w k.natSucc
  let w := wOptNat64 w k.natRec
  let w := wOptNat64 w k.bool
  let w := wOptNat64 w k.boolTrue
  let w := wOptNat64 w k.boolFalse
  let w := wOptNat64 w k.eq
  let w := wOptNat64 w k.decIsFalse
  let w := wOptNat64 w k.decIsTrue
  let w := wWidthNatElems (wNat64 w k.wordCtors.length) k.wordCtors
  let w := wOptNat64 w k.bitVecOfFin
  let w := wOptNat64 w k.finMk
  let w := wOptNat64 w k.arrayMk
  let w := wOptNat64 w k.listNil
  let w := wOptNat64 w k.listCons
  let w := wOptNat64 w k.prodMk
  let w := wOptNat64 w k.uint64
  let w := wOptNat64 w k.stringOfByteArray
  let w := wOptNat64 w k.byteArrayMk
  let w := wOptNat64 w k.uint8
  wPins w k.pins

private def rKnown (b : ByteArray) (off : Nat) : RRes Known :=
  match rOption rNat64 b off with
  | .err e => .err e | .ok nat o1 => match rOption rNat64 b o1 with
  | .err e => .err e | .ok natZero o2 => match rOption rNat64 b o2 with
  | .err e => .err e | .ok natSucc o3 => match rOption rNat64 b o3 with
  | .err e => .err e | .ok natRec o4 => match rOption rNat64 b o4 with
  | .err e => .err e | .ok bool o5 => match rOption rNat64 b o5 with
  | .err e => .err e | .ok boolTrue o6 => match rOption rNat64 b o6 with
  | .err e => .err e | .ok boolFalse o7 => match rOption rNat64 b o7 with
  | .err e => .err e | .ok eq o8 => match rOption rNat64 b o8 with
  | .err e => .err e | .ok decIsFalse o9 => match rOption rNat64 b o9 with
  | .err e => .err e | .ok decIsTrue o10 => match rList (rPair rWidth rNat64) b o10 with
  | .err e => .err e | .ok wordCtors o11 => match rOption rNat64 b o11 with
  | .err e => .err e | .ok bitVecOfFin o12 => match rOption rNat64 b o12 with
  | .err e => .err e | .ok finMk o13 => match rOption rNat64 b o13 with
  | .err e => .err e | .ok arrayMk o14 => match rOption rNat64 b o14 with
  | .err e => .err e | .ok listNil o15 => match rOption rNat64 b o15 with
  | .err e => .err e | .ok listCons o16 => match rOption rNat64 b o16 with
  | .err e => .err e | .ok prodMk o17 => match rOption rNat64 b o17 with
  | .err e => .err e | .ok uint64 o18 => match rOption rNat64 b o18 with
  | .err e => .err e | .ok stringOfByteArray o19 => match rOption rNat64 b o19 with
  | .err e => .err e | .ok byteArrayMk o20 => match rOption rNat64 b o20 with
  | .err e => .err e | .ok uint8 o21 => match rPins b o21 with
  | .err e => .err e | .ok pins o22 =>
    .ok { nat, natZero, natSucc, natRec, bool, boolTrue, boolFalse, eq, decIsFalse, decIsTrue,
          wordCtors, bitVecOfFin, finMk, arrayMk, listNil, listCons, prodMk, uint64,
          stringOfByteArray, byteArrayMk, uint8, pins } o22

private def wConstPairElems (w : WBuf) : List (CId × ConstEntry) → WBuf
  | [] => w
  | p :: rest => wConstPairElems (wConstPair w p) rest

private def wAddrNatElems (w : WBuf) : List (Address × Nat) → WBuf
  | [] => w
  | (a, n) :: rest => wAddrNatElems (wNat64 (wAddr w a) n) rest

private def wSrcProgram (w : WBuf) (p : IxCC.Src.Program) : WBuf :=
  let csL := p.consts.toList
  let w := wConstPairElems (wNat64 w csL.length) csL
  let w := wNat64 w p.size
  let w := wTable w p.table
  let w := wAddrNatElems (wNat64 w p.roots.length) p.roots
  let w := wKnown w p.known
  let bysL := p.byStatement.toList
  wNatUnitKeysElems (wNat64 w bysL.length) bysL

private def rSrcProgram (b : ByteArray) (fuel : Nat) (off : Nat) : RRes IxCC.Src.Program :=
  match rList (rConstPair · fuel ·) b off with
  | .err e => .err e | .ok cs o1 => match rNat64 b o1 with
  | .err e => .err e | .ok size o2 => match rTable b fuel o2 with
  | .err e => .err e | .ok table o3 => match rList (rPair rAddr rNat64) b o3 with
  | .err e => .err e | .ok roots o4 => match rKnown b o4 with
  | .err e => .err e | .ok known o5 => match rList rNat64 b o5 with
  | .err e => .err e | .ok bys o6 =>
    .ok { consts := NatMap.ofList cs, size, table, roots, known,
          byStatement := bys.foldl NatSet.insert .leaf } o6

private def propKindCode : ProposalKind → UInt8
  | .eqn => 0 | .csimp => 1 | .lazy => 2 | .inline => 3 | .case => 4
  | .word => 5 | .array => 6 | .limb => 7 | .guess => 8

private def propKindOfCode : UInt8 → Option ProposalKind
  | 0 => some .eqn | 1 => some .csimp | 2 => some .lazy | 3 => some .inline | 4 => some .case
  | 5 => some .word | 6 => some .array | 7 => some .limb | 8 => some .guess | _ => none

def wProposal (w : WBuf) (pr : Proposal) : WBuf :=
  let w := wAddr (wU8 w (propKindCode pr.kind)) pr.subject
  let w := wOptAddr w pr.theorem?
  let w := wOptAddr w pr.target?
  let w := wOptNat64 w pr.arity?
  let w := wOptAddr w pr.checker?
  let w := wOptAddr w pr.comp?
  wOptString w pr.name?

def rProposal (b : ByteArray) (off : Nat) : RRes Proposal :=
  match rU8 b off with
  | .err e => .err e
  | .ok kc o1 =>
    match propKindOfCode kc with
    | none => .err "src: bad propKind"
    | some kind =>
      match rAddr b o1 with
      | .err e => .err e | .ok subject o2 => match rOption rAddr b o2 with
      | .err e => .err e | .ok theorem? o3 => match rOption rAddr b o3 with
      | .err e => .err e | .ok target? o4 => match rOption rNat64 b o4 with
      | .err e => .err e | .ok arity? o5 => match rOption rAddr b o5 with
      | .err e => .err e | .ok checker? o6 => match rOption rAddr b o6 with
      | .err e => .err e | .ok comp? o7 => match rOption rString b o7 with
      | .err e => .err e | .ok name? o8 =>
        .ok { kind, subject, theorem?, target?, arity?, checker?, comp?, name? } o8

private def wTermKey (w : WBuf) : TermKey → WBuf
  | .value c => wNat64 (w.push 0) c
  | .eqn c => wNat64 (w.push 1) c
  | .rule r j => wNat64 (wNat64 (w.push 2) r) j

private def rTermKey (b : ByteArray) (off : Nat) : RRes TermKey :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.value c) o1
  | .ok 1 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.eqn c) o1
  | .ok 2 o =>
    match rNat64 b o with
    | .err e => .err e
    | .ok r o1 => match rNat64 b o1 with | .err e => .err e | .ok j o2 => .ok (.rule r j) o2
  | .ok t _ => .err s!"src: bad termKey {t}"

private def wFieldClass (w : WBuf) : FieldClass → WBuf
  | .keep => w.push 0
  | .proof pw => wPropWhen (w.push 1) pw
  | .type => w.push 2

private def rFieldClass (b : ByteArray) (off : Nat) : RRes FieldClass :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .keep o
  | .ok 1 o => match rPropWhen b o with | .err e => .err e | .ok pw o1 => .ok (.proof pw) o1
  | .ok 2 o => .ok .type o
  | .ok t _ => .err s!"src: bad fieldClass {t}"

private def wRelListElems (w : WBuf) : List Rel → WBuf
  | [] => w
  | r :: rest => wRelListElems (wRel w r) rest

private def wConstRel (w : WBuf) (cr : ConstRel) : WBuf :=
  wRelListElems (wNat64 (wRel w cr.result) cr.params.length) cr.params

private def rConstRel (b : ByteArray) (off : Nat) : RRes ConstRel :=
  match rRel b off with
  | .err e => .err e
  | .ok result o1 => match rList rRel b o1 with | .err e => .err e | .ok params o2 => .ok { result, params } o2

private def wFieldClassListElems (w : WBuf) : List FieldClass → WBuf
  | [] => w
  | fc :: rest => wFieldClassListElems (wFieldClass w fc) rest

private def wCtorRel (w : WBuf) (cr : CtorRel) : WBuf :=
  wFieldClassListElems (wNat64 w cr.fields.length) cr.fields

private def rCtorRel (b : ByteArray) (off : Nat) : RRes CtorRel :=
  match rList rFieldClass b off with | .err e => .err e | .ok fields o1 => .ok { fields } o1

private def wTermKeyListElems (w : WBuf) : List TermKey → WBuf
  | [] => w
  | tk :: rest => wTermKeyListElems (wTermKey w tk) rest

private def wInstanceElems (w : WBuf) : List (Nat × List Bool) → WBuf
  | [] => w
  | (c, bs) :: rest => wInstanceElems (wBoolList (wNat64 w c) bs) rest

private def wConstRelPairsElems (w : WBuf) : List (Nat × ConstRel) → WBuf
  | [] => w
  | (c, cr) :: rest => wConstRelPairsElems (wConstRel (wNat64 w c) cr) rest

private def wCtorRelPairsElems (w : WBuf) : List (Nat × CtorRel) → WBuf
  | [] => w
  | (c, cr) :: rest => wCtorRelPairsElems (wCtorRel (wNat64 w c) cr) rest

private def wChecked (w : WBuf) (ch : Checked) : WBuf :=
  let w := wTermKeyListElems (wNat64 w ch.keys.length) ch.keys
  let w := wNat64List w ch.reached
  let w := wInstanceElems (wNat64 w ch.instances.length) ch.instances
  let csL := ch.consts.toList
  let w := wConstRelPairsElems (wNat64 w csL.length) csL
  let ctL := ch.ctors.toList
  wCtorRelPairsElems (wNat64 w ctL.length) ctL

private def rChecked (b : ByteArray) (off : Nat) : RRes Checked :=
  match rList rTermKey b off with
  | .err e => .err e | .ok keys o1 => match rList rNat64 b o1 with
  | .err e => .err e | .ok reached o2 => match rList (rPair rNat64 (rList rBool)) b o2 with
  | .err e => .err e | .ok instances o3 => match rList (rPair rNat64 rConstRel) b o3 with
  | .err e => .err e | .ok consts o4 => match rList (rPair rNat64 rCtorRel) b o4 with
  | .err e => .err e | .ok ctors o5 =>
    .ok { keys, reached, instances, consts := NatMap.ofList consts, ctors := NatMap.ofList ctors } o5

private def wDiag (w : WBuf) (d : Option IxCC.Lam.Prim × String) : WBuf :=
  wString (wOptPrim w d.1) d.2

private def wDiagListElems (w : WBuf) : List (Option IxCC.Lam.Prim × String) → WBuf
  | [] => w
  | d :: rest => wDiagListElems (wDiag w d) rest

private def wArrayOpNatElems (w : WBuf) : List (ArrayOp × Nat) → WBuf
  | [] => w
  | (op, n) :: rest => wArrayOpNatElems (wNat64 (wU8 w (arrayOpCode op)) n) rest

private def wAddrPairArrLoop (arr : Array (Address × Address)) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w =>
    if h : i < arr.size then
      let p := arr[i]
      wAddrPairArrLoop arr rem (i + 1) (wAddr (wAddr w p.1) p.2)
    else w

private def wProposalArrLoop (arr : Array Proposal) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w =>
    if h : i < arr.size then
      wProposalArrLoop arr rem (i + 1) (wProposal w arr[i])
    else w

private def rDiag (b : ByteArray) (off : Nat) : RRes (Option IxCC.Lam.Prim × String) :=
  match rOption rPrim b off with
  | .err e => .err e
  | .ok op? o1 => match rString b o1 with | .err e => .err e | .ok msg o2 => .ok (op?, msg) o2

def rArrayOp (b : ByteArray) (off : Nat) : RRes ArrayOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o => match arrayOpOfCode c with | some op => .ok op o | none => .err "src: bad arrayOp"

def encodeIngressOut (o : IngressOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wStringList w o.names
  let w := wNat64 w o.nUser
  let w := wPrimList w o.natEntries
  let w := wDiagListElems (wNat64 w o.natDiags.length) o.natDiags
  let w := wArrayOpNatElems (wNat64 w o.natRepEqns.length) o.natRepEqns
  let w := wAddrPairArrLoop o.natCands o.natCands.size 0 (wNat64 w o.natCands.size)
  let w := wProposalArrLoop o.proposals o.proposals.size 0 (wNat64 w o.proposals.size)
  wSrcProgram w o.program

def decodeIngressOut (b : ByteArray) : Except String IngressOut :=
  let fuel := b.size + 64
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rList rString b o3 with
  | .err e => .error e | .ok names o4 => match rNat64 b o4 with
  | .err e => .error e | .ok nUser o5 => match rList rPrim b o5 with
  | .err e => .error e | .ok natEntries o6 => match rList rDiag b o6 with
  | .err e => .error e | .ok natDiags o7 => match rList (rPair rArrayOp rNat64) b o7 with
  | .err e => .error e | .ok natRepEqns o8 => match rArray (rPair rAddr rAddr) b o8 with
  | .err e => .error e | .ok natCands o8b => match rArray rProposal b o8b with
  | .err e => .error e | .ok proposals o9 => match rSrcProgram b fuel o9 with
  | .err e => .error e | .ok program o10 =>
    if o10 != b.size then .error s!"src ingress: trailing bytes ({b.size - o10})"
    else .ok { cmd, flags, packTail, names, nUser, natEntries, natDiags, natRepEqns, natCands, proposals, program }

def encodeSrcCheckedOut (o : SrcCheckedOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wStringList w o.names
  let w := wNat64 w o.nUser
  let w := wPrimList w o.natEntries
  let w := wDiagListElems (wNat64 w o.natDiags.length) o.natDiags
  let w := wNat64 w o.reachedCount
  let w := wSrcProgram w o.program
  wChecked w o.checked

def decodeSrcCheckedOut (b : ByteArray) : Except String SrcCheckedOut :=
  let fuel := b.size + 64
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rList rString b o3 with
  | .err e => .error e | .ok names o4 => match rNat64 b o4 with
  | .err e => .error e | .ok nUser o5 => match rList rPrim b o5 with
  | .err e => .error e | .ok natEntries o6 => match rList rDiag b o6 with
  | .err e => .error e | .ok natDiags o7 => match rNat64 b o7 with
  | .err e => .error e | .ok reachedCount o8 => match rSrcProgram b fuel o8 with
  | .err e => .error e | .ok program o9 => match rChecked b o9 with
  | .err e => .error e | .ok checked o10 =>
    if o10 != b.size then .error s!"src checked: trailing bytes ({b.size - o10})"
    else .ok { cmd, flags, packTail, names, nUser, natEntries, natDiags, reachedCount, program, checked }

end IxCC.Bootstrap.SelfHost.SrcCodec
