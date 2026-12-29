import IxOS.DevCompiler.Abi

/-!
# `IxOS.DevCompiler.IxonDecode` — Zero-`NatLib` Single-Constant Ixon v6 Decoder & Relevance Expander

Decodes a single Ixon v6 constant record (`ConstantInfo`, `sharing`, optional `refs`,
`univs`, `binders`) directly from a byte list with ZERO `NatLib` dependencies, and
performs local pre-order `BinderBlock` + `sharing` expansion at a given `univZeroProf`
so every `lam`/`all` carries its exact level-polymorphic erasure flag (`erased : Bool`).
-/

set_option autoImplicit false

namespace IxOS.DevCompiler.IxonDecode

open IxOS.Fs
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.DevCompiler.Abi

/-! ## 1. Compact Zero-`NatLib` Ixon AST & Annotated `CExpr` -/

inductive DevUniv where
  | zero
  | succ (u : DevUniv)
  | max  (a b : DevUniv)
  | imax (a b : DevUniv)
  | var  (idx : UInt64)

inductive DevExpr where
  | sort  (uIdx : UInt64)
  | var   (dbIdx : UInt64)
  | ref   (refIdx : UInt64) (us : List UInt64)
  | recur (mutIdx : UInt64) (us : List UInt64)
  | prj   (indRefIdx fieldIdx : UInt64) (e : DevExpr)
  | str   (refIdx : UInt64)
  | nat   (refIdx : UInt64)
  | app   (fn arg : DevExpr)
  | lam   (ty body : DevExpr)
  | all   (ty body : DevExpr)
  | letE  (nonDep : Bool) (ty val body : DevExpr)
  | share (idx : UInt64)

inductive DevBinderNode where
  | never     (erasedMode : Bool)
  | zero      (erasedMode : Bool)
  | ifAllZero (params : List UInt64) (erasedMode : Bool)
  | share     (variant : UInt64)
  | undecided (erasedMode : Bool)

structure DevBinderBlock where
  shared  : Bool
  index   : UInt64
  variant : UInt64
  nodes   : List DevBinderNode

structure DevDef where
  kind  : UInt64 -- 0 = defn, 1 = opaq, 2 = thm
  lvls  : UInt64
  typ   : DevExpr
  value : DevExpr

structure DevRecrRule where
  fields : UInt64
  rhs    : DevExpr

structure DevRecr where
  lvls    : UInt64
  params  : UInt64
  indices : UInt64
  motives : UInt64
  minors  : UInt64
  typ     : DevExpr
  rules   : List DevRecrRule

structure DevCtor where
  lvls   : UInt64
  cidx   : UInt64
  params : UInt64
  fields : UInt64
  typ    : DevExpr

structure DevInd where
  lvls    : UInt64
  params  : UInt64
  indices : UInt64
  typ     : DevExpr
  ctors   : List DevCtor

inductive DevMutConst where
  | defn (d : DevDef)
  | indc (i : DevInd)
  | recr (r : DevRecr)

inductive DevConstInfo where
  | defn (d : DevDef)
  | recr (r : DevRecr)
  | axio (lvls : UInt64) (typ : DevExpr)
  | quot (kind lvls : UInt64) (typ : DevExpr) -- kind: 0=type, 1=ctor, 2=lift, 3=ind
  | cPrj (idx cidx : UInt64)
  | rPrj (idx : UInt64)
  | iPrj (idx : UInt64)
  | dPrj (idx : UInt64)
  | muts (ms : List DevMutConst)

structure DevConstant where
  info    : DevConstInfo
  sharing : List DevExpr
  univs   : List DevUniv
  binders : List DevBinderBlock

/-- Share-expanded, relevance-annotated expression ready for single-pass x86-64 codegen. -/
inductive CExpr where
  | erased
  | var   (dbIdx : UInt64)
  | ref   (refIdx : UInt64) (calleeProf : UInt64)
  | recur (mutIdx : UInt64) (calleeProf : UInt64)
  | prj   (indRefIdx fieldIdx : UInt64) (e : CExpr)
  | nat   (blobRefIdx : UInt64)
  | str   (blobRefIdx : UInt64)
  | app   (fn arg : CExpr)
  | lam   (binderErased : Bool) (body : CExpr)
  | letE  (valErased : Bool) (val body : CExpr)

/-! ## 2. Zero-`NatLib` TagN0 / TagN2 / TagN4 Cursor Readers -/

private def readLE2 : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: rest => some (b0.toUInt64 ||| (b1.toUInt64 <<< 8), rest)
  | _ => none

private def readLE3 : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: rest =>
    some (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16), rest)
  | _ => none

def readTagN0 : List UInt8 → Option (UInt64 × List UInt8)
  | [] => none
  | b :: rest =>
    let bu := b.toUInt64
    if u64LtFull bu 128 then some (bu, rest)
    else if u64LtFull bu 192 then
      match rest with
      | b1 :: r1 => some ((128 : UInt64) + (((bu - 128) <<< 8) ||| b1.toUInt64), r1)
      | [] => none
    else if u64Eq bu 192 then
      match readLE2 rest with
      | some (v, r1) => some ((16512 : UInt64) + v, r1)
      | none => none
    else if u64Eq bu 193 then
      match readLE3 rest with
      | some (v, r1) => some ((82048 : UInt64) + v, r1)
      | none => none
    else if u64Eq bu 194 then
      match decU32LE rest with
      | some (v, r1) => some ((16859264 : UInt64) + v, r1)
      | none => none
    else if u64Eq bu 195 then
      match decU64LE rest with
      | some (v, r1) => some ((4311826560 : UInt64) + v, r1)
      | none => none
    else none

def readTagN2 : List UInt8 → Option (UInt64 × UInt64 × List UInt8)
  | [] => none
  | b :: rest =>
    let flag := (b >>> 6).toUInt64
    let p := (b &&& 0x3F).toUInt64
    if u64LtFull p 32 then some (flag, p, rest)
    else if u64LtFull p 48 then
      match rest with
      | b1 :: r1 => some (flag, (32 : UInt64) + (((p - 32) <<< 8) ||| b1.toUInt64), r1)
      | [] => none
    else if u64Eq p 48 then
      match readLE2 rest with
      | some (v, r1) => some (flag, (4128 : UInt64) + v, r1)
      | none => none
    else if u64Eq p 49 then
      match readLE3 rest with
      | some (v, r1) => some (flag, (69664 : UInt64) + v, r1)
      | none => none
    else if u64Eq p 50 then
      match decU32LE rest with
      | some (v, r1) => some (flag, (16846880 : UInt64) + v, r1)
      | none => none
    else if u64Eq p 51 then
      match decU64LE rest with
      | some (v, r1) => some (flag, (4311814176 : UInt64) + v, r1)
      | none => none
    else none

def readTagN4 : List UInt8 → Option (UInt64 × UInt64 × List UInt8)
  | [] => none
  | b :: rest =>
    let flag := (b >>> 4).toUInt64
    let p := (b &&& 0x0F).toUInt64
    if u64LtFull p 8 then some (flag, p, rest)
    else if u64LtFull p 12 then
      match rest with
      | b1 :: r1 => some (flag, (8 : UInt64) + (((p - 8) <<< 8) ||| b1.toUInt64), r1)
      | [] => none
    else if u64Eq p 12 then
      match readLE2 rest with
      | some (v, r1) => some (flag, (1032 : UInt64) + v, r1)
      | none => none
    else if u64Eq p 13 then
      match readLE3 rest with
      | some (v, r1) => some (flag, (66568 : UInt64) + v, r1)
      | none => none
    else if u64Eq p 14 then
      match decU32LE rest with
      | some (v, r1) => some (flag, (16843784 : UInt64) + v, r1)
      | none => none
    else
      match decU64LE rest with
      | some (v, r1) => some (flag, (4311811080 : UInt64) + v, r1)
      | none => none

private def readTagN0ListGo (n : UInt64) (acc : List UInt64) (bs : List UInt8) :
    Option (List UInt64 × List UInt8) :=
  match _h : n.toNat with
  | 0 => some (revAcc [] acc, bs)
  | _ + 1 =>
    match readTagN0 bs with
    | none => none
    | some (v, rest) => readTagN0ListGo (n - 1) (v :: acc) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def dropBytesU64 (n : UInt64) (bs : List UInt8) : Option (List UInt8) :=
  match _h : n.toNat with
  | 0 => some bs
  | _ + 1 =>
    match bs with
    | [] => none
    | _ :: rest => dropBytesU64 (n - 1) rest
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-! ## 3. Explicit-Stack `DevExpr` Reader -/

private inductive ReadOp where
  | read
  | appBase (k : UInt64)
  | appArg  (rem : UInt64)
  | lamRest (rem k : UInt64)
  | lamEnd  (k : UInt64)
  | allRest (rem k : UInt64)
  | allEnd  (k : UInt64)
  | prjEnd  (tyIdx field : UInt64)
  | letEnd  (nonDep : Bool)

private def popBindersGo (k : UInt64) (vals acc : List DevExpr) :
    Option (List DevExpr × List DevExpr) :=
  match _h : k.toNat with
  | 0 => some (acc, vals)
  | _ + 1 =>
    match vals with
    | [] => none
    | v :: rest => popBindersGo (k - 1) rest (v :: acc)
termination_by k.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def foldLams : List DevExpr → DevExpr → DevExpr
  | [], body => body
  | ty :: rest, body => .lam ty (foldLams rest body)

private def foldAlls : List DevExpr → DevExpr → DevExpr
  | [], body => body
  | ty :: rest, body => .all ty (foldAlls rest body)

private def readExprGo (fuel : UInt64) (bs : List UInt8)
    (stk : List ReadOp) (vals : List DevExpr) : Except String (DevExpr × List UInt8) :=
  match _h : fuel.toNat with
  | 0 => .error "dev-decode: expr fuel exhausted"
  | _ + 1 =>
    match stk with
    | [] =>
      match vals with
      | [v] => .ok (v, bs)
      | _ => .error "dev-decode: expr stack mismatch"
    | op :: stk1 =>
      match op with
      | .read =>
        match readTagN4 bs with
        | none => .error "dev-decode: EOF in expr"
        | some (flag, val, r1) =>
          if u64Eq flag 0 then readExprGo (fuel - 1) r1 stk1 (.sort val :: vals)
          else if u64Eq flag 1 then readExprGo (fuel - 1) r1 stk1 (.var val :: vals)
          else if u64Eq flag 2 then
            match readTagN0 r1 with
            | none => .error "dev-decode: EOF in ref"
            | some (refIdx, r2) =>
              match readTagN0ListGo val [] r2 with
              | none => .error "dev-decode: EOF in ref univs"
              | some (us, r3) => readExprGo (fuel - 1) r3 stk1 (.ref refIdx us :: vals)
          else if u64Eq flag 3 then
            match readTagN0 r1 with
            | none => .error "dev-decode: EOF in recur"
            | some (mutIdx, r2) =>
              match readTagN0ListGo val [] r2 with
              | none => .error "dev-decode: EOF in recur univs"
              | some (us, r3) => readExprGo (fuel - 1) r3 stk1 (.recur mutIdx us :: vals)
          else if u64Eq flag 4 then
            match readTagN0 r1 with
            | none => .error "dev-decode: EOF in prj"
            | some (tyIdx, r2) =>
              readExprGo (fuel - 1) r2 (.read :: .prjEnd tyIdx val :: stk1) vals
          else if u64Eq flag 5 then readExprGo (fuel - 1) r1 stk1 (.str val :: vals)
          else if u64Eq flag 6 then readExprGo (fuel - 1) r1 stk1 (.nat val :: vals)
          else if u64Eq flag 7 then
            if u64Eq val 0 then .error "dev-decode: empty app spine"
            else readExprGo (fuel - 1) r1 (.read :: .appBase val :: stk1) vals
          else if u64Eq flag 8 then
            if u64Eq val 0 then .error "dev-decode: empty lam"
            else readExprGo (fuel - 1) r1 (.read :: .lamRest (val - 1) val :: stk1) vals
          else if u64Eq flag 9 then
            if u64Eq val 0 then .error "dev-decode: empty all"
            else readExprGo (fuel - 1) r1 (.read :: .allRest (val - 1) val :: stk1) vals
          else if u64Eq flag 10 then
            let nonDep := !u64Eq (val &&& 1) 0
            readExprGo (fuel - 1) r1 (.read :: .read :: .read :: .letEnd nonDep :: stk1) vals
          else if u64Eq flag 11 then readExprGo (fuel - 1) r1 stk1 (.share val :: vals)
          else .error "dev-decode: invalid expr flag"
      | .appBase k =>
        readExprGo (fuel - 1) bs (.read :: .appArg (k - 1) :: stk1) vals
      | .appArg rem =>
        match vals with
        | arg :: fn :: vrest =>
          let vals2 := .app fn arg :: vrest
          if u64Eq rem 0 then readExprGo (fuel - 1) bs stk1 vals2
          else readExprGo (fuel - 1) bs (.read :: .appArg (rem - 1) :: stk1) vals2
        | _ => .error "dev-decode: app stack underflow"
      | .lamRest rem k =>
        if u64Eq rem 0 then readExprGo (fuel - 1) bs (.read :: .lamEnd k :: stk1) vals
        else readExprGo (fuel - 1) bs (.read :: .lamRest (rem - 1) k :: stk1) vals
      | .lamEnd k =>
        match vals with
        | body :: vrest =>
          match popBindersGo k vrest [] with
          | none => .error "dev-decode: lam underflow"
          | some (bsList, vrest2) =>
            readExprGo (fuel - 1) bs stk1 (foldLams bsList body :: vrest2)
        | [] => .error "dev-decode: lam empty"
      | .allRest rem k =>
        if u64Eq rem 0 then readExprGo (fuel - 1) bs (.read :: .allEnd k :: stk1) vals
        else readExprGo (fuel - 1) bs (.read :: .allRest (rem - 1) k :: stk1) vals
      | .allEnd k =>
        match vals with
        | body :: vrest =>
          match popBindersGo k vrest [] with
          | none => .error "dev-decode: all underflow"
          | some (bsList, vrest2) =>
            readExprGo (fuel - 1) bs stk1 (foldAlls bsList body :: vrest2)
        | [] => .error "dev-decode: all empty"
      | .prjEnd tyIdx field =>
        match vals with
        | v :: vrest => readExprGo (fuel - 1) bs stk1 (.prj tyIdx field v :: vrest)
        | [] => .error "dev-decode: prj empty"
      | .letEnd nonDep =>
        match vals with
        | body :: val :: ty :: vrest =>
          readExprGo (fuel - 1) bs stk1 (.letE nonDep ty val body :: vrest)
        | _ => .error "dev-decode: let underflow"
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

def readDevExpr (bs : List UInt8) : Except String (DevExpr × List UInt8) :=
  readExprGo 262144 bs [.read] []

/-! ## 4. `ConstantInfo`, `sharing`, `univs`, `binders` Decoders -/

private def readDevDef (bs : List UInt8) : Except String (DevDef × List UInt8) :=
  match bs with
  | [] => .error "dev-decode: EOF in def"
  | flags :: r0 =>
    let kindBits := ((flags >>> 2) &&& 3).toUInt64
    let hi := (flags >>> 4).toUInt64
    let r1Res : Except String (List UInt8) :=
      if !u64Eq (hi &&& 8) 0 then
        match r0 with
        | _ :: r1 => .ok r1
        | [] => .error "dev-decode: EOF in def ext"
      else .ok r0
    match r1Res with
    | .error e => .error e
    | .ok r1 =>
      match readTagN0 r1 with
      | none => .error "dev-decode: EOF in def lvls"
      | some (lvls, r2) =>
        match readDevExpr r2 with
        | .error e => .error e
        | .ok (typ, r3) =>
          match readDevExpr r3 with
          | .error e => .error e
          | .ok (val, r4) => .ok ({ kind := kindBits, lvls, typ, value := val }, r4)

private def readRulesGo (n : UInt64) (acc : List DevRecrRule) (bs : List UInt8) :
    Except String (List DevRecrRule × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match readTagN0 bs with
    | none => .error "dev-decode: EOF in recr rule"
    | some (fields, r1) =>
      match readDevExpr r1 with
      | .error e => .error e
      | .ok (rhs, r2) => readRulesGo (n - 1) ({ fields, rhs } :: acc) r2
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def readDevRecr (bs : List UInt8) : Except String (DevRecr × List UInt8) :=
  match bs with
  | [] => .error "dev-decode: EOF in recr"
  | _ :: r0 =>
    match readTagN0 r0 with
    | none => .error "dev-decode: EOF recr lvls"
    | some (lvls, r1) => match readTagN0 r1 with
    | none => .error "dev-decode: EOF recr params"
    | some (params, r2) => match readTagN0 r2 with
    | none => .error "dev-decode: EOF recr indices"
    | some (indices, r3) => match readTagN0 r3 with
    | none => .error "dev-decode: EOF recr motives"
    | some (motives, r4) => match readTagN0 r4 with
    | none => .error "dev-decode: EOF recr minors"
    | some (minors, r5) => match readDevExpr r5 with
    | .error e => .error e
    | .ok (typ, r6) => match readTagN0 r6 with
    | none => .error "dev-decode: EOF recr nrules"
    | some (nr, r7) => match readRulesGo nr [] r7 with
    | .error e => .error e
    | .ok (rules, r8) => .ok ({ lvls, params, indices, motives, minors, typ, rules }, r8)

private def readCtorsGo (n : UInt64) (acc : List DevCtor) (bs : List UInt8) :
    Except String (List DevCtor × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match bs with
    | [] => .error "dev-decode: EOF in ctor"
    | flags :: r0 =>
      match readTagN0 r0 with
      | none => .error "dev-decode: EOF ctor lvls"
      | some (lvls, r1) => match readTagN0 r1 with
      | none => .error "dev-decode: EOF ctor cidx"
      | some (cidx, r2) => match readTagN0 r2 with
      | none => .error "dev-decode: EOF ctor params"
      | some (params, r3) => match readTagN0 r3 with
      | none => .error "dev-decode: EOF ctor fields"
      | some (fields, r4) =>
        let r5Opt := if !u64Eq ((flags &&& 2).toUInt64) 0 then dropBytesU64 fields r4 else some r4
        match r5Opt with
        | none => .error "dev-decode: EOF ctor fieldModes"
        | some r5 =>
          match readDevExpr r5 with
          | .error e => .error e
          | .ok (typ, r6) => readCtorsGo (n - 1) ({ lvls, cidx, params, fields, typ } :: acc) r6
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def readDevInd (bs : List UInt8) : Except String (DevInd × List UInt8) :=
  match bs with
  | [] => .error "dev-decode: EOF in ind"
  | _ :: r0 =>
    match readTagN0 r0 with
    | none => .error "dev-decode: EOF ind lvls"
    | some (lvls, r1) => match readTagN0 r1 with
    | none => .error "dev-decode: EOF ind params"
    | some (params, r2) => match readTagN0 r2 with
    | none => .error "dev-decode: EOF ind indices"
    | some (indices, r3) => match readDevExpr r3 with
    | .error e => .error e
    | .ok (typ, r4) => match readTagN0 r4 with
    | none => .error "dev-decode: EOF ind nctors"
    | some (nc, r5) => match readCtorsGo nc [] r5 with
    | .error e => .error e
    | .ok (ctors, r6) => .ok ({ lvls, params, indices, typ, ctors }, r6)

private def readMutsGo (n : UInt64) (acc : List DevMutConst) (bs : List UInt8) :
    Except String (List DevMutConst × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match bs with
    | [] => .error "dev-decode: EOF in muts"
    | tag :: r0 =>
      if u8Eq tag 0 then
        match readDevDef r0 with
        | .error e => .error e
        | .ok (d, r1) => readMutsGo (n - 1) (.defn d :: acc) r1
      else if u8Eq tag 1 then
        match readDevInd r0 with
        | .error e => .error e
        | .ok (ind, r1) => readMutsGo (n - 1) (.indc ind :: acc) r1
      else if u8Eq tag 2 then
        match readDevRecr r0 with
        | .error e => .error e
        | .ok (rc, r1) => readMutsGo (n - 1) (.recr rc :: acc) r1
      else .error "dev-decode: invalid mut tag"
termination_by n.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

private def readConstInfo (bs : List UInt8) : Except String (DevConstInfo × List UInt8) :=
  match readTagN4 bs with
  | none => .error "dev-decode: EOF in constInfo"
  | some (flag, val, r1) =>
    if u64Eq flag 0xC then
      match readMutsGo val [] r1 with
      | .error e => .error e
      | .ok (ms, r2) => .ok (.muts ms, r2)
    else if u64Eq flag 0xD then
      if u64Eq val 0 then
        match readDevDef r1 with
        | .error e => .error e | .ok (d, r2) => .ok (.defn d, r2)
      else if u64Eq val 1 then
        match readDevRecr r1 with
        | .error e => .error e | .ok (rc, r2) => .ok (.recr rc, r2)
      else if u64Eq val 2 then
        match r1 with
        | [] => .error "dev-decode: EOF in axio"
        | _ :: r2 => match readTagN0 r2 with
          | none => .error "dev-decode: EOF axio lvls"
          | some (lvls, r3) => match readDevExpr r3 with
            | .error e => .error e | .ok (typ, r4) => .ok (.axio lvls typ, r4)
      else if u64Eq val 3 then
        match r1 with
        | [] => .error "dev-decode: EOF in quot"
        | qk :: r2 => match readTagN0 r2 with
          | none => .error "dev-decode: EOF quot lvls"
          | some (lvls, r3) => match readDevExpr r3 with
            | .error e => .error e | .ok (typ, r4) => .ok (.quot qk.toUInt64 lvls typ, r4)
      else if u64Eq val 4 then
        match readTagN0 r1 with
        | none => .error "dev-decode: EOF cPrj idx"
        | some (idx, r2) => match readTagN0 r2 with
          | none => .error "dev-decode: EOF cPrj cidx"
          | some (cidx, r3) => match dropBytesU64 64 r3 with
            | none => .error "dev-decode: EOF cPrj blk"
            | some r4 => .ok (.cPrj idx cidx, r4)
      else if u64Eq val 5 then
        match readTagN0 r1 with
        | none => .error "dev-decode: EOF rPrj idx"
        | some (idx, r2) => match dropBytesU64 64 r2 with
          | none => .error "dev-decode: EOF rPrj blk"
          | some r3 => .ok (.rPrj idx, r3)
      else if u64Eq val 6 then
        match readTagN0 r1 with
        | none => .error "dev-decode: EOF iPrj idx"
        | some (idx, r2) => match dropBytesU64 64 r2 with
          | none => .error "dev-decode: EOF iPrj blk"
          | some r3 => .ok (.iPrj idx, r3)
      else if u64Eq val 7 then
        match readTagN0 r1 with
        | none => .error "dev-decode: EOF dPrj idx"
        | some (idx, r2) => match dropBytesU64 64 r2 with
          | none => .error "dev-decode: EOF dPrj blk"
          | some r3 => .ok (.dPrj idx, r3)
      else .error "dev-decode: invalid constInfo variant"
    else .error "dev-decode: invalid constInfo flag"

private def readSharingGo (n : UInt64) (acc : List DevExpr) (bs : List UInt8) :
    Except String (List DevExpr × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match readDevExpr bs with
    | .error e => .error e
    | .ok (e, r1) => readSharingGo (n - 1) (e :: acc) r1
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def addSuccs (n : UInt64) (u : DevUniv) : DevUniv :=
  match _h : n.toNat with
  | 0 => u
  | _ + 1 => .succ (addSuccs (n - 1) u)
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def readUnivGo (fuel : UInt64) (bs : List UInt8) : Except String (DevUniv × List UInt8) :=
  match _h : fuel.toNat with
  | 0 => .error "dev-decode: univ fuel exhausted"
  | _ + 1 =>
    match readTagN2 bs with
    | none => .error "dev-decode: EOF in univ"
    | some (flag, val, r1) =>
      if u64Eq flag 0 then
        if u64Eq val 0 then .ok (.zero, r1)
        else match readUnivGo (fuel - 1) r1 with
          | .error e => .error e
          | .ok (base, r2) => .ok (addSuccs val base, r2)
      else if u64Eq flag 1 then
        match readUnivGo (fuel - 1) r1 with
        | .error e => .error e
        | .ok (l, r2) => match readUnivGo (fuel - 1) r2 with
          | .error e => .error e
          | .ok (r, r3) => .ok (.max l r, r3)
      else if u64Eq flag 2 then
        match readUnivGo (fuel - 1) r1 with
        | .error e => .error e
        | .ok (l, r2) => match readUnivGo (fuel - 1) r2 with
          | .error e => .error e
          | .ok (r, r3) => .ok (.imax l r, r3)
      else .ok (.var val, r1)
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

private def readUnivsGo (n : UInt64) (acc : List DevUniv) (bs : List UInt8) :
    Except String (List DevUniv × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match readUnivGo 512 bs with
    | .error e => .error e
    | .ok (u, r1) => readUnivsGo (n - 1) (u :: acc) r1
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private def readBinderNodesGo (n : UInt64) (acc : List DevBinderNode) (bs : List UInt8) :
    Except String (List DevBinderNode × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match bs with
    | [] => .error "dev-decode: EOF in binder node"
    | b :: r1 =>
      if u8Eq b 3 then
        match readTagN0 r1 with
        | none => .error "dev-decode: EOF binder share"
        | some (v, r2) => readBinderNodesGo (n - 1) (.share v :: acc) r2
      else
        let modeCode := (b >>> 3).toUInt64
        -- In `Ixon.AllMode` (`IxCK.Ixon.Types.Modes`): `BinderMode.erased` is code 6 (`(modeCode &&& 7) == 6`)
        let erasedMode := u64Eq (modeCode &&& 7) 6
        let tag := (b &&& 7).toUInt64
        if u64Eq tag 0 then readBinderNodesGo (n - 1) (.never erasedMode :: acc) r1
        else if u64Eq tag 1 then readBinderNodesGo (n - 1) (.zero erasedMode :: acc) r1
        else if u64Eq tag 2 then
          match readTagN0 r1 with
          | none => .error "dev-decode: EOF binder ifAllZero cnt"
          | some (cnt, r2) =>
            match readTagN0ListGo cnt [] r2 with
            | none => .error "dev-decode: EOF binder ifAllZero ps"
            | some (ps, r3) => readBinderNodesGo (n - 1) (.ifAllZero ps erasedMode :: acc) r3
        else if u64Eq tag 4 then readBinderNodesGo (n - 1) (.undecided erasedMode :: acc) r1
        else .error "dev-decode: invalid binder node tag"
termination_by n.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

private def readBinderBlocksGo (n : UInt64) (acc : List DevBinderBlock) (bs : List UInt8) :
    Except String (List DevBinderBlock × List UInt8) :=
  match _h : n.toNat with
  | 0 => .ok (revAcc [] acc, bs)
  | _ + 1 =>
    match bs with
    | [] => .error "dev-decode: EOF in binder block"
    | sb :: r0 =>
      let shared := !u8Eq sb 0
      match readTagN0 r0 with
      | none => .error "dev-decode: EOF binder idx"
      | some (index, r1) => match readTagN0 r1 with
      | none => .error "dev-decode: EOF binder var"
      | some (variant, r2) => match readTagN0 r2 with
      | none => .error "dev-decode: EOF binder nn"
      | some (nn, r3) => match readBinderNodesGo nn [] r3 with
      | .error e => .error e
      | .ok (nodes, r4) => readBinderBlocksGo (n - 1) ({ shared, index, variant, nodes } :: acc) r4
termination_by n.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Decode a single Ixon v6 constant record (`refs` may already be stripped with `nRefs = 0`,
or present and skipped cleanly). -/
def decodeDevConstant (bs : List UInt8) : Except String DevConstant :=
  match readConstInfo bs with
  | .error e => .error e
  | .ok (info, r1) =>
    match readTagN0 r1 with
    | none => .error "dev-decode: EOF sharing count"
    | some (nSh, r2) =>
      match readSharingGo nSh [] r2 with
      | .error e => .error e
      | .ok (sharing, r3) =>
        match readTagN0 r3 with
        | none => .error "dev-decode: EOF refs count"
        | some (nRefs, r4) =>
          match dropBytesU64 (nRefs * 64) r4 with
          | none => .error "dev-decode: EOF refs bytes"
          | some r5 =>
            match readTagN0 r5 with
            | none => .error "dev-decode: EOF univs count"
            | some (nUnivs, r6) =>
              match readUnivsGo nUnivs [] r6 with
              | .error e => .error e
              | .ok (univs, r7) =>
                match r7 with
                | [] => .ok { info, sharing, univs, binders := [] }
                | _ :: _ =>
                  match readTagN0 r7 with
                  | none => .error "dev-decode: EOF binders count"
                  | some (nB, r8) =>
                    match readBinderBlocksGo nB [] r8 with
                    | .error e => .error e
                    | .ok (binders, _) => .ok { info, sharing, univs, binders }

/-! ## 5. Universe-Zero Evaluator & Local `BinderBlock` Relevance Expansion (`CExpr`) -/

def evalUnivIsZero (prof : UInt64) : DevUniv → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => evalUnivIsZero prof a && evalUnivIsZero prof b
  | .imax _ b => evalUnivIsZero prof b
  | .var i => if u64LtFull i 64 then !u64Eq ((prof >>> i) &&& 1) 0 else false

def nthOpt {α : Type} : List α → UInt64 → Option α
  | [], _ => none
  | x :: rest, i => if u64Eq i 0 then some x else nthOpt rest (i - 1)

def computeCalleeProfGo (prof : UInt64) (univs : List DevUniv) (bit acc : UInt64) :
    List UInt64 → UInt64
  | [] => acc
  | uIdx :: rest =>
    let isZ := match nthOpt univs uIdx with
      | some u => evalUnivIsZero prof u
      | none => false
    let acc1 := if isZ && u64LtFull bit 64 then acc ||| ((1 : UInt64) <<< bit) else acc
    computeCalleeProfGo prof univs (bit + 1) acc1 rest

def computeCalleeProf (prof : UInt64) (univs : List DevUniv) (us : List UInt64) : UInt64 :=
  computeCalleeProfGo prof univs 0 0 us

private def allParamsZero (prof : UInt64) : List UInt64 → Bool
  | [] => true
  | p :: rest =>
    if u64LtFull p 64 && !u64Eq ((prof >>> p) &&& 1) 0 then allParamsZero prof rest
    else false

def binderNodeIsProp (prof : UInt64) : DevBinderNode → Bool
  | .never em => em
  | .zero _ => true
  | .ifAllZero ps em => em || allParamsZero prof ps
  | .share _ => false
  | .undecided em => em

/-- Check syntactically whether a domain expression is a type universe (`Sort u` or `∀ ..., Sort u`). -/
def isTypeExprGo (fuel : UInt64) (sharing : List DevExpr) : DevExpr → Bool
  | e =>
    match _h : fuel.toNat with
    | 0 => false
    | _ + 1 =>
      match e with
      | .sort _ => true
      | .all _ body => isTypeExprGo (fuel - 1) sharing body
      | .share i =>
        match nthOpt sharing i with
        | some sub => isTypeExprGo (fuel - 1) sharing sub
        | none => false
      | _ => false
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

/-- Check whether `e` contains any `lam`/`all` binder (including transitively via `share`). -/
def exprHasBinderGo (fuel : UInt64) (sharing : List DevExpr) (e : DevExpr) : Bool :=
  match _h : fuel.toNat with
  | 0 => false
  | _ + 1 =>
    match e with
    | .lam _ _ | .all _ _ => true
    | .app f a => exprHasBinderGo (fuel - 1) sharing f || exprHasBinderGo (fuel - 1) sharing a
    | .prj _ _ b => exprHasBinderGo (fuel - 1) sharing b
    | .letE _ t v b =>
      exprHasBinderGo (fuel - 1) sharing t ||
      exprHasBinderGo (fuel - 1) sharing v ||
      exprHasBinderGo (fuel - 1) sharing b
    | .share i =>
      match nthOpt sharing i with
      | some sub => exprHasBinderGo (fuel - 1) sharing sub
      | none => false
    | _ => false
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

def findBinderBlock (shared : Bool) (index variant : UInt64) :
    List DevBinderBlock → List DevBinderNode
  | [] => []
  | b :: rest =>
    if b.shared == shared && u64Eq b.index index && u64Eq b.variant variant then b.nodes
    else findBinderBlock shared index variant rest

/-- Skip binder nodes consumed by a type subexpression (like a `lam`/`letE` domain type)
so the pre-order cursor stays synchronized with `BinderBlock.nodes`. -/
def skipBinderNodesGo (fuel : UInt64) (sharing : List DevExpr)
    (e : DevExpr) (nodes : List DevBinderNode) : List DevBinderNode :=
  match _h : fuel.toNat with
  | 0 => nodes
  | _ + 1 =>
    match e with
    | .app f a =>
      let n1 := skipBinderNodesGo (fuel - 1) sharing f nodes
      skipBinderNodesGo (fuel - 1) sharing a n1
    | .lam d b | .all d b =>
      match nodes with
      | _ :: n1 =>
        let n2 := skipBinderNodesGo (fuel - 1) sharing d n1
        skipBinderNodesGo (fuel - 1) sharing b n2
      | [] => []
    | .letE _ t v b =>
      let n1 := skipBinderNodesGo (fuel - 1) sharing t nodes
      let n2 := skipBinderNodesGo (fuel - 1) sharing v n1
      skipBinderNodesGo (fuel - 1) sharing b n2
    | .prj _ _ inner => skipBinderNodesGo (fuel - 1) sharing inner nodes
    | .share i =>
      match nthOpt sharing i with
      | some sub =>
        if exprHasBinderGo 256 sharing sub then
          match nodes with | _ :: n1 => n1 | [] => []
        else nodes
      | none => nodes
    | _ => nodes
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

/-- Does a binder domain expression `e` describe a `Prop`-returning type family (`Prop` or `∀ ..., Prop`)
at universe profile `prof`? Used to track `domEnv` for dependent `Prop` binders like `motive : Nat → Sort u`
and `p : α → Prop`. -/
def domReturnsPropGo : Nat → UInt64 → DevConstant → DevExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, prof, c, e =>
    match e with
    | .sort uIdx =>
      match nthOpt c.univs uIdx with
      | some u => evalUnivIsZero prof u
      | none => false
    | .all _ body => domReturnsPropGo fuel prof c body
    | .share i =>
      match nthOpt c.sharing i with
      | some sub => domReturnsPropGo fuel prof c sub
      | none => false
    | _ => false

private def lookupBoolEnv : List Bool → UInt64 → Bool
  | [], _ => false
  | b :: rest, i => if u64Eq i 0 then b else lookupBoolEnv rest (i - 1)

private def refReturnsProp (sigs : List CalleeSig) (rIdx : UInt64) : Bool :=
  match nthOpt sigs rIdx with
  | some s => s.returnsProp
  | none => false

/-- Is domain expression `e` a `Prop` (`e : Prop`, so a binder `h : e` is an erased proof term)?
Uses CIC's exact `imax` rule (`(∀ x : A, B) : Prop ↔ B : Prop`), `domEnv` for bound `Prop`
variables/motives, and `CalleeSig.returnsProp` for constant type constructors (`Eq`, `LT.lt`,
`Not`, `Acc`, `Bool.Reflects`, `ByteArray.IsValidUTF8`, etc.). -/
def isPropExprGo : Nat → UInt64 → DevConstant → List CalleeSig → List Bool → DevExpr → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, prof, c, sigs, domEnv, e =>
    match e with
    | .all d b =>
      let dp := domReturnsPropGo 128 prof c d
      isPropExprGo fuel prof c sigs (dp :: domEnv) b
    | .letE _ t _ b =>
      let dp := domReturnsPropGo 128 prof c t
      isPropExprGo fuel prof c sigs (dp :: domEnv) b
    | .share i =>
      match nthOpt c.sharing i with
      | some sub => isPropExprGo fuel prof c sigs domEnv sub
      | none => false
    | .var db => lookupBoolEnv domEnv db
    | .ref rIdx _ => refReturnsProp sigs rIdx
    | .app f _ => isPropExprGo fuel prof c sigs domEnv f
    | _ => false

/-- Expand `DevExpr` into relevance-annotated `CExpr` using exact CIC domain erasure
(`isTypeExpr` ∨ `isPropExpr`). -/
def expandExprGo (fuel : UInt64) (prof : UInt64) (c : DevConstant) (sigs : List CalleeSig)
    (domEnv : List Bool) (e : DevExpr) : CExpr :=
  match _h : fuel.toNat with
  | 0 => .erased
  | _ + 1 =>
    match e with
    | .sort _ => .erased
    | .all _ _ => .erased
    | .var i => .var i
    | .ref rIdx us => .ref rIdx (computeCalleeProf prof c.univs us)
    | .recur mIdx us => .recur mIdx (computeCalleeProf prof c.univs us)
    | .nat rIdx => .nat rIdx
    | .str rIdx => .str rIdx
    | .prj indIdx fieldIdx inner =>
      .prj indIdx fieldIdx (expandExprGo (fuel - 1) prof c sigs domEnv inner)
    | .app f a =>
      .app (expandExprGo (fuel - 1) prof c sigs domEnv f)
           (expandExprGo (fuel - 1) prof c sigs domEnv a)
    | .lam d b =>
      let isTypeDom := isTypeExprGo 256 c.sharing d
      let isPropDom := isPropExprGo 256 prof c sigs domEnv d
      let binderErased := isTypeDom || isPropDom
      let dp := domReturnsPropGo 128 prof c d
      .lam binderErased (expandExprGo (fuel - 1) prof c sigs (dp :: domEnv) b)
    | .letE _ t v b =>
      let isErasedVal := isTypeExprGo 256 c.sharing t || isTypeExprGo 256 c.sharing v ||
                         isPropExprGo 256 prof c sigs domEnv t
      let dp := domReturnsPropGo 128 prof c t
      let cv := if isErasedVal then .erased else expandExprGo (fuel - 1) prof c sigs domEnv v
      let cb := expandExprGo (fuel - 1) prof c sigs (dp :: domEnv) b
      .letE isErasedVal cv cb
    | .share i =>
      match nthOpt c.sharing i with
      | none => .erased
      | some sub => expandExprGo (fuel - 1) prof c sigs domEnv sub
termination_by fuel.toNat
decreasing_by all_goals exact u64_sub_one_lt (by omega)

/-- Expand root expression `e` of `c` into a relevance-annotated `CExpr`. -/
def expandRootExpr (prof : UInt64) (c : DevConstant) (sigs : List CalleeSig) (e : DevExpr) : CExpr :=
  expandExprGo 65536 prof c sigs [] e

/-- Extract the parameter erasure mask `(keptCount, totalParams, paramMask)` from a type
telescope `∀ x₀, ∀ x₁, ..., R` using exact CIC domain erasure. -/
def extractTypeParamMaskGo : Nat → UInt64 → DevConstant → List CalleeSig → List Bool →
    DevExpr → UInt64 → UInt64 → UInt64 → UInt64 × UInt64 × UInt64
  | 0, _, _, _, _, _, idx, kept, mask => (kept, idx, mask)
  | fuel + 1, prof, c, sigs, domEnv, e, idx, kept, mask =>
    match e with
    | .all d b =>
      let isErased := isTypeExprGo 256 c.sharing d || isPropExprGo 256 prof c sigs domEnv d
      let dp := domReturnsPropGo 128 prof c d
      let kept1 := if isErased then kept else kept + 1
      let mask1 := if !isErased && u64LtFull idx 64 then mask ||| ((1 : UInt64) <<< idx) else mask
      extractTypeParamMaskGo fuel prof c sigs (dp :: domEnv) b (idx + 1) kept1 mask1
    | .share i =>
      match nthOpt c.sharing i with
      | none => (kept, idx, mask)
      | some sub => extractTypeParamMaskGo fuel prof c sigs domEnv sub idx kept mask
    | _ => (kept, idx, mask)

def extractTypeParamMask (prof : UInt64) (c : DevConstant) (sigs : List CalleeSig) (ty : DevExpr) :
    UInt64 × UInt64 × UInt64 :=
  extractTypeParamMaskGo 1024 prof c sigs [] ty 0 0 0

private def extractEqnHeadRef : CExpr → Option UInt64
  | .ref rIdx _ => some rIdx
  | .app f _ => extractEqnHeadRef f
  | _ => none

private def unwrapEqApp (prof : UInt64) (c : DevConstant) (sigs : List CalleeSig)
    (domEnv : List Bool) (e : DevExpr) (bsRev : List Bool) :
    Option (List Bool × Option UInt64 × CExpr) :=
  let eqC := expandExprGo 65536 prof c sigs domEnv e
  match eqC with
  | .app (.app (.app _ _) lhsC) rhsC =>
    some (revAcc [] bsRev, extractEqnHeadRef lhsC, rhsC)
  | _ => none

/-- Peel leading `∀` binders of an `.eq_def` theorem's type `∀ x₀..x_{k-1}, Eq α (f x..) rhs`
and expand `rhs` with exact CIC domain erasure, returning `(binderErasedFlags, selfRefIdx?, rhsCExpr)`. -/
def extractEqnDefGo : Nat → UInt64 → DevConstant → List CalleeSig → List Bool →
    DevExpr → List Bool → Option (List Bool × Option UInt64 × CExpr)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, prof, c, sigs, domEnv, e, bsRev =>
    match e with
    | .all d b =>
      let isErased := isTypeExprGo 256 c.sharing d || isPropExprGo 256 prof c sigs domEnv d
      let dp := domReturnsPropGo 128 prof c d
      extractEqnDefGo fuel prof c sigs (dp :: domEnv) b (isErased :: bsRev)
    | .share i =>
      match nthOpt c.sharing i with
      | none => none
      | some (.all d b) => extractEqnDefGo fuel prof c sigs domEnv (.all d b) bsRev
      | some (.share j) => extractEqnDefGo fuel prof c sigs domEnv (.share j) bsRev
      | some _ => unwrapEqApp prof c sigs domEnv (.share i) bsRev
    | body => unwrapEqApp prof c sigs domEnv body bsRev

def extractEqnDef (prof : UInt64) (c : DevConstant) (sigs : List CalleeSig) (ty : DevExpr) :
    Option (List Bool × Option UInt64 × CExpr) :=
  extractEqnDefGo 1024 prof c sigs [] ty []

end IxOS.DevCompiler.IxonDecode
