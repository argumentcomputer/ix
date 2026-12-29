import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.SrcCodec
import IxCC.Bootstrap.SelfHost.RelAnnotate
import IxCC.Src.Lazify
import IxCC.Src.Admit

/-!
# Self-Hosted Compiler Stage 6: Relevance Check, Lazify, Admit & Exe Metadata (`IngressOut` → `SrcCheckedOut`)

Runs ONLY `RelAnnotate.annotateProgram`, `Src.Relevance.check`, `Src.Lazify.run`, and `Src.admit`,
plus for `--exe` (`cmd == 2`) / `--exe --stdin` (`cmd == 3`) validates root 0's standalone executable
ABI and appends `(exeKind, arity, resultKind, enumCtors, rootSymbol)` onto the 16-byte CLI
`(stackBytes, regionBytes)` `packTail` prefix.
Zero `Src.Table.build`, zero `Ixon.V3.Env`, zero `AutoHints`, zero `EraseClean`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageSrcRel

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.SrcCodec
open IxCC.Bootstrap.SelfHost.RelAnnotate

/-! ## Standalone Executable Root Metadata (`cmd == 2` / `cmd == 3`) -/

private def cleanSymChars : List Char → List Char
  | [] => []
  | c :: rest => (if c.isAlphanum || c == '_' then c else '_') :: cleanSymChars rest

/-- Exact mirror of `IxCC.Rt.Lower.symbolOf`. -/
private def symbolOfClean (name : String) : String :=
  let clean := String.ofList (cleanSymChars name.toList)
  if clean == "init" then "cx_root_init" else s!"cx_{clean}"

private def isNatTypeClean (src : IxCC.Src.Program) (dom : IxCC.Src.Term) : Bool :=
  match src.known.nat, dom with
  | some natId, .const c [] => c == natId
  | _, _ => false

private def allNatBindersClean (src : IxCC.Src.Program) :
    List (IxCC.Src.Binder × IxCC.Src.Term) → Bool
  | [] => true
  | (_, dom) :: rest =>
    if isNatTypeClean src dom then allNatBindersClean src rest else false

private def ctorIndClean? (src : IxCC.Src.Program) (k : IxCC.Src.CId) : Option IxCC.Src.CId :=
  match src.decl? k with
  | some (.ctor _ _ ind _ _ _ _) => some ind
  | _ => none

private def lookupWordCtorW8 : List (IxCC.Src.Width × IxCC.Src.CId) → Option IxCC.Src.CId
  | [] => none
  | (.w8, k) :: _ => some k
  | _ :: rest => lookupWordCtorW8 rest

private def uint8TypeClean? (src : IxCC.Src.Program) : Option IxCC.Src.CId :=
  match lookupWordCtorW8 src.known.wordCtors with
  | some k => ctorIndClean? src k
  | none => none

private def isWordCIdLoop (src : IxCC.Src.Program) (r : IxCC.Src.CId) :
    List (IxCC.Src.Width × IxCC.Src.CId) → Bool
  | [] => false
  | (_, k) :: rest =>
    if ctorIndClean? src k == some r then true else isWordCIdLoop src r rest

private def ctorsOfClean? (src : IxCC.Src.Program) (c : IxCC.Src.CId) (params : Nat) :
    Option (List IxCC.Src.CId) :=
  match src.decl? c with
  | some (.induct _ _ ps 0 _ ctors) => if ps == params then some ctors else none
  | _ => none

private def fieldsOfClean? (src : IxCC.Src.Program) (c k : IxCC.Src.CId) : Option Nat :=
  match src.decl? k with
  | some (.ctor _ _ ind _ _ fields _) => if ind == c then some fields else none
  | _ => none

private def isListShapeClean (src : IxCC.Src.Program) (l : IxCC.Src.CId) : Bool :=
  match ctorsOfClean? src l 1 with
  | some [nil, cons] =>
    fieldsOfClean? src l nil == some 0 && fieldsOfClean? src l cons == some 2
  | _ => false

private def isArrayShapeClean (src : IxCC.Src.Program) (a : IxCC.Src.CId) : Bool :=
  match ctorsOfClean? src a 1 with
  | some [mk] =>
    if fieldsOfClean? src a mk == some 1 then
      match src.decl? mk with
      | some d =>
        match d.type with
        | .pi _ _ (.pi _ (.app (.const l _) (.var 0) _ _) _) => isListShapeClean src l
        | _ => false
      | none => false
    else false
  | _ => false

/-- Exact structural mirror of `IxCC.Exe.isByteArrayType`. -/
private def isByteArrayTypeClean (src : IxCC.Src.Program) (dom : IxCC.Src.Term) : Bool :=
  match dom, uint8TypeClean? src with
  | .const c [], some u8 =>
    match ctorsOfClean? src c 0, src.decl? c with
    | some [mk], some d =>
      if d.lvls == 0 && fieldsOfClean? src c mk == some 1 then
        match src.decl? mk with
        | some dk =>
          match dk.type with
          | .pi _ (.app (.const a _) (.const u []) _ _) (.const c' []) =>
            u == u8 && c' == c && isArrayShapeClean src a
          | _ => false
        | none => false
      else false
    | _, _ => false
  | _, _ => false

private def allFieldlessCtorsClean (src : IxCC.Src.Program) (ind : IxCC.Src.CId) :
    List IxCC.Src.CId → Bool
  | [] => true
  | k :: rest =>
    match src.decl? k with
    | some (.ctor true _ parent _ _ 0 _) =>
      if parent == ind then allFieldlessCtorsClean src ind rest else false
    | _ => false

/-- Classify root 0's result type into `(0 = .nat, 0)` or `(1 = .enum, ctors.length)`. -/
private def classifyResultClean (src : IxCC.Src.Program) (retTerm : IxCC.Src.Term) :
    Except String (UInt8 × Nat) :=
  let (head, args) := retTerm.spine
  match head with
  | .const r us =>
    if args.isEmpty && us.isEmpty && some r == src.known.nat then
      .ok (0, 0)
    else if args.isEmpty && us.isEmpty && some r == src.known.bool then
      .ok (1, 2)
    else if args.isEmpty && us.isEmpty && isWordCIdLoop src r src.known.wordCtors then
      .ok (0, 0)
    else
      match src.decl? r with
      | some (.induct true nl np 0 _ ctors) =>
        if us.length == nl && args.length == np && !ctors.isEmpty && ctors.length < 2 ^ 31 then
          if allFieldlessCtorsClean src r ctors then
            .ok (1, ctors.length)
          else
            .error "returns constructors with fields"
        else
          .error "has no readback type"
      | _ => .error "has no readback type"
  | _ => .error "has no readback type"

private def pushU32LEList (v : Nat) : List UInt8 :=
  let u := UInt32.ofNat v
  [(u &&& 0xFF).toUInt8,
   ((u >>> 8) &&& 0xFF).toUInt8,
   ((u >>> 16) &&& 0xFF).toUInt8,
   ((u >>> 24) &&& 0xFF).toUInt8]

private def pushU64LEList (u : UInt64) : List UInt8 :=
  [(u &&& 0xFF).toUInt8,
   ((u >>> 8) &&& 0xFF).toUInt8,
   ((u >>> 16) &&& 0xFF).toUInt8,
   ((u >>> 24) &&& 0xFF).toUInt8,
   ((u >>> 32) &&& 0xFF).toUInt8,
   ((u >>> 40) &&& 0xFF).toUInt8,
   ((u >>> 48) &&& 0xFF).toUInt8,
   ((u >>> 56) &&& 0xFF).toUInt8]

private def hasArrayResolve : IxCC.Src.NatMap IxCC.Src.Resolve → Bool
  | .leaf => false
  | .node v z o =>
    let here := match v with
      | some (.array ..) => true
      | _ => false
    if here then true
    else if hasArrayResolve z then true
    else hasArrayResolve o

/-- Build `exeTail` without touching `WireBuf.wEmpty` so `encodeSrcCheckedOut` stays
100% packed `0x7F02`:
`[0..8) stackBytes:u64 LE | [8..16) regionBytes:u64 LE | [16] exeKind:u8 | [17] arity:u8 |
 [18] resultKind:u8 | [19..23) enumCtors:u32 LE | [23..27) symLen:u32 LE | [27..) symUTF8`.
`exeKind`: `0` = cells-argv, `1` = stdin-bytes (list), `2` = plain-argv, `3` = stdin-bytes (native array). -/
private def encodeExeTailBytes (stackBytes regionBytes : UInt64)
    (exeKind arity resKind : UInt8) (enumCtors : Nat) (rootSymbol : String) : ByteArray :=
  let symBytes := rootSymbol.toUTF8
  let bytes : List UInt8 :=
    pushU64LEList stackBytes ++
    pushU64LEList regionBytes ++
    [exeKind, arity, resKind] ++
    pushU32LEList enumCtors ++
    pushU32LEList symBytes.size ++
    symBytes.toList
  ByteArray.mk bytes.toArray

private def buildExePackTail (cmd flags : UInt8) (cliTail : ByteArray)
    (names : List String) (src : IxCC.Src.Program) : Except (UInt8 × String) ByteArray :=
  let layoutRes : Except (UInt8 × String) (UInt64 × UInt64) :=
    if cliTail.size == 0 then .ok (0, 0)
    else if cliTail.size == 16 then
      match readU64LE cliTail 0, readU64LE cliTail 8 with
      | some st, some rg => .ok (st, rg)
      | _, _ => .error (2, "exe: malformed layout tail")
    else
      .error (2, s!"exe: expected 0 or 16 bytes of layout tail, got {cliTail.size}")
  match layoutRes with
  | .error e => .error e
  | .ok (stackBytes, regionBytes) =>
    match src.roots.head? with
    | none => .error (1, "exe.root: the program has no root")
    | some (_, rootCId) =>
      let rootName := names.head?.getD "root0"
      match src.decl? rootCId with
      | none => .error (1, s!"exe.root: root {rootName} has no declaration")
      | some d =>
        if d.lvls != 0 then
          .error (1, s!"exe.params: root {rootName} is level-polymorphic")
        else
          let (binders, retTerm) := d.type.pis
          let useCells := (flags &&& 0x08) == 0
          let baseSym := symbolOfClean rootName
          let paramRes : Except (UInt8 × String) (UInt8 × UInt8 × String) :=
            if cmd == 2 then
              if binders.length ≤ 5 && allNatBindersClean src binders then
                let exeKind : UInt8 := if useCells then 0 else 2
                let sym := if useCells then baseSym ++ ".placed" else baseSym
                .ok (exeKind, UInt8.ofNat binders.length, sym)
              else
                .error (1, s!"exe.params: root {rootName}: an executable passes at most 5 Nat parameters")
            else
              match binders with
              | [(_, dom)] =>
                if isByteArrayTypeClean src dom then
                  let hasArr := hasArrayResolve src.table.resolve
                  let exeKind : UInt8 := if hasArr then 3 else 1
                  let sym := if useCells then baseSym ++ ".bytes" else baseSym
                  .ok (exeKind, 1, sym)
                else
                  .error (1, s!"exe.params: root {rootName} does not take one ByteArray")
              | _ =>
                .error (1, s!"exe.params: root {rootName} does not take exactly one ByteArray")
          match paramRes with
          | .error e => .error e
          | .ok (exeKind, arity, rootSymbol) =>
            match classifyResultClean src retTerm with
            | .error why => .error (1, s!"exe.result: root {rootName} {why}")
            | .ok (resKind, enumCtors) =>
              if cmd == 3 && useCells && resKind == 0 then
                .error (1, s!"exe.result: root {rootName}: counted-cells --stdin supports field-less enumeration results (e.g. Bool); Nat results use argv mode")
              else
                .ok (encodeExeTailBytes stackBytes regionBytes exeKind arity resKind enumCtors rootSymbol)

private def shortAddrClean (a : IxCC.Ixon.Address) : String :=
  String.ofList ((toString a).toList.take 8)

private def shortConstClean (p : IxCC.Src.Program) (c : IxCC.Src.CId) : String :=
  shortAddrClean (p.addr c)

private def renderRelErrorClean (p : IxCC.Src.Program) (e : IxCC.Src.Relevance.RelError) : String :=
  let at_ := match e.key with
    | some (.value c) => s!" in the value of {shortConstClean p c}"
    | some (.eqn c) => s!" in the eqn body of {shortConstClean p c}"
    | some (.rule r j) => s!" in rule {j} of {shortConstClean p r}"
    | none => ""
  let of_ := match e.const with
    | some c => s!" ({shortConstClean p c})"
    | none => ""
  s!"[relevance {e.rule}]{at_}{of_}: {e.message}"

private def renderRelErrorsLoop (p : IxCC.Src.Program) : Nat → List IxCC.Src.Relevance.RelError → String
  | 0, _ => ""
  | _, [] => ""
  | 1, e :: _ => renderRelErrorClean p e
  | _ + 1, [e] => renderRelErrorClean p e
  | k + 1, e :: rest => s!"{renderRelErrorClean p e}; {renderRelErrorsLoop p k rest}"

private def renderAddrPathClean : List IxCC.Ixon.Address → String
  | [] => ""
  | [a] => shortAddrClean a
  | a :: rest => s!"{shortAddrClean a} → {renderAddrPathClean rest}"

private def renderDiagClean (d : IxCC.Src.Diag) : String :=
  let where_ := match d.addr with
    | some a => s!" at {shortAddrClean a}"
    | none => ""
  let named := match d.name with
    | some n => s!" (untrusted name {n})"
    | none => ""
  let path := if d.path.isEmpty then "" else s!" via {renderAddrPathClean d.path}"
  s!"[{d.code}]{where_}{named}{path}: {d.message}"

private def renderDiagsLoop : Nat → List IxCC.Src.Diag → String
  | 0, _ => ""
  | _, [] => ""
  | 1, d :: _ => renderDiagClean d
  | _ + 1, [d] => renderDiagClean d
  | k + 1, d :: rest => s!"{renderDiagClean d}; {renderDiagsLoop k rest}"

def stageSrcRelRun (req : ByteArray) : ByteArray :=
  match decodeIngressOut req with
  | .error e => encodeError 2 e
  | .ok inp =>
    let (pAnn, ann) := annotateProgram inp.program
    match IxCC.Src.Relevance.check pAnn ann with
    | .error errs =>
      encodeError 1 s!"relevance: {renderRelErrorsLoop pAnn 6 errs.toList}"
    | .ok checked =>
      let pLazy := IxCC.Src.Lazify.run pAnn checked.keys
      match IxCC.Src.admit pLazy (fun _ => none) { maxConsts := 1 <<< 16, maxNodes := 1 <<< 24 } with
      | .error diags =>
        encodeError 1 s!"admit: {renderDiagsLoop 6 diags.toList}"
      | .ok adm =>
        if inp.cmd == 2 || inp.cmd == 3 then
          match buildExePackTail inp.cmd inp.flags inp.packTail inp.names pLazy with
          | .error (code, msg) => encodeError code msg
          | .ok exeTail =>
            let out : SrcCheckedOut :=
              { cmd := inp.cmd
                flags := inp.flags
                packTail := exeTail
                names := inp.names
                nUser := inp.nUser
                natEntries := inp.natEntries
                natDiags := inp.natDiags
                reachedCount := adm.reached.size
                program := pLazy
                checked }
            let payload := encodeSrcCheckedOut out
            encodeResponse 0 s!"srcRel: reached={adm.reached.size} wire={payload.size}B" payload
        else
          let out : SrcCheckedOut :=
            { cmd := inp.cmd
              flags := inp.flags
              packTail := inp.packTail
              names := inp.names
              nUser := inp.nUser
              natEntries := inp.natEntries
              natDiags := inp.natDiags
              reachedCount := adm.reached.size
              program := pLazy
              checked }
          let payload := encodeSrcCheckedOut out
          encodeResponse 0 s!"srcRel: reached={adm.reached.size} wire={payload.size}B" payload

private theorem _realizeEqDefs : True := by
  have _ := @hasArrayResolve.eq_def
  trivial

end IxCC.Bootstrap.SelfHost.StageSrcRel
