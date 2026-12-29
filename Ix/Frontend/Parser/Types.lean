/-
  Ix.Frontend.Parser.Types: Pure, total parser state, syntax stack, error model,
  and byte-indexed input context for the Ix Frontend.

  100% free of Lean `String` literals (`Lit.str`), `Char`, and `Ix.Name` in the
  circuit execution path: operates directly on `Sym` (`ByteList`), `FName`,
  and `FSourceInfo`.
-/
module

public import Ix.Frontend.Syntax
public import Ix.Frontend.Parser.Trie

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## Constant Fuel for `IxCC` `FuelErase` -/

/-- Canonical constant fuel (`2^55`, matching `FuelErase.minFuel55Bound`) for parser loops
    so `IxCC`'s `FuelErase` pass erases fuel arguments under `--certified-build` and enables Aiur memoization. -/
@[inline] def parseFuel : Nat := 36028797018963968

/-! ## UTF-8 Byte-Indexed `InputContext` -/

/-- Pure input context storing the UTF-8 byte spine `bytes : Sym` and `byteCount`.
    Scanning threads `remBytes : Sym` directly through `ParserState` in $O(1)$ per byte
    with zero UTF-8 decoding overhead and $O(1)$ backtracking. -/
structure InputContext where
  bytes     : Sym
  byteCount : Nat
  deriving Repr, Inhabited

namespace InputContext

@[inline] def bindNat (n : Nat) (k : Nat → α) : α := k n

/-- Construct an `InputContext` directly from a UTF-8 `Sym` (`ByteList`). -/
def mkInputContextFromBytes (bytes : Sym) : InputContext :=
  { bytes, byteCount := Sym.length bytes }

/-- Host-only helper: construct an `InputContext` from a Lean `String`. -/
def mkInputContext (input : String) (_fileName : String := "<input>") : InputContext :=
  mkInputContextFromBytes (Sym.ofString input)

@[inline] def size (c : InputContext) : Nat := c.byteCount

@[inline] def atEnd (c : InputContext) (idx : Nat) : Bool :=
  Nat.ble c.byteCount idx

/-- Host-only diagnostic helper: compute 1-based `(line, column)` for a byte index `idx`. -/
def lineCol (c : InputContext) (idx : Nat) : Nat × Nat :=
  let rec go : Sym → Nat → Nat → Nat → Nat × Nat
    | .nil, _, line, col => (line, col)
    | _, 0, line, col => (line, col)
    | .cons b rest, k + 1, line, col =>
      if Nat.beq b 10 then go rest k (line + 1) 1
      else if Nat.ble 128 b && Nat.ble b 191 then go rest k line col
      else go rest k line (col + 1)
  go c.bytes idx 1 1

end InputContext

/-! ## `SyntaxStack` -/

/-- Pure syntax stack used by parser combinators to build `Stx` nodes.
    Represented as a top-first list `rev` and cached `len` so `push`, `pop`, and `back`
    are $O(1)$ constructor operations with zero `Array`/`Fin` proof terms. -/
structure SyntaxStack where
  rev : List Stx := []
  len : Nat := 0
  deriving Repr, Inhabited, BEq

namespace SyntaxStack

def empty : SyntaxStack := { rev := [], len := 0 }

@[inline] def size (s : SyntaxStack) : Nat := s.len

@[inline] def isEmpty (s : SyntaxStack) : Bool := Nat.beq s.len 0

def push (s : SyntaxStack) (stx : Stx) : SyntaxStack :=
  match s with
  | ⟨rev, len⟩ => ⟨stx :: rev, Nat.add len 1⟩

def pop (s : SyntaxStack) : SyntaxStack :=
  match s with
  | ⟨_ :: xs, len⟩ => ⟨xs, Nat.sub len 1⟩
  | ⟨[], _⟩ => ⟨[], 0⟩

def back (s : SyntaxStack) : Stx :=
  match s.rev with
  | x :: _ => x
  | []     => .missing

def getD (s : SyntaxStack) (i : Nat) : Stx :=
  if Nat.ble s.len i then .missing
  else Syntax.listGetD s.rev (Nat.sub (Nat.sub s.len 1) i) .missing

/-- Pop `n` elements from the top of `rev`, accumulating them directly into a `Stx` list (`scons`/`snil`)
    in left-to-right order (zero intermediate `List` → `Array` → `Stx` conversions!). -/
def popTopNStx : Nat → List Stx → Stx → Stx × List Stx
  | 0, rev, acc           => (acc, rev)
  | _, [], acc            => (acc, [])
  | n + 1, x :: rest, acc => popTopNStx n rest (.scons x acc)

/-- Drop `n` elements from the top of `rev`. -/
def dropTopN : Nat → List Stx → List Stx
  | 0, rev         => rev
  | _, []          => []
  | n + 1, _ :: xs => dropTopN n xs

def shrink (s : SyntaxStack) (newSize : Nat) : SyntaxStack :=
  match s with
  | ⟨rev, len⟩ =>
    if Nat.ble len newSize then ⟨rev, len⟩
    else ⟨dropTopN (Nat.sub len newSize) rev, newSize⟩

@[inline] def bindList (xs : List α) (k : List α → β) : β := k xs

end SyntaxStack

/-! ## `ParserError` (Pure `Sym`, Zero `String`) -/

/-- Deterministic parse error with byte offset, unexpected message (`Sym`), and expected tokens (`List Sym`). -/
structure ParserError where
  pos        : Nat := 0
  unexpected : Sym := .nil
  expected   : List Sym := []
  deriving Repr, Inhabited, BEq

namespace ParserError

def symMem (x : Sym) : List Sym → Bool
  | [] => false
  | y :: ys => if Sym.beq x y then true else symMem x ys

def appendUnique : List Sym → List Sym → List Sym
  | acc, [] => acc
  | acc, x :: xs =>
    if symMem x acc then appendUnique acc xs
    else appendUnique (x :: acc) xs

def merge (e1 e2 : ParserError) : ParserError :=
  if Nat.ble (Nat.add e1.pos 1) e2.pos then e2
  else if Nat.ble (Nat.add e2.pos 1) e1.pos then e1
  else
    { pos        := e1.pos
      unexpected := if Sym.isEmpty e1.unexpected then e2.unexpected else e1.unexpected
      expected   := appendUnique e1.expected e2.expected }

/-- Host-only error formatting (never called inside circuit closure). -/
def toString (ctx : InputContext) (e : ParserError) : String :=
  let (line, col) := ctx.lineCol e.pos
  let unexp := if Sym.isEmpty e.unexpected then "parse error" else Sym.toString e.unexpected
  let exp := match e.expected with
    | [] => ""
    | es => s!"; expected {strIntercalatePure ", " (es.map Sym.toString)}"
  s!"<input>:{line}:{col}: {unexp}{exp}"

end ParserError

/-! ## `TokenCacheEntry` & `ParserState` -/

/-- Single-entry token lookahead cache to avoid re-scanning tokens after backtracking.
    `tokCol` stores the 0-based leading indentation column when `token` starts a new line. -/
structure TokenCacheEntry where
  valid      : Bool := false
  startPos   : Nat := 0
  stopPos    : Nat := 0
  token      : Stx := .missing
  afterBytes : Sym := .nil
  tokCol     : Nat := 0
  deriving Repr, Inhabited

/-- Pure state threaded through every parser combinator.
    Carries `remBytes : Sym` (`ByteList`) directly so lexing and backtracking are $O(1)$!
    `lastTokStop` records the byte end position of the last consumed token (before trailing
    horizontal whitespace), enabling $O(1)$ zero-whitespace checks (`Type*`, `a[i]`, `a.f`, `n#w`).
    `currLineIndent` records the 0-based column of the first token on the current line in $O(1)$
    for Lean 4's off-side multiline function application rule! -/
structure ParserState where
  stxStack       : SyntaxStack := SyntaxStack.empty
  lhsPrec        : Nat := 0
  pos            : Nat := 0
  remBytes       : Sym := .nil
  cache          : TokenCacheEntry := {}
  errorMsg       : Option ParserError := none
  lastTokStop    : Nat := 0
  currLineIndent : Nat := 0
  deriving Repr, Inhabited

namespace ParserState

/-- Construct an initial `ParserState` positioned at the start of `bytes`. -/
def init (bytes : Sym) : ParserState :=
  { remBytes := bytes }

@[inline] def bindState (s : ParserState) (k : ParserState → α) : α := k s

@[inline] def hasError (s : ParserState) : Bool :=
  s.errorMsg.isSome

@[inline] def stackSize (s : ParserState) : Nat :=
  s.stxStack.size

def restore (s : ParserState) (iniSz : Nat) (iniPos : Nat) (iniBytes : Sym) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, _, _, cache, _, lastStop, lineInd⟩ =>
    match stack.shrink iniSz with
    | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec, iniPos, iniBytes, cache, none, lastStop, lineInd⟩

def setPos (s : ParserState) (newPos : Nat) (newBytes : Sym) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, _, _, cache, err, lastStop, lineInd⟩ =>
    ⟨stack, lhsPrec, newPos, newBytes, cache, err, lastStop, lineInd⟩

def pushSyntax (s : ParserState) (stx : Stx) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩ =>
    match stack.push stx with
    | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩

def popSyntax (s : ParserState) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩ =>
    match stack.pop with
    | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩

def shrinkStack (s : ParserState) (iniSz : Nat) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩ =>
    match stack.shrink iniSz with
    | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩

def mkNode (s : ParserState) (k : FName) (iniSz : Nat) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩ =>
    if err.isSome && Nat.beq stack.len iniSz then
      match stack.push .missing with
      | ⟨rev', len'⟩ => ⟨⟨rev', len'⟩, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩
    else
      let count := Nat.sub stack.len iniSz
      match SyntaxStack.popTopNStx count stack.rev .snil with
      | (children, restRev) =>
        let newStack : SyntaxStack :=
          ⟨Stx.node .none k children :: restRev, Nat.add iniSz 1⟩
        ⟨newStack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩

def mkTrailingNode (s : ParserState) (k : FName) (iniSz : Nat) (lhsPrec : Nat) : ParserState :=
  match s with
  | ⟨stack, _, pos, remBytes, cache, err, lastStop, lineInd⟩ =>
    let baseSz := Nat.sub iniSz 1
    let count := Nat.sub stack.len baseSz
    match SyntaxStack.popTopNStx count stack.rev .snil with
    | (children, restRev) =>
      let newStack : SyntaxStack :=
        ⟨Stx.node .none k children :: restRev, Nat.add baseSz 1⟩
      ⟨newStack, lhsPrec, pos, remBytes, cache, err, lastStop, lineInd⟩

def setError (s : ParserState) (e : ParserError) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, _, lastStop, lineInd⟩ =>
    ⟨stack, lhsPrec, pos, remBytes, cache, some e, lastStop, lineInd⟩

def mkError (s : ParserState) (expected : Sym) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, _, lastStop, lineInd⟩ =>
    match stack.push .missing with
    | ⟨rev', len'⟩ =>
      ⟨⟨rev', len'⟩, lhsPrec, pos, remBytes, cache, some { pos := pos, expected := [expected] }, lastStop, lineInd⟩

def mkUnexpectedError (s : ParserState) (msg : Sym) (expected : List Sym := []) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, pos, remBytes, cache, _, lastStop, lineInd⟩ =>
    ⟨stack, lhsPrec, pos, remBytes, cache, some { pos := pos, unexpected := msg, expected := expected }, lastStop, lineInd⟩

def mkEOIError (s : ParserState) (expected : List Sym := []) : ParserState :=
  s.mkUnexpectedError (s% "unexpected end of input") expected

def mkErrorAt (s : ParserState) (expected : Sym) (errPos : Nat) (iniSz : Nat)
    (iniBytes : Sym) : ParserState :=
  match s with
  | ⟨stack, lhsPrec, _, _, cache, _, lastStop, lineInd⟩ =>
    match (stack.shrink iniSz).push .missing with
    | ⟨rev', len'⟩ =>
      ⟨⟨rev', len'⟩, lhsPrec, errPos, iniBytes, cache, some { pos := errPos, expected := [expected] }, lastStop, lineInd⟩

end ParserState

/-! ## `IxParserEnv`, Declarative `NotationRule` / `MacroRule`, & `IxParserContext` -/

/-- User-defined or builtin operator descriptor for the Pratt expression parser. -/
inductive FixityKind where
  | infixl
  | infixr
  | infixn
  | prefixOp
  | postfixOp
  deriving BEq, DecidableEq, Repr, Inhabited

structure OperatorSpec where
  symbol   : Sym
  kind     : FName
  fixity   : FixityKind
  prec     : Nat
  targetFn : Option FName := none
  deriving BEq, Repr, Inhabited

/-- A single item in a user-defined mixfix `notation` or `macro` pattern. -/
inductive NotationItem where
  | sym (token : Sym)
  | var (name : FName) (prec : Nat := 0)
  deriving BEq, Repr, Inhabited

/-- A grammar rule registered by `notation`, `syntax`, or `macro` in `IxParserEnv`. -/
structure NotationRule where
  ruleName : FName
  prec     : Nat := 65
  items    : List NotationItem := []
  rhs      : Stx := .missing
  deriving BEq, Repr, Inhabited

/-- A declarative pattern-matching macro expansion rule (`Stx → Stx`). -/
structure MacroRule where
  pat : Stx
  rhs : Stx
  deriving BEq, Repr, Inhabited

/-- Look up a bound syntax tree for `id` in `bindings`. -/
def lookupSyntaxBinding (id : FName) : List (FName × Stx) → Option Stx
  | [] => none
  | (k, v) :: rest => if FName.beq k id then some v else lookupSyntaxBinding id rest

/-- Substitute macro pattern bindings `(varName, replacementStx)` into a template `Stx` tree. -/
def substSyntaxVars : Nat → List (FName × Stx) → Stx → Stx
  | 0, _, stx => stx
  | fuel + 1, bindings, stx =>
    match stx with
    | .ident _ _ id =>
      match lookupSyntaxBinding id bindings with
      | some rep => rep
      | none     => stx
    | .node info kind args =>
      if FName.beq kind SyntaxKindF.antiquotTerm then
        let varId := Syntax.getIdF (args.getD 1 .missing)
        match lookupSyntaxBinding varId bindings with
        | some rep => rep
        | none     => stx
      else
        .node info kind (substSyntaxVarsList fuel bindings args)
    | _ => stx
where
  substSyntaxVarsList : Nat → List (FName × Stx) → Stx → Stx
    | fuel, bindings, .scons h t =>
      .scons (substSyntaxVars fuel bindings h) (substSyntaxVarsList fuel bindings t)
    | _, _, _ => .snil

/-- Match a surface `Stx` node `stx` against a macro pattern `pat`, returning
    `some bindings` if `stx` matches `pat`. -/
def matchSyntaxPattern : Nat → Stx → Stx → List (FName × Stx) → Option (List (FName × Stx))
  | 0, _, _, _ => none
  | fuel + 1, pat, stx, acc =>
    match pat with
    | .node _ pKind pArgs =>
      if FName.beq pKind SyntaxKindF.antiquotTerm then
        let varId := Syntax.getIdF (pArgs.getD 1 .missing)
        if FName.isAnonymous varId then some acc
        else some ((varId, stx) :: acc)
      else
        match stx with
        | .node _ sKind sArgs =>
          if !FName.beq pKind sKind || !Nat.beq pArgs.size sArgs.size then none
          else
            if (FName.beq pKind SyntaxKindF.macroCall || FName.beq pKind SyntaxKindF.appTerm) &&
               Nat.ble 1 pArgs.size then
              match pArgs, sArgs with
              | .scons pHead pRest, .scons sHead sRest =>
                let headOk : Option (List (FName × Stx)) :=
                  match pHead, sHead with
                  | .ident _ _ pId, .ident _ _ sId =>
                    if FName.beq pId sId then some acc else none
                  | _, _ => matchSyntaxPattern fuel pHead sHead acc
                match headOk with
                | some acc1 => matchSyntaxChildren fuel pRest sRest acc1
                | none => none
              | _, _ => none
            else
              matchSyntaxChildren fuel pArgs sArgs acc
        | _ => none
    | .ident _ _ patId =>
      if FName.isAnonymous patId then some acc
      else some ((patId, stx) :: acc)
    | .atom _ patVal =>
      match stx with
      | .atom _ stxVal => if Sym.beq patVal stxVal then some acc else none
      | _              => none
    | .missing => some acc
    | .snil | .scons .. => none
where
  matchSyntaxChildren : Nat → Stx → Stx → List (FName × Stx) → Option (List (FName × Stx))
    | _, .snil, .snil, curAcc => some curAcc
    | fuel, .scons pChild pRest, .scons sChild sRest, curAcc =>
      match matchSyntaxPattern fuel pChild sChild curAcc with
      | some nextAcc => matchSyntaxChildren fuel pRest sRest nextAcc
      | none => none
    | _, _, _, _ => none

/-- Try matching `stx` against the first applicable `MacroRule` in `rules`. -/
def expandOneMacroStep? : List MacroRule → Stx → Option Stx
  | [], _ => none
  | r :: rs, stx =>
    match matchSyntaxPattern 64 r.pat stx [] with
    | some bindings => some (substSyntaxVars 64 bindings r.rhs)
    | none          => expandOneMacroStep? rs stx

/-- Expand top-level macro matches on `stx` up to `fuel` steps. -/
def expandTopMacroPure : Nat → List MacroRule → Stx → Stx
  | 0, _, stx => stx
  | fuel + 1, rules, stx =>
    match rules with
    | [] => stx
    | _  =>
      match expandOneMacroStep? rules stx with
      | some stx' => expandTopMacroPure fuel rules stx'
      | none      => stx

/-- Visibility scope of a dynamic notation/operator/macro declaration. -/
inductive NotationVisibility where
  | globalVis
  | localVis
  | scopedVis (ns? : Option FName := none)
  deriving BEq, Repr, Inhabited

/-- Rollback snapshot frame pushed on `section` / `namespace` and popped on `end`. -/
structure NotationScopeFrame where
  scopeName      : FName := .anon
  isNamespace    : Bool := false
  savedTokens    : Trie Sym := Trie.empty
  savedOperators : List OperatorSpec := []
  savedNotations : List NotationRule := []
  savedCurrNs    : FName := .anon
  deriving Repr, Inhabited

/-- Scoped notation/operator bucket keyed by namespace (activated by `open scoped Ns`). -/
structure ScopedNotationBucket where
  ns        : FName
  operators : List OperatorSpec := []
  notations : List NotationRule := []
  tokens    : List Sym := []
  deriving Repr, Inhabited

/-- Pure, deterministic, rollback-safe parser environment holding token trie, reserved
    keywords, dynamic operators, mixfix notations, section/namespace rollback stack,
    and namespace-keyed `scoped` notation buckets. -/
structure IxParserEnv where
  tokens        : Trie Sym
  keywords      : Trie Bool
  operators     : List OperatorSpec := []
  notations     : List NotationRule := []
  scopeStack    : List NotationScopeFrame := []
  scopedBuckets : List ScopedNotationBucket := []
  currNs        : FName := .anon
  deriving Repr, Inhabited

namespace IxParserEnv

@[inline] def bindParserEnv (env : IxParserEnv) (k : IxParserEnv → α) : α := k env

end IxParserEnv

/-- Reader context for `ParserFn`. `inNorm` / `inAbs` track whether we are inside `‖ ... ‖` or
    `| ... |` so a closing `‖` / `|` is never misread as a nested argument delimiter! -/
structure IxParserContext where
  inputCtx : InputContext
  env      : IxParserEnv
  prec     : Nat := 0
  inNorm   : Bool := false
  inAbs    : Bool := false
  deriving Repr, Inhabited

/-- A pure, total parser combinator. -/
abbrev ParserFn := IxParserContext → ParserState → ParserState

/-- Scope layer for authenticated `IxParserEnv` entries (Pollack Defense 2). -/
inductive ParserLayer where
  | globalLayer
  | scopedLayer
  | localLayer
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ParserLayer

def toU8 : ParserLayer → UInt8
  | .globalLayer => 0
  | .scopedLayer => 1
  | .localLayer  => 2

def ofU8? : UInt8 → Option ParserLayer
  | 0 => some .globalLayer
  | 1 => some .scopedLayer
  | 2 => some .localLayer
  | _ => none

end ParserLayer

/-- Tagged entry in an authenticated `(global, scoped, local)` `IxParserEnv`. -/
inductive ParserEntryKind where
  | operator (fixity : FixityKind) (prec : Nat)
  | notation (prec : Nat)
  | macro
  deriving BEq, Repr, Inhabited

/-- A single authenticated parser environment entry bound into `importsAddr`. -/
structure AuthParserEntry where
  layer : ParserLayer
  symbol : Sym
  kind : ParserEntryKind
  deriving BEq, Repr, Inhabited

/-- Authenticated `(global, scoped, local)` parser environment bundle preventing
    unauthenticated syntax/operator/macro spoofing (Pollack Defense 2). -/
structure LayeredParserEnv where
  globalEnv : IxParserEnv := { tokens := Trie.empty, keywords := Trie.empty }
  scopedEnv : IxParserEnv := { tokens := Trie.empty, keywords := Trie.empty }
  localEnv  : IxParserEnv := { tokens := Trie.empty, keywords := Trie.empty }
  entries : List AuthParserEntry := []
  deriving Repr, Inhabited

end Ix.Frontend.Parser
