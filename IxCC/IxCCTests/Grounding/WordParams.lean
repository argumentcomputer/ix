import IxCCTests.Src.StatementWords
import IxCC.Ground.ExtResW
import IxCC.Cli

/-! # `tests-grounding`: refusals of the word-parameter gate

The parameter kinds a root's binder types give (`IxCC.Correct.paramKindsOf?`) and the gate at
those kinds (`IxCC.Correct.groundCheckExtResW`):

* On `StatementWords.mulHi32 : UInt32 → UInt32 → UInt32` (`src-statement-words`),
  `paramKindsOf?` reads `[some w32, some w32]` off the real declaration, and refuses, naming the
  parameter, a copy whose parameter 1 is `Bool` (an enumeration) or whose parameter 0 is
  `Nat → Nat` (a function; the closure has no `List` or `Prod` to build a data type from).
* On `UInt32.toNat : UInt32 → Nat` (`bench-arrays/array-qsort`, loaded with `entry` as a second
  root so that the closure has the `Prod` the gate's result schema needs), `groundCheckExtResW`
  accepts the root at the kinds its declaration gives and refuses kinds that disagree with the
  declared parameter types: another width, `Nat` in place of the word, and a missing or an extra
  parameter. The kinds are untrusted, so the gate must check them against the kernel's type of
  the root. -/

namespace IxCCTests.Grounding.WordParams

open IxCC
open IxCC.Src (CId Width Term Program Decl)
open IxCCTests.Src (Assert expect)

/-- `p` with `c`'s declared type replaced by `ty`. -/
def withType (p : Program) (c : CId) (ty : Term) : Program :=
  match p.entry? c with
  | some e =>
    let d : Decl := match e.decl with
      | .defn k s l _ v => .defn k s l ty v
      | d => d
    { p with consts := p.consts.insert c { e with decl := d } }
  | none => p

/-- `ty`'s `i`-th Π binder's domain replaced by `dom`. -/
def setDom : Nat → Term → Term → Term
  | 0, .pi b _ cod, dom => .pi b dom cod
  | i + 1, .pi b d cod, dom => .pi b d (setDom i cod dom)
  | _, t, _ => t

/-- The `bench-arrays/array-qsort` closure rooted at `UInt32.toNat : UInt32 → Nat` and at
`entry`, whose closure brings in `Prod` (the gate's result schema needs it). -/
def loadQsort : IO Src.Loaded := do
  let dir := IxCCTests.Src.fixtures / "bench-arrays"
  let bytes ← IO.FS.readBinFile (dir / "array-qsort.ixe")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "array-qsort.equations.json")))
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let hints ← IO.ofExcept
    (Src.AutoHints.ofCompileEquationsJson env json ["UInt32.toNat", "entry"])
  match Src.loadEnv {} env hints with
  | .ok l => pure l
  | .error d => throw (IO.userError s!"array-qsort: refused ({d.code}: {d.message})")

def readsAs(r : Except String (List (Option Width))) (ts : List (Option Width)) : Bool :=
  match r with
  | .ok ts' => ts' == ts
  | .error _ => false

def showKinds (r : Except String (List (Option Width))) : String :=
  match r with
  | .ok ts => reprStr ts
  | .error m => m

def refusedWith (r : Except String (List (Option Width))) (msg : String) : Bool :=
  match r with
  | .ok _ => false
  | .error m => m == msg

def run : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    let (l, _, names, _) ← IxCCTests.Src.StatementWords.loadAll
    let p := l.program
    let index := Src.Table.addrIndex p
    let some c := (names["StatementWords.mulHi32"]?).bind index.get?
      | throw (IO.userError "StatementWords.mulHi32 not read")
    let some d := p.decl? c | throw (IO.userError "StatementWords.mulHi32 not declared")
    let ts := [some Width.w32, some Width.w32]
    expect a (readsAs (IxCC.Correct.paramKindsOf? p c) ts)
      s!"paramKindsOf? reads mulHi32's parameters as two 32-bit words, got \
        {showKinds (IxCC.Correct.paramKindsOf? p c)}"
    let some bool := p.known.bool | throw (IO.userError "the fixture has no Bool")
    let pBool := withType p c (setDom 1 d.type (.const bool []))
    expect a (refusedWith (IxCC.Correct.paramKindsOf? pBool c)
        "argumentType: parameter 1 is not Nat or a word")
      s!"paramKindsOf? refuses a Bool parameter, naming it, got \
        {showKinds (IxCC.Correct.paramKindsOf? pBool c)}"
    expect a (IxCC.Cli.wordKindsOf { pBool with roots := [(p.addr c, c)] }).isNone
      "the CLI's word route leaves a root with a Bool parameter to the Nat routes' verdict"
    expect a (IxCC.Cli.wordKindsOf { p with roots := [(p.addr c, c)] }).isSome
      "the CLI's word route takes mulHi32"
    let some nat := p.known.nat | throw (IO.userError "the fixture has no Nat")
    let natToNat : Term := .pi {} (.const nat []) (.const nat [])
    let pFun := withType p c (setDom 0 d.type natToNat)
    expect a (refusedWith (IxCC.Correct.paramKindsOf? pFun c)
        "argumentType: parameter 0 is not Nat or a word")
      s!"paramKindsOf? refuses a Nat → Nat parameter, naming it, got \
        {showKinds (IxCC.Correct.paramKindsOf? pFun c)}"
    let lb ← loadQsort
    let some (target, r) := lb.program.roots.head? | throw (IO.userError "array-qsort: no root")
    let declared := [some Width.w32]
    expect a (readsAs (IxCC.Correct.paramKindsOf? lb.program r) declared)
      s!"paramKindsOf? reads UInt32.toNat's parameter as a 32-bit word, got \
        {showKinds (IxCC.Correct.paramKindsOf? lb.program r)}"
    let gate := fun (ts : List (Option Width)) =>
      IxCC.Correct.groundCheckExtResW lb.kernel lb.program lb.ann ts target
    let ok := match gate declared with | .ok _ => true | .error _ => false
    expect a ok s!"groundCheckExtResW accepts UInt32.toNat at its declared kinds, got \
      {match gate declared with | .ok _ => "ok" | .error e => e}"
    for bad in [[some Width.w8], [some Width.w64], [none], [], [some Width.w32, some Width.w32]] do
      let refused := match gate bad with | .ok _ => false | .error _ => true
      expect a refused s!"groundCheckExtResW must refuse UInt32.toNat at {reprStr bad}"
    IO.println s!"tests-grounding (word parameters): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (word parameters): {error}"
    return false

end IxCCTests.Grounding.WordParams
