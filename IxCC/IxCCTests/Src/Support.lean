import IxCC.Src.Load

/-! Shared support for the Src and relevance suites: fixture loading, an
assertion counter, outcome rendering and a builder for synthetic programs. -/

namespace IxCCTests.Src

open IxCC IxCC.Src IxCC.Ixon
open IxCC.Sem (Result)

def fixtures : System.FilePath := "fixtures/ixon-v4"

/-- The K1 benchmark closures, with their `entry` arity and test arguments
from `benchmarks/fixtures/manifest.json`. -/
def benchNames : List String := ["fib", "sum-loop", "ackermann", "tak", "gcd"]

/-- Assertion counter; a failed assertion throws with its message. -/
abbrev Assert := IO.Ref Nat

def expect (a : Assert) (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)
  a.modify (· + 1)

def expectEq [BEq α] [ToString α] (a : Assert) (got expected : α) (msg : String) : IO Unit :=
  expect a (got == expected) s!"{msg}: got {got}, expected {expected}"

def timed (action : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← action
  return (r, (← IO.monoMsNow) - t0)

def outcome : Result Value → String
  | .ok v => s!"ok {v.shape}"
  | .timeout => "timeout"
  | .stuck => "stuck"
  | .trap => "trap"
  | .resource _ => "resource"

/-- Outcomes compared by observation (`readbackAll`), or by shape when
there is none. -/
def sameOutcome (p : Program) : Result Value → Result Value → Bool
  | .ok a, .ok b =>
    match readbackAll p a, readbackAll p b with
    | some x, some y => x == y
    | none, none => a.shape == b.shape
    | _, _ => false
  | .timeout, .timeout | .stuck, .stuck | .trap, .trap => true
  | .resource r, .resource s => r == s
  | _, _ => false

def natOf : Result Value → Option Nat
  | .ok (.lit n) => some n
  | _ => none

/-- Force the evaluation inside `IO` (so timings measure it). -/
def runRoot (p : Program) (k : Nat) (root : CId) (args : List Nat) : IO (Result Value) :=
  IO.lazyPure fun _ => run p k root (args.map .lit)

/-- Root `(name, address)` tables for the 10 anonymous non-corpus fixtures that have neither a
`corpus.json` manifest nor a `.ixe` §4/§5 name table. -/
def anonFixtureRoots : List (String × List (String × String)) := [
  ("fixtures/fold/anonymous.ixe", [
    ("IxCCTests.Fold.powIn", "09578c1a07b82ae15f4da5b93fd9b2c5988ffcd32146ff0649de9bdf9e705762"),
    ("IxCCTests.Fold.powOut", "a229c9e469bfc12941d0a56a081b67aa956e92f0710acce7fd8f5fbca07e3f19"),
    ("IxCCTests.Fold.powOneIn", "48288baae0625af5bdb0eb44d7cddf61e2c70f6a98212cb0c7fb5f0a53fa2792"),
    ("IxCCTests.Fold.powOneOut", "c77742b300076a56b14e3ef152a76600a26ad2b3ba2c31e2e692265d7fc578a9"),
    ("IxCCTests.Fold.shlIn", "a305d7670668dd514d38d94275de655b944bf60c1c284410f5f14a1d6b128c51"),
    ("IxCCTests.Fold.shlOut", "f7d99c5f045406b7397427e5998a99eeed977c991ac483c20f16caa3e6c8624f"),
    ("IxCCTests.Fold.powMod100", "ac79a377ad6221a0debeda2403ee424bb28836da9539f9273c74eebef85c55a4"),
    ("IxCCTests.Fold.pow0At", "8b78bb18135432f7379b866cf17afeaea17bd0c7b6148ff0542358afa8c671e2"),
    ("IxCCTests.Fold.pow0Past", "01cf4b5b9bebf74a621237e90c616a4cb694054a675d30d4b405ce845fcb05fd"),
    ("IxCCTests.Fold.pow1At", "5bb8e73b94369304010d0c5529042c99300d17e07d593022bcb41e8d07edd667"),
    ("IxCCTests.Fold.pow1Past", "f0562fc6ebba8aef78138bb73417dca2fdb92b4dc3acf369a8fe4fdb0517cb4b"),
    ("IxCCTests.Fold.pow2At", "631fdb26d08382122510ef9a39e6127c9e6712defce712df52889ee392201c46"),
    ("IxCCTests.Fold.pow2Past", "a677cc81899ec75646681754dab8473d68eea6db000f78d91a284ed31bcd8641"),
    ("IxCCTests.Fold.pow1Far", "50c86f48626c16c703d5b7bce86af280ca1f9b5daf70fa512805a9021a7a1ef6"),
    ("IxCCTests.Fold.shl0Past", "5353ff00bdb32204ef699c8c3c2d42632598b72a17e6b4a2457428e7a351a532"),
    ("IxCCTests.Fold.shl1At", "f61f111868434d23cbf96bedd72ed416d18aa6d218fca0952db2f79964bf0519"),
    ("IxCCTests.Fold.shl1Past", "effde6a4eab14dd882d04711036d8d1a91bc5531309e663a08f980a6d5c32b29"),
    ("IxCCTests.Fold.shl2Past", "0d791aca498db21195c0ff02cc8318eb736b7c3bed581e3100860d57c94599a6"),
    ("IxCCTests.Fold.mulChain32", "c9a16d1a646cbb5cfacd9a41bd280a5e5e1fa5071a91906cc11db72fc1f613b5"),
    ("IxCCTests.Fold.litIn", "972ad9c060ed5838ac85e2a7de2453ee2bded7fe0438f15465d55280743acbbd"),
    ("IxCCTests.Fold.litOut", "cd8903bbe74d22ea0b776200f606b70b190f6c4e24a5499b8ff664947b83bbdd")
  ]),
  ("fixtures/rc/budget/anonymous.ixe", [
    ("IxCCTests.Own.Budget.fanUnder", "f6f068c62cdff1e37ae8506967e7f71bbb054023e12f96e73491e202e041c1e6"),
    ("IxCCTests.Own.Budget.fanOver", "69bcd985df27740bdad20166314eccee6a3cd756aa9e86b100d7136ecba54847")
  ]),
  ("fixtures/rc/deep/anonymous.ixe", [
    ("IxCCTests.Cert.Deep.deep240", "1e817bbfb365d30e4eab90795eef212e478b0b388efb4cfa561f1d2c346980d5"),
    ("IxCCTests.Cert.Deep.deep168", "6e46bf0287e6a1bf7798eec688fcc95c74820cd472c619a7705757c7904ea1e5")
  ]),
  ("fixtures/rc/real-source/anonymous.ixe", [
    ("IxCCTests.Own.H0.reverseList", "ba0e816640e6083b898e0e39921ea49b2bda50562a4d2a19eb17d4f791cab63e"),
    ("IxCCTests.Own.H0.reverseRepeated", "672cd89e5834270d3adc46cddc6e937448effe9e904365d2712955a9c5936398"),
    ("IxCCTests.Own.H0.sharedReverse", "19b74c7aa16752c98af0f3881f4e3ee5e794787a95a1e93777e793cec2e8d267")
  ]),
  ("fixtures/ixon-v4/erased-blocks/blocks.ixe", [
    ("ErasedBlocks.mainB", "e8df4a5c960447da164eb0886ca091b5abcb9b3f8e9c4c736a1eec87e2ac94f7"),
    ("ErasedBlocks.mainM2", "66ad2cb5f550760f9f840fbac47d129b5a9e7786d58aaa4331f9588a80d7a0c6"),
    ("ErasedBlocks.mainN", "83eb4a59337964f1a72ba14ecc2790bac033c58882c65668e1f572a547deb1b4"),
    ("ErasedBlocks.mainN1", "61f114618c1429de287e42b001881099bb498bd92d0a1669e59f525a49d1edf1"),
    ("ErasedBlocks.mainR", "f7ef91e3654b387d71e962e7bd7227d507f1bd06b7045d71661fceb91aef2cd0"),
    ("ErasedBlocks.r0", "63af8f0da3438e0537321150a9792287d4a4d20b38bdc9a2be385b86ad473563"),
    ("ErasedBlocks.r1", "d3f43b95252d4efbb1c27fe061371bd8d0c06980cd459e0620e5f1140ad28f76"),
    ("ErasedBlocks.r2", "c3631f29dc211bb6cd3732b83609a83d96bc5b79a319ffa7e91e50887a0dae52")
  ]),
  ("fixtures/ixon-v4/kernel-hints/hints.ixe", [
    ("KernelHints.root", "251333c60749b371b46139f7a4f71f937e773a56d254c9102947774a45291866")
  ]),
  ("fixtures/ixon-v4/src-diag/diag.ixe", [
    ("SrcDiag.rootPartial", "f7afdee8179936ccda7ec1019454c3c91df1845e97bae0736aecf82fadf6a3b6"),
    ("SrcDiag.rootMixHash", "1ea58484aeba18c007db676b67f166c71fad44ec4c22c278d101a433a884ea3d"),
    ("SrcDiag.rootFloat", "b93839998e01ceb38dcd4142c863fad552b3197f135e86f4ed2626416342e7b5"),
    ("SrcDiag.rootClassical", "f07f99ac21f24c1d8d78dfae26bbae0ca4a1222e8b97042bd4db674fa343ac89"),
    ("SrcDiag.rootOpaqueId", "64c1548f5a6c1356b93367698cceedccc2383579804f48e7fedcfd713ef9f5fa")
  ]),
  ("fixtures/ixon-v4/src-diag/sorry.ixe", [
    ("SrcDiag.rootSorry", "d896c4a432972c1e373d1581a5f63026fe8134d4ccf9c3e04f4e90284b46fc5d")
  ]),
  ("fixtures/ixon-v4/src-sortpoly/sortpoly.ixe", [
    ("SortPoly.comp", "a4b4b6bfd9c7a5dd561150f480349edcc824e4ad457f52a7c6d5afacca6146f2"),
    ("SortPoly.throughRoot", "09191977dcf019491e0075a12127b799f15a8fafae2c957289416cc3720403a5"),
    ("SortPoly.punitCases", "503907e1ef6c6b863d3ecf4d25b62d57e4fd4b817e01502223ed292bde371b78"),
    ("SortPoly.punitCasesType", "c59c2c9335fb70aa66f32c70c83ccea00ffe945eb230769417143fc92df210f5"),
    ("SortPoly.punitRec", "ad6c3ef97d5b665bc7e32fefa2f10db293e88bf10b0435f3b087a00f1e1c205d"),
    ("SortPoly.unitBoth", "22831298425c763a6ec513180fc6586803dde741326e65d4e300fe529c29fcf1"),
    ("SortPoly.sigmaRoot", "7663db98af6e0c23082dcd9888c7fb75aff02d7b3891b40f719db981ebda81d2"),
    ("SortPoly.typeArg", "07e07e7d38b1bebdcd5c151aaf5631dea3d25f1098aec0bf8d08c12a7dd7a8c1")
  ]),
  ("fixtures/ixon-v4/src-words/words.ixe", [
    ("Words.u8", "0afbfa0e6d6697be03c6a49b9fc63c7b5a1daf949def2808811c44e938dafb9f"),
    ("Words.u16", "d37b928517aaad2a769a39a1fb4373ddb033ad733ebd322ee2b52a55c6104d69"),
    ("Words.u32", "7d1ec62ed221b07d5b4a634a47f642e9bfb4b7646436e53f7de6767fd29c7359"),
    ("Words.u64", "e04a214c8a4b800a31efd3223afbec2c9ea506191e36edc19b7498c08e6b7205")
  ]),
  ("fixtures/stdin/xor.ixe", [
    ("entry", "40e444b54ffbecd5276f1cd5e62aa67be785e5869f8dec193fbc25e71109754f")
  ])
]

/-- Look up the `(name, hex-address)` root table for an anonymous fixture closure: first from an
adjacent `corpus.json`, then from `anonFixtureRoots`. Returns `none` for named `.ixe` closures
whose roots resolve via §4/§5 metadata. -/
def fixtureRootsOf (ixe : System.FilePath) : IO (Option (List (String × String))) := do
  let dir := ixe.parent.getD "."
  let corpus := dir / "corpus.json"
  if let some fname := ixe.fileName then
    if ← corpus.pathExists then
      let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile corpus))
      if let .ok fxs := (j.getObjVal? "fixtures") >>= (·.getArr?) then
        for fx in fxs do
          let closPath := ((fx.getObjVal? "closure") >>= (·.getObjValAs? String "path")).toOption
          if closPath == some fname then
            if let .ok rs := (fx.getObjVal? "roots") >>= (·.getArr?) then
              let pairs := rs.toList.filterMap fun r =>
                match r.getObjValAs? String "name", r.getObjValAs? String "address" with
                | .ok nm, .ok addr => if addr.isEmpty then none else some (nm, addr)
                | _, _ => none
              if !pairs.isEmpty then return some pairs
  let norm := ixe.toString
  if let some (_, pairs) := anonFixtureRoots.find? fun (sfx, _) => norm.endsWith sfx then
    return some pairs
  return none

/-- Additional non-root constants recorded in anonymous corpus closures (`Decline.composeClosure`
in `phase1-decline/closures.ixe`, and the explicit proposal helper theorems in
`phase2-arity/arity.ixe`). -/
def extraCorpusConsts : List (String × List (String × String)) := [
  ("fixtures/corpus/phase1-decline/closures.ixe", [
    ("Decline.composeClosure", "46bb0e02bf940ad5fb203bc2fc93a2192cdf9641719cab6a1ca08da72a2fb2a3")
  ]),
  ("fixtures/corpus/phase2-arity/arity.ixe", [
    ("Arity.main4_eta", "507a37596db14a6e4e48427ddc5f2192ab36510164ad8d3ccf958ac667ff015d"),
    ("Arity.fastDouble", "0dbf8bd626c480ab9b7c005c353647b2d7a15bda66ec6ffc60f889ceaa6860e4"),
    ("Arity.slowDouble_eq", "0eaff813ac0fe2d349b679ec17c2c95f6e189f6397efe3cd546d9979c854f297"),
    ("Arity.spin.eq_def", "5f7cb2af05f2e2620036a4977173ca102a122f1fe0807d092800392977a3a257")
  ])
]

/-- Convert root names for `ixe` into `AutoHints.resolveRoots` / `--root` specifications
(`NAME=<64-hex>` for anonymous fixtures, bare `NAME` for named `.ixe` closures). When `roots` is
empty, returns every recorded root of an anonymous fixture (or `[]` for a named `.ixe`). -/
def rootSpecsFor (ixe : System.FilePath) (roots : List String := []) : IO (List String) := do
  let norm := ixe.toString
  let extras := (extraCorpusConsts.find? fun (sfx, _) => norm.endsWith sfx).map (·.2) |>.getD []
  match ← fixtureRootsOf ixe with
  | some pairs =>
    if roots.isEmpty then
      return pairs.map fun (n, h) => s!"{n}={h}"
    else
      let allPairs := pairs ++ extras
      return roots.map fun r =>
        if r.contains '=' || (Ixon.Address.fromString r).isSome then r
        else match allPairs.find? (·.1 == r) with
          | some (n, h) => s!"{n}={h}"
          | none => r
  | none => return roots

/-- CLI `--root SPEC` argument list for `ixe` and `roots`. -/
def rootArgsFor (ixe : System.FilePath) (roots : List String := []) : IO (List String) :=
  return (← rootSpecsFor ixe roots).flatMap (["--root", ·])

/-- Load a fixture `.ixe` via `Src.loadAuto` (no `.equations.json` sidecar). -/
def loadFixture (ixe : System.FilePath) (roots : List String := []) (cfg : LoadConfig := {})
    (oracle : RelOracle := kernelOracle) : IO Loaded := do
  let bytes ← IO.FS.readBinFile ixe
  let specs ← rootSpecsFor ixe roots
  match loadAuto bytes specs cfg oracle with
  | .ok l => pure l
  | .error d => throw (IO.userError s!"{ixe}: {d}")

def loadBench (name : String) (cfg : LoadConfig := {})
    (oracle : RelOracle := kernelOracle) : IO Loaded :=
  loadFixture (fixtures / "bench-k1" / s!"{name}.ixe") [] cfg oracle

def loadK1 (cfg : LoadConfig := {}) (oracle : RelOracle := kernelOracle) :
    IO Loaded :=
  loadFixture (fixtures / "k1/k1.ixe") [] cfg oracle

/-- Load `k1.ixe` with extra roots (constants run directly by a test must be
roots, so that the annotator and `Admit` reach them). -/
def loadK1Roots (extra : Array IxCC.Ixon.Address) (cfg : LoadConfig := {}) :
    IO Loaded := do
  let ixe := fixtures / "k1/k1.ixe"
  let bytes ← IO.FS.readBinFile ixe
  let env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv bytes)
  let baseRoots ← IO.ofExcept (AutoHints.resolveRoots env (← rootSpecsFor ixe []))
  let allRoots := baseRoots ++ extra.map (·, none)
  match loadEnvAuto cfg env allRoots with
  | .ok l => pure l
  | .error d => throw (IO.userError s!"k1.ixe with extra roots: {d}")

/-- The root recorded under an untrusted sidecar name. -/
def rootNamed (l : Loaded) (name : String) : IO CId := do
  match l.hints.roots.find? (·.2 == some name) with
  | some (a, _) =>
    match l.program.lookup a with
    | some c => pure c
    | none => throw (IO.userError s!"root {name} is not in the closure")
  | none => throw (IO.userError s!"no root named {name}")

/-! ## The front end without `Relevance.checkCanonical`

`Src.Recheck.annotation`, and so `Src.Recheck.run`, `finish` and every
verifier, refuses any irrelevant tag the declaration types do not justify
(`Relevance.checkCanonical`). Erasure is correct for every annotation tiers S
and C accept, and the suites test it on annotations the canonical check
refuses: synthetic programs whose placeholder types justify nothing, and
mutants of real annotations. These are the production steps with only that
check left out; the suites assert separately what the production path does
with the same inputs (`canonicalVerdict`). -/

/-- `Src.Recheck.annotation` without `Relevance.checkCanonical`. -/
def annotationNoCanonical (p : Program) (ann : Relevance.Ann) :
    Except IxCC.Src.Recheck.Error (Program × Relevance.Checked) :=
  match Relevance.install p ann with
  | .error msg => .error (.install msg)
  | .ok p =>
    match Relevance.check p ann with
    | .error errs => .error (.relevance errs)
    | .ok checked => .ok (Lazify.run p checked.keys, checked)

/-- `Src.Recheck.run` without `Relevance.checkCanonical`. -/
def recheckNoCanonical (cfg : Table.Config) (p : Program) (ann : Relevance.Ann) :
    Except IxCC.Src.Recheck.Error (Program × Relevance.Checked) :=
  match Table.validate cfg p with
  | .error msg => .error (.table msg)
  | .ok () => annotationNoCanonical p ann

/-- `finish` without `Relevance.checkCanonical`. -/
def finishNoCanonical (cfg : LoadConfig) (hints : Hints) (p : Program) (ann : Relevance.Ann) :
    Except Diag (Program × Relevance.Checked × Admitted) := do
  let (p, checked) ← match annotationNoCanonical p ann with
    | .ok r => pure r
    | .error (.install msg) => throw (Diag.of "relevance-S1" msg)
    | .error (.relevance errs) =>
      let first := errs[0]?.map (·.rule) |>.getD "S1"
      throw (Diag.of s!"relevance-{first}"
        (String.intercalate "; " (errs.toList.take 8 |>.map (·.render p))))
    | .error (.table msg) => throw (Diag.of "table-recheck" msg)
  let admitted ← match admit p (Loaded.names hints) cfg.admit with
    | .ok a => pure a
    | .error diags =>
      throw ((diags[0]?.getD (Diag.of "admit" "rejected")) |> fun d =>
        { d with message := String.intercalate "; " (diags.toList.map toString) })
  return (p, checked, admitted)

/-- What the production front end does with an annotation tiers S and C
accept: `true` if it accepts it too, `false` if `checkCanonical` refuses it
(`relevance-S1`); anything else fails the assertion, since the two paths
differ only in that check. -/
def canonicalVerdict (a : Assert) (label : String) (r : Except Diag α) : IO Bool := do
  match r with
  | .ok _ => expect a true label; pure true
  | .error d =>
    expect a (d.code == "relevance-S1") s!"{label}: refused with {d.code}, not by checkCanonical"
    pure false

/-! ## Synthetic programs -/

/-- A synthetic program under construction. Addresses are distinct fake
hashes; types are placeholders unless a rule reads them. -/
structure Builder where
  consts : Array ConstEntry := #[]
  resolve : Array (Option Resolve) := #[]
  recKind : Array (Option RecKind) := #[]
  lazy : Array (Option Nat) := #[]
  opaqueByValue : Array Bool := #[]
  known : Known := {}

namespace Builder

def fakeAddr (i : Nat) : IxCC.Ixon.Address :=
  Address.ofFn fun j => if j.val < 8 then UInt8.ofNat ((i >>> (8 * j.val)) % 256) else 0xab

def add (b : Builder) (decl : Decl) : Builder × CId :=
  let c := b.consts.size
  ({ b with consts := b.consts.push { ref := .member (fakeAddr c) 0, addr := fakeAddr c, decl }
            resolve := b.resolve.push none, recKind := b.recKind.push none
            lazy := b.lazy.push none, opaqueByValue := b.opaqueByValue.push false }, c)

def setDecl (b : Builder) (c : CId) (decl : Decl) : Builder :=
  { b with consts := b.consts.modify c fun e => { e with decl } }

def program (b : Builder) (roots : Array CId := #[]) : Program :=
  { Program.ofConsts b.consts.toList with
    table := { resolve := NatMap.ofOptions b.resolve.toList
               recKind := NatMap.ofOptions b.recKind.toList, lazy := NatMap.ofOptions b.lazy.toList
               opaqueByValue := NatMap.ofOptions (b.opaqueByValue.toList.map
                 fun x => if x then some () else none) }
    roots := roots.toList.map fun c => (fakeAddr c, c)
    known := b.known }

end Builder

/-- Append a constant with a fresh fake address; with `root`, it becomes the
only root. -/
def pushConst (p : Program) (decl : Decl) (salt : Nat) (root : Bool := false) : Program × CId :=
  let c := p.size
  let a := Builder.fakeAddr (c + salt)
  let e : ConstEntry := { ref := .member a 0, addr := a, decl }
  let p := p.push e
  (if root then { p with roots := [(a, c)] } else p, c)

/-- Placeholder type. -/
def ty : Term := .sort (.succ .zero)

def app (f : Term) (args : List Term) (m : Mode := .strict) : Term :=
  args.foldl (fun t a => .app t a m .rel) f

/-- How a test passes an argument: relevant (strictly or by name), a proof at
every instance, or a proof under a level condition (passed strictly where
it is relevant). -/
inductive A where
  | strict
  | byName
  | irr
  | irrWhen (w : PropWhen)

def A.mode : A → Mode
  | .byName => .byName
  | _ => .strict

def A.rel : A → Rel
  | .irr => Rel.prf
  | .irrWhen w => .proof w
  | _ => .rel

def appM (f : Term) (args : List (Term × A)) : Term :=
  args.foldl (fun t (a, m) => .app t a m.mode m.rel) f

/-- An argument irrelevant at every instance. -/
def appIrr (f a : Term) : Term := .app f a .strict Rel.prf

def lam (body : Term) (b : Binder := {}) : Term := .lam b ty body

def lams : Nat → Term → Term
  | 0, t => t
  | n + 1, t => lam (lams n t)

def irrArg : Term := .sort .zero

/-- Identifiers of the synthetic base program. -/
structure Base where
  nat : CId
  zero : CId
  succ : CId
  natRec : CId
  natCases : CId
  bool : CId
  btrue : CId
  bfalse : CId
  boolRec : CId
  boolCases : CId
  add : CId
  sub : CId
  beq : CId
  pair : CId
  pairMk : CId
  empty : CId
  emptyRec : CId
  isNat : CId
  isNatMk : CId
  isNatRec : CId
  quot : CId
  quotMk : CId
  quotLift : CId
  quotInd : CId
  /-- `PUnit.{u}`-like: one field-less constructor; its eliminator is a
  subsingleton one exactly at u = 0 (D18). -/
  unit : CId
  unitMk : CId
  unitRec : CId
  /-- `PSigma.{u}`-like: `mk (fst : α) (snd : Nat)` with `α : Sort u`, so its
  first field is a proof exactly at u = 0. -/
  ppair : CId
  ppairMk : CId

/-- Nat, Bool, a structure, an empty type, an index-carrying Prop family,
quotients and three primitives, with hand-written recursor rules. -/
def base : Builder × Base := Id.run do
  let mut b : Builder := {}
  let (b1, nat) := b.add (.induct true 0 0 0 ty [])
  b := b1
  let (b1, zeroC) := b.add (.ctor true 0 nat 0 0 0 (.const nat []))
  b := b1
  let (b1, succ) := b.add (.ctor true 0 nat 1 0 1 (.pi {} (.const nat []) (.const nat [])))
  b := b1
  b := b.setDecl nat (.induct true 0 0 0 ty [zeroC, succ])
  -- Nat.rec: motive, zero minor, succ minor, major.
  let natRecId := b.consts.size
  let rule0 : Rule := { ctor := zeroC, fields := 0, rhs := lams 3 (.var 1) }
  let ih := appM (.const natRecId [.var 0])
    [(.var 3, .irr), (.var 2, .byName), (.var 1, .byName), (.var 0, .strict)]
  let rhs1 := lams 4 (appM (.var 1) [(.var 0, .strict), (ih, .byName)])
  let rule1 : Rule := { ctor := succ, fields := 1, rhs := rhs1 }
  let (b1, natRec) := b.add (.recr true false 1 0 1 2 0 nat [rule0, rule1] ty)
  b := { b1 with recKind := b1.recKind.set! natRec (some .ordinary) }
  let (b1, natCases) := b.add (.defn .defn .safe 1 ty (lams 4 (.natLit 0)))
  b := { b1 with resolve := b1.resolve.set! natCases (some (.case natRec)) }
  let (b1, bool) := b.add (.induct true 0 0 0 ty [])
  b := b1
  let (b1, bfalse) := b.add (.ctor true 0 bool 0 0 0 (.const bool []))
  b := b1
  let (b1, btrue) := b.add (.ctor true 0 bool 1 0 0 (.const bool []))
  b := b1
  b := b.setDecl bool (.induct true 0 0 0 ty [bfalse, btrue])
  let (b1, boolRec) := b.add (.recr true false 1 0 1 2 0 bool
    [{ ctor := bfalse, fields := 0, rhs := lams 3 (.var 1) },
      { ctor := btrue, fields := 0, rhs := lams 3 (.var 0) }] ty)
  b := { b1 with recKind := b1.recKind.set! boolRec (some .ordinary) }
  let (b1, boolCases) := b.add (.defn .defn .safe 1 ty (lams 4 (.natLit 0)))
  b := { b1 with resolve := b1.resolve.set! boolCases (some (.case boolRec)) }
  let (b1, add) := b.add (.defn .defn .safe 0 ty (lams 2 (.natLit 0)))
  b := { b1 with resolve := b1.resolve.set! add (some (.prim .add)) }
  let (b1, sub) := b.add (.defn .defn .safe 0 ty (lams 2 (.natLit 0)))
  b := { b1 with resolve := b1.resolve.set! sub (some (.prim .sub)) }
  let (b1, beq) := b.add (.defn .defn .safe 0 ty (lams 2 (.natLit 0)))
  b := { b1 with resolve := b1.resolve.set! beq (some (.prim .beq)) }
  let (b1, pair) := b.add (.induct true 0 0 0 ty [])
  b := b1
  let (b1, pairMk) := b.add (.ctor true 0 pair 0 0 2 ty)
  b := b1
  b := b.setDecl pair (.induct true 0 0 0 ty [pairMk])
  let (b1, empty) := b.add (.induct true 0 0 0 ty [])
  b := b1
  let (b1, emptyRec) := b.add (.recr true false 1 0 1 0 0 empty [] ty)
  b := { b1 with recKind := b1.recKind.set! emptyRec (some .empty) }
  -- IsNat : Nat → Prop with `mk (n : Nat) : IsNat n`: the field is index 0.
  let (b1, isNat) := b.add (.induct true 0 0 1 ty [])
  b := b1
  let (b1, isNatMk) := b.add (.ctor true 0 isNat 0 0 1 ty)
  b := b1
  b := b.setDecl isNat (.induct true 0 0 1 ty [isNatMk])
  let (b1, isNatRec) := b.add (.recr true false 1 0 1 1 1 isNat
    [{ ctor := isNatMk, fields := 1, rhs := lams 3 (appM (.var 1) [(.var 0, .strict)]) }] ty)
  b := { b1 with recKind := b1.recKind.set! isNatRec (some (.subsingleton .always [.index 0])) }
  let (b1, quot) := b.add (.quot .type 1 ty)
  b := b1
  let (b1, quotMk) := b.add (.quot .ctor 1 ty)
  b := b1
  let (b1, quotLift) := b.add (.quot .lift 2 ty)
  b := b1
  let (b1, quotInd) := b.add (.quot .ind 1 ty)
  b := b1
  let (b1, unit) := b.add (.induct true 1 0 0 ty [])
  b := b1
  let (b1, unitMk) := b.add (.ctor true 1 unit 0 0 0 (.const unit [.var 0]))
  b := b1
  b := b.setDecl unit (.induct true 1 0 0 ty [unitMk])
  -- PUnit.rec.{v, u}: the major's type `unit.{u}` names recursor parameter 1.
  let recTy := Term.pi {} ty (Term.pi {} ty (Term.pi {} (.const unit [.var 1]) ty))
  let (b1, unitRec) := b.add (.recr true false 2 0 1 1 0 unit
    [{ ctor := unitMk, fields := 0, rhs := lams 2 (.var 0) }] recTy)
  b := { b1 with recKind := b1.recKind.set! unitRec (some (.subsingleton (.allZero [1]) [])) }
  let (b1, ppair) := b.add (.induct true 1 0 0 ty [])
  b := b1
  let (b1, ppairMk) := b.add (.ctor true 1 ppair 0 0 2 ty)
  b := b1
  b := b.setDecl ppair (.induct true 1 0 0 ty [ppairMk])
  b := { b with known := { nat := some nat, natZero := some zeroC, natSucc := some succ,
                            natRec := some natRec, bool := some bool, boolTrue := some btrue,
                            boolFalse := some bfalse } }
  return (b, { nat, zero := zeroC, succ, natRec, natCases, bool, btrue, bfalse, boolRec, boolCases, add, sub,
               beq, pair, pairMk, empty, emptyRec, isNat, isNatMk, isNatRec, quot, quotMk,
               quotLift, quotInd, unit, unitMk, unitRec, ppair, ppairMk })

/-- `p` with a copy `g` of the safe definition `f` and a theorem
`thm : @f = @g` whose proof is a placeholder (`checkCsimp` reads the
statement; the kernel never sees this program): what an entry `csimp f g thm`
needs. The new constants have fake addresses. -/
def withCsimpTwin (p : Program) (f : CId) : Option (Program × CId × CId) := do
  let some (.defn .defn .safe n ty v) := p.decl? f | none
  let eq ← p.known.eq
  let g := p.size
  let ga := Builder.fakeAddr (g + 2000000)
  let p := p.push { ref := .member ga 0, addr := ga, decl := .defn .defn .safe n ty v }
  let thm := p.size
  let ta := Builder.fakeAddr (thm + 2000000)
  let us := Table.paramUnivs n
  let stmt := Term.mkApps (.const eq [.succ .zero])
    [(ty, .strict, .rel), (.const f us, .strict, .rel), (.const g us, .strict, .rel)]
  let p := p.push { ref := .member ta 0, addr := ta, decl := Decl.thmOfTerm .safe n stmt (.natLit 0) }
  return (p, g, thm)

end IxCCTests.Src
