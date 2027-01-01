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
    ("IxCCTests.Fold.powIn", "5fd6a2bf0855678f81ac32972ecba3db1c5b0c00b31d52dc5284dbe54d7b7709e7234c41f22a70d4eaf864300887dbc17acbf1892925564cffa9d5cb86ac3ff3"),
    ("IxCCTests.Fold.powOut", "12e343f2481120ef14cdf08cf4f29611a3cf66dc63c367cc156a5ca4cf7a27c09cb0f8d06f8b2a8c86765493236eb4cff60ba17f792b04ceb414ce710b218415"),
    ("IxCCTests.Fold.powOneIn", "3daf4b513fdf8452d4bcad379732bdbd403cca1259b31e690521deca7266dde1094c0261d9eb982f2f29f24534cc78f4f84a2ae67e8a9f699c4f27dcb246b8f8"),
    ("IxCCTests.Fold.powOneOut", "d91c1ea86c9ebf3ef74891eb4e932f0e8da5a96970734d3c397d86794d3e4cb140a9784ef504d12b696da1772ddf15f5e14c3320ca2516c485c4ea5fd36ce2e8"),
    ("IxCCTests.Fold.shlIn", "cc608adeaa87db87aa1fb2ada133d25cb5c31bacf9c6b965f3ee3a906856fe3a58211f15cf222cfa5fa210a93f4ae373b2f24b07abcc28b409ecabf4d5d9165d"),
    ("IxCCTests.Fold.shlOut", "36892d011909957bbba4f8d57282ec8c8963bea00936ed79303eb45badbbd75bbce93463b08e6f32d3b9ee130b5b44ffb0a05b685753841cba09728f454cc4b4"),
    ("IxCCTests.Fold.powMod100", "e526b18b04ff93c989b94dabe1237ff67b52d225995b2bb95bc7f30ccce9c7b21506c3475ff2f61499cdd6a85b5995d356a132844092330046e3faa6a4581a56"),
    ("IxCCTests.Fold.pow0At", "79fc41e2c6df17450eca0520f36b407b9220cd1a5da7544f00d3cee2c2c7cf57e6e8de8ad9d368a769e8ee30c8bab82621a05a61f2203118dfcdc1e55477ab3c"),
    ("IxCCTests.Fold.pow0Past", "74506b255b0514e11155bede4be0a8663017ae8c107c5bd02e5c91c8623600195a33686f15f453f30282717b8c30ec2781c1e5eae1c639d6428b6482da088011"),
    ("IxCCTests.Fold.pow1At", "c021aa3fb0fad2d488ee7dc921fafeb3e386ad39b880d4f8d62b5d393f74760668be21c85132b712f458f65c6fc833aabbd92f0d0db6e4bf479e1dd1b44e85f7"),
    ("IxCCTests.Fold.pow1Past", "d1ea2ab2b422e6c051f2cfc8b35d3f3e4421af7aa567d18b4425953c74cdddde975cd6aebd06525b1e6539643b390a99e931cca935e78fef7634915d9cd06d6f"),
    ("IxCCTests.Fold.pow2At", "b94ecc84e34e3c2f2bac5c0e5aa75b45fda350bf44018485ee2a02d2940341c2e565c68ea36dc221a25debe6fa378e7818f3710be8b4dee5b2ce8bc931d95895"),
    ("IxCCTests.Fold.pow2Past", "a624cddd29c120afbac3295e674fa7ca21f6f1e2d796419e62fb77fa482b66f07ddfe6d887ac5fca14c977c3dc00130ba851d65796f9937eeaae88721c77aa61"),
    ("IxCCTests.Fold.pow1Far", "dceb52ff3880cfb73cba4fdcd7caecbd9f55d94688158b3f0856f722fbbbd5aaef1704faeae9fdf157fccaebef37896fa477eb0b6dab0f40c876b1eda1b0ae73"),
    ("IxCCTests.Fold.shl0Past", "989ea55c779376ec2242dc9eb4e8babe24a83ee2eeab335af814052776825c1f5b9ad481c4c555e3f709a55b3e59a14c89ebac0adfa95597044e02d776547687"),
    ("IxCCTests.Fold.shl1At", "27c4a1f6b39e35db792aa0b2b3f07643284e2b09481e4a26ceb1d5b817a5e778024f4fe16e5a25b5ae1204dbec4aadd04d2d11de5af964c325ac4205de1ffebb"),
    ("IxCCTests.Fold.shl1Past", "219aa8007ea00e0c78830b3b9159b9ee01108c5d67748d8c7350dbab72c43492ccb89b2e34f20aad786357528f0db7879f52e868d5022b090dba5cb6c66499cf"),
    ("IxCCTests.Fold.shl2Past", "db3111340eac7567e06850102548edcfa92682cc5b61b92a6b63bd14b785190ef4a8580cf43a4249e2508f8f78f5860494122963b055b27de7781df5a73b01c3"),
    ("IxCCTests.Fold.mulChain32", "f44315783e83afeb8ce0788ade3779fee4d89443f0a5ec00bd261b0133ecb90688c6f567d617b75e346353303e52b92c79ca4787708aab11cb9f9be69e6af245"),
    ("IxCCTests.Fold.litIn", "6c27686e2a492463a734026d2a54d13a9930bfb7939ae29e7e569a77e80b7b9e24d8a11741ceb35b6b10d650993693b45928465222f0579316bdbff81356fc50"),
    ("IxCCTests.Fold.litOut", "5785a5d861c7773d012b6a2b679e84cc9d14de6f3b3291d94d05f9642080f51ce326be690d09e9affcc8af64541e28cff6c3f4c53c477478dd19c8d6b0badc10")
  ]),
  ("fixtures/rc/budget/anonymous.ixe", [
    ("IxCCTests.Own.Budget.fanUnder", "627117adbbd1ee9ec8ad09efb635e65b35007555e295278e34a9c9b3f788e821a0d8e55e305990e67e0876dfb6a3d2bf3eb3b6f0cdb420590a52ad7342c9adc3"),
    ("IxCCTests.Own.Budget.fanOver", "eb361b82cd2db9d877b6c8a9b45dc6ee3194eb97cf35d073083a49b5267935983e92a445a4fafed2646e7b07ca5a5fa0d1a3cb27e945bcd85aec74a9fc9a8507")
  ]),
  ("fixtures/rc/deep/anonymous.ixe", [
    ("IxCCTests.Cert.Deep.deep240", "53b146ce5a3892b94330eedb33a32d8fb24ee74c97cc4bd641cacacb95338e2ead04f4d8437055c96cc529ccc0bdca7f16eeb23dd9af1ea5070d1d89197f31e4"),
    ("IxCCTests.Cert.Deep.deep168", "ad43cc5dfd3ed301705b283e9756ee6e1e3712328f7e7456b8f36a7fd4b11733a047ffdd0be335a860f26b8bc96301e6cf4a06354a3bd3cce2809eb43f692da6")
  ]),
  ("fixtures/rc/real-source/anonymous.ixe", [
    ("IxCCTests.Own.H0.reverseList", "76f0566187a0196666afd54e67467ee542b3fc38d9be0d01e39a73b875adb798ce6ed99f7b13c1d54af246f5b3aceefcebd704e7ec9556ac853b33d536fea35d"),
    ("IxCCTests.Own.H0.reverseRepeated", "4c3f24ca75d8b4c4aa6faccf00977cb8a45f5ca0a0398af64b422fff90f4fe25b3db9635f6119ba2cdc71472529830c1108d5fc9a8b8778792df6057f6b7523a"),
    ("IxCCTests.Own.H0.sharedReverse", "80f607165cf1a3d3f8d9934617f335ea1046f638fca5153826aae78060b9fe8e1baa95a62eabe2ab80915db7536b3e47e96b0263b86ca94ae4ce9bcb03591a4f")
  ]),
  ("fixtures/ixon-v4/erased-blocks/blocks.ixe", [
    ("ErasedBlocks.mainB", "0459a5951396b0363eaf46521221d1e4b92f082e861925f23dd051fdb35a40542f351d4702869b882106ebd4d74b4f07d444c0d764150f15a1393c1fc5ff653e"),
    ("ErasedBlocks.mainM2", "ad6db960968f8410981e9c67996cd9d1c62699b90cd889ab9799a3ad2580c7a77ed0b85bc252e22b40a0c5c9651b100e16541e82ae844d5de363051bd9a0ca43"),
    ("ErasedBlocks.mainN", "e38ef2da2ae8dd59bc409460190747c9de72d50a4c4460653764d36c41f4a0ffcfa94c35d632ca3dc7e187317e68f32c8f9a8a4f3e311a349751f6117c54fb64"),
    ("ErasedBlocks.mainN1", "22fcea16afc666a3191ecafc7a4a9a381f6b19ea96875d6322ae5518fc9ded59b6287ac23ef8713bc85b3ae0a1958d7c164df23eaeb1502ca9a5b34b3b601391"),
    ("ErasedBlocks.mainR", "85f3176606cc7e3a37b9a1fbe65979c3ee9e8bbb091993327dd2209ab2d9cea4eec30a322ca0013ef145d31519cb26122e1ae94fa362df7a86dabf9c259e9e5f"),
    ("ErasedBlocks.r0", "a7b406097726d6af894a9f926d718a024e8ec3ed31d1a58b8322da9e5074dfa89d71d8e16f8a1dd9f823f7179925aca0503ff5ed8159f6790c9fb8235ee61b69"),
    ("ErasedBlocks.r1", "270c6cb89661f8efe7c8623e52dcffc2df14b1e23962cd5964978ac54f79e0c22a05b3489a9023e136fd1c4473ea918cc6b602d0226b3000b9ffc19179a547fa"),
    ("ErasedBlocks.r2", "8d62b74df727c4c54f8c7185043abd482afea656fea9ef9f2fab377b9c25884412901aec45eb1bf95f8456c8c4f8a45bfc6107705183e840b16a56b3aa3c3892")
  ]),
  ("fixtures/ixon-v4/kernel-hints/hints.ixe", [
    ("KernelHints.root", "4afc3ae971581e002d035336e8f1a5b10c1f5b7992fe2af5b0d7c3f15c1267b86d2fc6625400bf56e98723264152b7de3ad6d68e3bd68638d7dd314d28fe172e")
  ]),
  ("fixtures/ixon-v4/src-diag/diag.ixe", [
    ("SrcDiag.rootPartial", "b8ce217f134da30449c1a0f58c389b5a2ebb6830581ac2fd413619bcc67484ea6689b9abea31edd0a639612876330b7236d72b3bf54fea70bfd24413b602eb42"),
    ("SrcDiag.rootMixHash", "a6da38e5b1da37e32a5b083915fccbaeba2d99ac81e61de29c4a53dbd9a1255013f041d597129414581fdec4c8e52e34fb8943abb75dd7187501c0a692c29d12"),
    ("SrcDiag.rootFloat", "c874a3ed385d2c1b7f4c3f8a233df41ab73f7c0d2675113a2fcd117dc87c1965d17521a3de6fa10ebeec2a8a593f05611a9871df97562590cee7d8b4b1f3875a"),
    ("SrcDiag.rootClassical", "0becdbc08a5b067c5ade29b7b90d675d399a01a2b8cc4fa6240a108c90b38a32c52f23118b26efaaa7eaf334bfe8f50d5a11ab92d4a82cf704610c9ad21ce2b4"),
    ("SrcDiag.rootOpaqueId", "6f361782f0805153dc3670f202556d8b1f430b3ef4a7718f25d51613cfa4749532bef9ce1e23a26de496a59698b8f53110c29615f18a348e66e03a022010b4fe")
  ]),
  -- Synthetic negative only. The strict producer refuses this source.
  ("fixtures/ixon-v4/src-diag/sorry.ixe", [
    ("SrcDiag.rootSorry", "1e792c70dfe248a7a9ff595ea467adf5ee6845070e8519788fc8ee6a51c57b1b16d5233645d26a642c57dbdec3eb990b7694e728d714669f11e1e7f21c890a81")
  ]),
  ("fixtures/ixon-v4/src-sortpoly/sortpoly.ixe", [
    ("SortPoly.comp", "6e2bafd8f5a059ccc73670238593ff96b81114931bd30e0158bc303a1e34ef289b99edfcb15cff04b850013b74c2848cda6b8ab88861afb63f8ccfd00845fb64"),
    ("SortPoly.throughRoot", "cd0a1dccdbaa683dd99e6b502b09ea9c25cc2ca7cab21471079596474d8a88a6b7e8bb59787f216ea006c7b4b42f3f0df56a9a07b441835e32a6aba89f1c580b"),
    ("SortPoly.punitCases", "272fdfc6ca736280f383298115e34bed9e9178d6d991f3ff06bed3cab82b5105ebb6768b7ca72cd06fe70c9663cb5dc8b6ff8c6ce6ccb26298ea4ddb3d83e284"),
    ("SortPoly.punitCasesType", "b7be98c99ccff79d2fd7c3b226484eb006d7c570ce31104b0bd904d03d3f882a4e64165065cde3de59e0178b96a9ab7fd00b364676a92119322b09e5689cc00b"),
    ("SortPoly.punitRec", "10361b271a897340f53ecddbf85aa8548b76c90c1e9336510f2bb3b915c16c02bf981e65170cf32d16babf4b24ae93d306c174959db0209f0d80178be04bba41"),
    ("SortPoly.unitBoth", "d42e63d9885107981e7d90709cda094b1000841669629ba12975f1b38d4406081118a77fe8bf2cba4e4e8ac8ea49f3502ea01abb951e2ce9f37a17f16e87f5b0"),
    ("SortPoly.sigmaRoot", "e63417e5cf11941ef3a8ad96906579981086e81ccab023f0bd4b6aa077c2eebeca0396ce8854d0da7a3f4d7e97953e6b472f7f044ebb2ee9b3a44c51c3e6d541"),
    ("SortPoly.typeArg", "7275688257a978770cda54958352c36fb74ddbd7240d686671e67a81ca66a74d6579abbee961acde5a6566cf95103bdc0b27797c3d4e3d9705b37a450ef990c6")
  ]),
  ("fixtures/ixon-v4/src-words/words.ixe", [
    ("Words.u8", "0f77e764e24e5af2d23c98b95f782a1078c8c6bff4072a836e917b088690e08fc4c5b9ef9b256cf83a6939723b7f11bc9f956f62cae13cece8d7fca025f0dba5"),
    ("Words.u16", "4bd0f9287a5ebed7a9e72e43d683e3d4302cf9a4a19889947e41e90db8b72853dc60b732cf912357fbfda4beaa5a65475f3f6fa37851f0a340b0597827593a90"),
    ("Words.u32", "1d22eeae650742c9f8d71b4c894c39169cb6cb1ddd3cc823fd3dee61df8afae391e1e7d50e6496cf147518b59b0c721cce96581eb524450df2614de211e18b08"),
    ("Words.u64", "79b36f29b21e06616ddb88d11178c59af0ef8baab60913c41b63c55be7a4ff7b334a9da698d1eaad1839de4d9d9f425ca733b7dcecc14ac34e975b7a0fc7ab6a")
  ]),
  ("fixtures/stdin/xor.ixe", [
    ("entry", "ef13f5a0c837e6e2c201f9b3351f5cc7e362cc01ec581eee3f38ae16c4bf9626d9243412001230abc53c41108346a9fbb89c43442d6d1129f63836146839bb57")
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
