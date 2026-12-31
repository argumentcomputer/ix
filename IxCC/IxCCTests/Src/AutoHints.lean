import IxCC.Src.AutoHints
import IxCC.Src.Load
import IxCCTests.Src.Support

/-! # Auto-Hints (`IxCC.Src.AutoHints`) unit, synthetic, timing, and equivalence tests

Covers:
1. `Hints.toK1Json` / `Hints.ofK1Json` canonical round-trip.
2. `AutoHints.parseRootSpec` & `AutoHints.resolveRoots` on anonymous and named `.ixe` closures
   (bare `<128-hex>`, `<NAME>=<128-hex>`, bare `<NAME>`, default `"entry"`, negative/invalid specs).
3. Synthetic competing-theorem tests: partial lemma `f 0 = 1`, reflexivity `f x = f x`,
   commutativity `g x y = g y x`, non-`Eq` theorem, real `f.eq_def`, `.share`-wrapped `eq_def`,
   and `Table.build` non-shadowing when an earlier `.eqn` proposal fails `checkEqn`.
4. Closure-wide discovery coverage, determinism, sub-millisecond/low-ms timing, and
   `Src.loadAuto` vs `Src.load` table equivalence across K1 (`bench-k1`, `k1.ixe`),
   fixed-width words (`src-words/words.ixe`), and RC (`fixtures/rc/real-source/anonymous.ixe`). -/

set_option autoImplicit false

namespace IxCCTests.Src.AutoHints

open IxCC IxCC.Src IxCC.Src.AutoHints IxCC.Ixon IxCCTests.Src
open System

/-- Read real fixtures with the same admitted role table as `Src.loadAuto`. -/
private def fixturePins (env : V3.Env) : IO Pins := do
  match KernelFront.accept env with
  | .ok accepted => return KernelFront.pinsOfTable accepted.table
  | .error e => throw (IO.userError e.render)

/-- Build a minimal §4/§5 metadata blob naming a list of `(name, addr)` pairs against
`env.consts` (for testing named `.ixe` resolution without external tools). -/
def mkNamedMetadata (env : V3.Env) (entries : List (String × Ixon.Address)) : ByteArray :=
  let constOrder : Array Ixon.Address :=
    (env.consts.toArray.map (·.1)).qsort fun a b => a.cmpBytes b == .lt
  let rankOf (a : Ixon.Address) : Option Nat :=
    constOrder.findIdx? (· == a)
  let resolved := entries.filterMap fun (nm, a) => (rankOf a).map (nm, ·)
  _root_.Ixon.runPut do
    -- §4: Names
    _root_.Ixon.putTagN 0 0 resolved.length.toUInt64
    for (nm, _) in resolved do
      let nmBytes := nm.toUTF8
      let nmAddr := Ixon.Address.blake3Pure nmBytes
      _root_.Ixon.putBytes nmAddr.hash
      _root_.Ixon.putU8 1 -- Name.str
      _root_.Ixon.putBytes (Ixon.Address.replicate 0).hash -- anon parent
      _root_.Ixon.putTagN 0 0 nmBytes.size.toUInt64
      _root_.Ixon.putBytes nmBytes
    -- §5: Named
    _root_.Ixon.putTagN 0 0 resolved.length.toUInt64
    for ((_, rank), idx) in resolved.zipIdx do
      _root_.Ixon.putTagN 0 0 idx.toUInt64
      _root_.Ixon.putTagN 0 0 rank.toUInt64
      _root_.Ixon.putTagN 0 0 0 -- hint
      _root_.Ixon.putTagN 0 0 0 -- metaLen

/-- Attach named §4/§5 metadata to raw `.ixe` bytes (replacing any trailing metadata). -/
def withNamedMetadata (bytes : ByteArray) (entries : List (String × Ixon.Address)) :
    Except String ByteArray := do
  let env ← V3.decodeAnonymousEnv bytes
  let prefixBytes := bytes.extract 0 (bytes.size - env.metadata.size)
  let metaBytes := mkNamedMetadata env entries
  pure (prefixBytes ++ metaBytes)

/-! ## 1. `Hints.toK1Json` round-trip -/

def testK1JsonRoundTrip (a : Assert) : IO Unit := do
  let a1 := Ixon.Address.blake3Pure "root1".toUTF8
  let a2 := Ixon.Address.blake3Pure "def1".toUTF8
  let a3 := Ixon.Address.blake3Pure "thm1".toUTF8
  let a4 := Ixon.Address.blake3Pure "wop1".toUTF8
  let a5 := Ixon.Address.blake3Pure "wthm1".toUTF8
  let h : Hints := {
    roots := #[(a1, some "entry")]
    proposals := #[
      { kind := .eqn, subject := a2, theorem? := some a3, name? := some "My.f" },
      { kind := .word, subject := a4, theorem? := some a5, name? := some "UInt64.add" }
    ]
  }
  let json := Hints.toK1Json h
  let text := json.compress
  match Hints.ofK1String text with
  | .error e => expect a false s!"toK1Json round-trip failed: {e}"
  | .ok h' =>
    expectEq a h'.roots.size 1 "toK1Json roots size"
    expect a (h'.roots[0]? == some (a1, some "entry")) "toK1Json root 0"
    expectEq a h'.proposals.size 2 "toK1Json proposals size"
    let hasEqn := h'.proposals.any fun p => p.kind == .eqn && p.subject == a2 && p.theorem? == some a3
    let hasWord := h'.proposals.any fun p => p.kind == .word && p.subject == a4 && p.theorem? == some a5
    expect a (hasEqn && hasWord) "toK1Json preserved eqn and word proposals"

/-! ## 2. Root spec parsing and resolution (anonymous & named `.ixe`) -/

def testRootResolution (a : Assert) : IO Unit := do
  let fibIxe := fixtures / "bench-k1/fib.ixe"
  let fibBytes ← IO.FS.readBinFile fibIxe
  let fibEnv ← IO.ofExcept (V3.decodeAnonymousEnv fibBytes)
  let fibRoots ← IO.ofExcept (resolveRoots fibEnv (← rootSpecsFor fibIxe []))
  let fibSidecar : Hints := { roots := fibRoots, proposals := AutoHints.discover fibEnv (← fixturePins fibEnv) }
  let fibEqJson := Hints.toK1Json fibSidecar
  let some (entryAddr, _) := fibSidecar.roots[0]?
    | throw (IO.userError "fib corpus entry missing entry root")
  let entryHex := toString entryAddr
  expectEq a entryHex.length 128 "full fixture address"
  expect a (!(parseRootSpec s!"entry={entryHex.take 64}").isOk)
    "a truncated fixture address must be refused"
  -- parseRootSpec positive cases
  expect a ((parseRootSpec entryHex).toOption == some (.byAddr entryAddr none)) "parseRootSpec bare 128-hex"
  expect a ((parseRootSpec s!"entry={entryHex}").toOption == some (.byAddr entryAddr (some "entry")))
    "parseRootSpec NAME=128-hex"
  expect a ((parseRootSpec "K1.fib").toOption == some (.byName "K1.fib")) "parseRootSpec bare NAME"
  -- parseRootSpec negative cases
  for bad in ["", "=deadbeef", "entry=not-valid-hex", "entry=deadbeef",
              "a=b=c", s!"0x{entryHex}"] do
    expect a (!(parseRootSpec bad).isOk) s!"parseRootSpec should reject '{bad}'"
  -- resolveRoots on anonymous fib.ixe
  match resolveRoots fibEnv [s!"entry={entryHex}"] with
  | .ok rs => expect a (rs == #[(entryAddr, some "entry")]) "resolveRoots anon NAME=hex"
  | .error e => expect a false s!"resolveRoots anon NAME=hex failed: {e}"
  match resolveRoots fibEnv [entryHex] with
  | .ok rs => expect a (rs == #[(entryAddr, none)]) "resolveRoots anon bare hex"
  | .error e => expect a false s!"resolveRoots anon bare hex failed: {e}"
  -- bare name on anonymous .ixe must fail cleanly
  match resolveRoots fibEnv ["entry"] with
  | .ok _ => expect a false "resolveRoots anon bare name should fail"
  | .error e => expect a ((e.splitOn "anonymous").length > 1) s!"expected anonymous error, got: {e}"
  -- omitted --root on anonymous .ixe without main must fail cleanly
  expect a (!(resolveRoots fibEnv []).isOk) "resolveRoots anon empty must fail"
  -- absent valid 128-hex address must fail cleanly
  let absentHex := toString (Ixon.Address.replicate 0)
  expect a (!(resolveRoots fibEnv [s!"entry={absentHex}"]).isOk) "resolveRoots absent addr must fail"
  -- duplicate export name must fail cleanly
  expect a (!(resolveRoots fibEnv [s!"entry={entryHex}", s!"entry={entryHex}"]).isOk)
    "resolveRoots duplicate name must fail"
  -- Named .ixe constructed from fib.ixe
  let namedBytes ← IO.ofExcept (withNamedMetadata fibBytes [("entry", entryAddr)])
  let namedEnv ← IO.ofExcept (V3.decodeAnonymousEnv namedBytes)
  match resolveRoots namedEnv ["entry"] with
  | .ok rs => expect a (rs == #[(entryAddr, some "entry")]) "resolveRoots named bare name"
  | .error e => expect a false s!"resolveRoots named bare name failed: {e}"
  match resolveRoots namedEnv [] with
  | .ok rs => expect a (rs == #[(entryAddr, some "entry")]) "resolveRoots named default entry"
  | .error e => expect a false s!"resolveRoots named default entry failed: {e}"
  expect a (!(resolveRoots namedEnv ["nonexistent"]).isOk) "resolveRoots named unknown must fail"
  match resolveRoots namedEnv [s!"custom={entryHex}"] with
  | .ok rs => expect a (rs == #[(entryAddr, some "custom")]) "resolveRoots named NAME=hex"
  | .error e => expect a false s!"resolveRoots named NAME=hex failed: {e}"
  -- `ix/compile-equations/2` normalization against named `.ixe` metadata
  if let some eqProp := fibSidecar.proposals.find? (·.kind == .eqn) then
    if let some thmAddr := eqProp.theorem? then
      let namedEqBytes ← IO.ofExcept (withNamedMetadata fibBytes
        [("entry", entryAddr), ("My.def", eqProp.subject), ("My.def.eq_def", thmAddr)])
      let namedEqEnv ← IO.ofExcept (V3.decodeAnonymousEnv namedEqBytes)
      let rawV2 := Lean.Json.mkObj [
        ("format", .str "ix/compile-equations/2"),
        ("equations", .arr #[Lean.Json.mkObj [
          ("definition", .str "My.def"),
          ("equation", .str "My.def.eq_def")]]),
        ("theorems", .arr #[]),
        ("failures", .arr #[])]
      match normalizeEquationsJson namedEqEnv rawV2 ["entry"] with
      | .error e => expect a false s!"normalizeEquationsJson v2 failed: {e}"
      | .ok (k1Json, converted) =>
        expect a converted "normalizeEquationsJson v2 converted flag"
        match Hints.ofK1Json k1Json with
        | .error e => expect a false s!"normalizeEquationsJson v2 -> ofK1Json failed: {e}"
        | .ok h =>
          expect a (h.roots == #[(entryAddr, some "entry")]) "normalizeEquationsJson v2 roots"
          expectEq a h.proposals.size 1 "normalizeEquationsJson v2 proposal count"
          let okProp := h.proposals.any fun p =>
            p.kind == .eqn && p.subject == eqProp.subject && p.theorem? == some thmAddr
          expect a okProp "normalizeEquationsJson v2 resolved equation addresses"
      -- Anonymous `.ixe` must fail cleanly on `ix/compile-equations/2`
      expect a (!(normalizeEquationsJson fibEnv rawV2 ["entry"]).isOk)
        "normalizeEquationsJson v2 on anonymous .ixe must fail"
      -- `ixcc/k1-equations/1` passes through unchanged (`converted = false`)
      match normalizeEquationsJson namedEqEnv fibEqJson [] with
      | .error e => expect a false s!"normalizeEquationsJson k1 passthrough failed: {e}"
      | .ok (_, converted) => expect a (!converted) "normalizeEquationsJson k1 passthrough flag"

/-! ## 3. Synthetic competing theorems, `.share` handling, and `Table.build` non-shadowing -/

private def mkConstRecord (c : V3.Constant) : Ixon.Address × ByteArray :=
  let bs := V3.constantBytes c
  (Ixon.Address.blake3Pure bs, bs)

def testSyntheticCompeting (a : Assert) : IO Unit := do
  let pins := Pins.fixed
  let eqAddr := Pinned.addrOfNat (pins.eq.getD 0)
  let natAddr := Pinned.addrOfNat (pins.nat.getD 0)
  let succAddr := Pinned.addrOfNat (pins.natSucc.getD 0)
  let natType : V3.Expr := .ref 0 #[]
  -- Safe definition `f : Nat → Nat := fun x => x`
  let fConst : V3.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0,
                    typ := .all natType natType, value := .lam natType (.var 0) }
    sharing := #[], refs := #[natAddr], univs := #[]
  }
  let (fAddr, fBytes) := mkConstRecord fConst
  -- Safe 2-arg definition `g : Nat → Nat → Nat := fun x y => x`
  let gConst : V3.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0,
                    typ := .all natType (.all natType natType),
                    value := .lam natType (.lam natType (.var 1)) }
    sharing := #[], refs := #[natAddr], univs := #[]
  }
  let (gAddr, gBytes) := mkConstRecord gConst
  -- Distinct safe non-recursive definition `h : Nat → Nat := fun x => Nat.succ x`
  let hConst : V3.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0,
                    typ := .all natType natType,
                    value := .lam natType (.app (.ref 1 #[]) (.var 0)) }
    sharing := #[], refs := #[natAddr, succAddr], univs := #[]
  }
  let (hAddr, hBytes) := mkConstRecord hConst
  -- Distinct safe mutual-pair definitions `mA` and `mB : Nat → Nat`
  let mAConst : V3.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0,
                    typ := .all natType natType,
                    value := .lam natType (.app (.ref 1 #[]) (.app (.ref 1 #[]) (.var 0))) }
    sharing := #[], refs := #[natAddr, succAddr], univs := #[]
  }
  let (mAAddr, mABytes) := mkConstRecord mAConst
  let mBConst : V3.Constant := {
    info := .defn { kind := .defn, safety := .safe, lvls := 0,
                    typ := .all natType natType,
                    value := .lam natType (.app (.ref 1 #[]) (.app (.ref 1 #[]) (.app (.ref 1 #[]) (.var 0)))) }
    sharing := #[], refs := #[natAddr, succAddr], univs := #[]
  }
  let (mBAddr, mBBytes) := mkConstRecord mBConst
  let eqApp (eqIdx natIdx : UInt64) (lhs rhs : V3.Expr) : V3.Expr :=
    .app (.app (.app (.ref eqIdx #[0]) (.ref natIdx #[])) lhs) rhs
  -- 1. Partial lemma: `f 0 = 1` (LHS arg is `.nat 0`, NOT `.var 0`) -> MUST be filtered out
  let partialThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := eqApp 1 0 (.app (.ref 2 #[]) (.nat 3)) (.nat 4),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, fAddr, Ixon.Address.replicate 1, Ixon.Address.replicate 2],
    univs := #[.succ .zero]
  }
  let (partialAddr, partialBytes) := mkConstRecord partialThm
  -- 2. Reflexivity lemma: `∀ x : Nat, f x = f x` -> MUST be filtered out
  let reflThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0)) (.app (.ref 2 #[]) (.var 0))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, fAddr], univs := #[.succ .zero]
  }
  let (reflAddr, reflBytes) := mkConstRecord reflThm
  -- 3. Commutative self-cycle lemma: `∀ x y : Nat, g x y = g y x` -> MUST be filtered out
  let swapThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (.all (.ref 0 #[])
                      (eqApp 1 0 (.app (.app (.ref 2 #[]) (.var 1)) (.var 0))
                                 (.app (.app (.ref 2 #[]) (.var 0)) (.var 1)))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, gAddr], univs := #[.succ .zero]
  }
  let (swapAddr, swapBytes) := mkConstRecord swapThm
  -- 4. Non-Eq theorem: `∀ x : Nat, Nat` -> MUST be filtered out
  let nonEqThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (.ref 0 #[]), value := .var 0 }
    sharing := #[], refs := #[natAddr], univs := #[]
  }
  let (nonEqAddr, nonEqBytes) := mkConstRecord nonEqThm
  -- 5. Competing non-recursive rewrite lemma for `f`: `∀ x : Nat, f x = x` -> MUST be filtered
  --    out by self-reference dominance once `realThm` is present.
  let competeThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0)) (.var 0)),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, fAddr], univs := #[.succ .zero]
  }
  let (competeAddr, competeBytes) := mkConstRecord competeThm
  -- 6. Non-recursive `.eq_1` lemma for `h`: `∀ x : Nat, h x = Nat.succ x` -> MUST be filtered out
  let nonRecThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0)) (.app (.ref 3 #[]) (.var 0))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, hAddr, succAddr], univs := #[.succ .zero]
  }
  let (nonRecAddr, nonRecBytes) := mkConstRecord nonRecThm
  -- 7. Real self-recursive unfolding theorem: `∀ x : Nat, f x = Nat.succ (f x)` -> MUST be discovered
  let realThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0))
                      (.app (.ref 3 #[]) (.app (.ref 2 #[]) (.var 0)))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, fAddr, succAddr], univs := #[.succ .zero]
  }
  let (realAddr, realBytes) := mkConstRecord realThm
  -- 8. Share-wrapped self-recursive unfolding theorem for `g`: `∀ x y : Nat, g x y = Nat.succ (g x y)`
  let shareThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (.share 0),
                    value := .var 0 }
    sharing := #[
      .all (.ref 0 #[]) (.share 1),
      .app (.app (.share 2) (.share 3)) (.app (.ref 3 #[]) (.share 3)),
      .app (.ref 1 #[0]) (.ref 0 #[]),
      .app (.app (.ref 2 #[]) (.share 4)) (.var 0),
      .var 1
    ]
    refs := #[natAddr, eqAddr, gAddr, succAddr], univs := #[.succ .zero]
  }
  let (shareAddr, shareBytes) := mkConstRecord shareThm
  -- 9. Mutually recursive pair: `∀ x, mA x = mB x` and `∀ x, mB x = mA x` -> BOTH MUST be discovered
  let mutAThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0)) (.app (.ref 3 #[]) (.var 0))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, mAAddr, mBAddr], univs := #[.succ .zero]
  }
  let (mutAAddr, mutABytes) := mkConstRecord mutAThm
  let mutBThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0)) (.app (.ref 3 #[]) (.var 0))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, mBAddr, mAAddr], univs := #[.succ .zero]
  }
  let (mutBAddr, mutBBytes) := mkConstRecord mutBThm
  -- 10. Unguarded root self-call rewrite: `∀ x : Nat, h x = h (Nat.succ x)` -> MUST be rejected
  -- (matches divergent rewrites like `ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract`).
  let unguardedSelfThm : V3.Constant := {
    info := .defn { kind := .thm, safety := .safe, lvls := 0,
                    typ := .all (.ref 0 #[]) (eqApp 1 0 (.app (.ref 2 #[]) (.var 0))
                      (.app (.ref 2 #[]) (.app (.ref 3 #[]) (.var 0)))),
                    value := .var 0 }
    sharing := #[], refs := #[natAddr, eqAddr, hAddr, succAddr], univs := #[.succ .zero]
  }
  let (unguardedAddr, unguardedBytes) := mkConstRecord unguardedSelfThm
  let mut consts : Src.AddrMap ByteArray := {}
  for (k, v) in [(fAddr, fBytes), (gAddr, gBytes), (hAddr, hBytes),
                 (mAAddr, mABytes), (mBAddr, mBBytes),
                 (partialAddr, partialBytes), (reflAddr, reflBytes),
                 (swapAddr, swapBytes), (nonEqAddr, nonEqBytes),
                 (competeAddr, competeBytes), (nonRecAddr, nonRecBytes),
                 (unguardedAddr, unguardedBytes),
                 (realAddr, realBytes), (shareAddr, shareBytes),
                 (mutAAddr, mutABytes), (mutBAddr, mutBBytes)] do
    consts := consts.insert k v
  let synEnv : V3.Env := { consts }
  let props := AutoHints.discover synEnv pins
  expectEq a props.size 4 "synthetic discover should emit exactly 4 proposals (real + share + mutA + mutB)"
  expect a (props.any fun p => p.kind == .eqn && p.subject == fAddr && p.theorem? == some realAddr)
    "synthetic discover must find real f.eq_def"
  expect a (props.any fun p => p.kind == .eqn && p.subject == gAddr && p.theorem? == some shareAddr)
    "synthetic discover must find share-wrapped g.eq_def"
  expect a (props.any fun p => p.kind == .eqn && p.subject == mAAddr && p.theorem? == some mutAAddr)
    "synthetic discover must find mutual mA.eq_def"
  expect a (props.any fun p => p.kind == .eqn && p.subject == mBAddr && p.theorem? == some mutBAddr)
    "synthetic discover must find mutual mB.eq_def"
  expect a (!props.any fun p => p.theorem? == some partialAddr || p.theorem? == some reflAddr ||
      p.theorem? == some swapAddr || p.theorem? == some nonEqAddr ||
      p.theorem? == some competeAddr || p.theorem? == some nonRecAddr ||
      p.theorem? == some unguardedAddr)
    "synthetic discover must filter partial, refl, swap, non-Eq, competing rewrite, non-recursive, and unguarded self-call theorems"
  -- Verify Table.build non-shadowing: a failing earlier `.eqn` proposal for a subject does not
  -- prevent a subsequent valid `.eq_def` proposal from resolving it.
  let fibLoaded ← loadBench "fib"
  let fibEqns := fibLoaded.hints.proposals.filter fun p =>
    p.kind == .eqn && (fibLoaded.program.lookup p.subject |>.bind fibLoaded.program.table.resolveOf) matches some (.eqn ..)
  let some fibProp := fibEqns[0]?
    | throw (IO.userError "fib auto-hints missing accepted .eqn proposal")
  let some badProp := fibLoaded.hints.proposals.find? fun p =>
      p.kind == .eqn && p.subject != fibProp.subject
    | throw (IO.userError "fib auto-hints missing second distinct .eqn proposal")
  let bogusFirst : Proposal := { kind := .eqn, subject := fibProp.subject, theorem? := badProp.theorem?, name? := some "bogus-first" }
  let (tab, _, st) := Table.build {} fibLoaded.program (#[bogusFirst] ++ fibLoaded.hints.proposals)
  let some fibCid := fibLoaded.program.lookup fibProp.subject
    | throw (IO.userError "fib CId lookup failed")
  expect a (tab.resolveOf fibCid matches some (.eqn ..))
    "Table.build must fall through to valid eq_def when earlier proposal for same subject fails"
  expect a (st.eqnRefused.any fun (c, _) => c == fibCid)
    "Table.build should record refusal of bogus earlier proposal"

/-! ## 4. Closure-wide coverage, timing, determinism, and `loadAuto` vs `load` parity -/

private def checkClosureDiscovery (a : Assert) (label : String) (ixe : FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile ixe
  let env ← IO.ofExcept (V3.decodeAnonymousEnv bytes)
  let pins ← fixturePins env
  let t0 ← IO.monoNanosNow
  let props ← IO.lazyPure fun _ => AutoHints.discover env pins
  let t1 ← IO.monoNanosNow
  let props2 ← IO.lazyPure fun _ => AutoHints.discover env pins
  let us := (t1 - t0) / 1000
  -- Determinism
  expect a (props.size == props2.size &&
      (props.toList.zip props2.toList).all fun (x, y) =>
        x.kind == y.kind && x.subject == y.subject && x.theorem? == y.theorem?)
    s!"{label}: AutoHints.discover must be 100% deterministic"
  let nEqn := props.foldl (fun n p => if p.kind == .eqn then n + 1 else n) 0
  let nWord := props.foldl (fun n p => if p.kind == .word then n + 1 else n) 0
  expect a (nEqn > 0 || nWord > 0) s!"{label}: AutoHints.discover should find proposals"
  pure s!"{label}: {env.consts.size} recs -> {props.size} proposals ({nEqn} eqn, {nWord} word) in {us} us"

/-- Verify `Src.loadAuto` preserves every resolved unfolding table entry (`prim`, `word`,
`eqn`, `csimp`, `case`) of `Src.load` fed the canonical `Hints.toK1Json` serialization,
matches `wordHints`, and agrees on `Src.run` evaluation when sample args are supplied. -/
private def checkLoadAutoParity (a : Assert) (label : String) (ixe : FilePath)
    (evalCase? : Option (List Nat × Nat) := none) : IO String := do
  let bytes ← IO.FS.readBinFile ixe
  let env ← IO.ofExcept (V3.decodeAnonymousEnv bytes)
  let rootSpecs ← rootSpecsFor ixe []
  let resolvedRoots ← IO.ofExcept (resolveRoots env rootSpecs)
  let eqJson := Hints.toK1Json { roots := resolvedRoots, proposals := AutoHints.discover env (← fixturePins env) }
  let loadedEq ← match load bytes eqJson with
    | .ok l => pure l
    | .error d => throw (IO.userError s!"{label} load: {d}")
  let loadedAuto ← match loadAuto bytes rootSpecs with
    | .ok l => pure l
    | .error d => throw (IO.userError s!"{label} loadAuto: {d}")
  expectEq a loadedAuto.admitted.reached.size loadedEq.admitted.reached.size
    s!"{label}: loadAuto reached count vs load"
  let renderResolve (p : Program) (c : CId) : Option String :=
    match p.table.resolveOf c with
    | some (.prim op) => some s!"prim:{op.name}"
    | some (.word w op _) => some s!"word:{op.leanName w}"
    | some (.array op _) => some s!"array:{op.leanName}"
    | some (.limb op _) => some s!"limb:{op.leanName}"
    | some (.eqn thm _) => some s!"eqn:{p.addr thm}"
    | some (.csimp g _ _) => some s!"csimp:{p.addr g}"
    | some (.case r) => some s!"case:{p.addr r}"
    | none => none
  let eqMap : Std.HashMap Ixon.Address (Option String) :=
    loadedEq.admitted.reached.foldl (init := {}) fun m c =>
      m.insert (loadedEq.program.addr c) (renderResolve loadedEq.program c)
  let mut extraEqns := 0
  for c in loadedAuto.admitted.reached do
    let addr := loadedAuto.program.addr c
    let tag := renderResolve loadedAuto.program c
    match eqMap[addr]? with
    | none => expect a false s!"{label}: reached constant {addr} missing from sidecar load"
    | some (some expected) =>
      expect a (tag == some expected)
        s!"{label}: resolve mismatch at {addr}: auto={tag}, sidecar={some expected}"
    | some none =>
      match loadedAuto.program.table.resolveOf c with
      | none => pure ()
      | some (.eqn ..) => extraEqns := extraEqns + 1
      | some _ => expect a false s!"{label}: unexpected non-eqn resolve at {addr}: auto={tag}"
  expectEq a loadedAuto.wordHints.size loadedEq.wordHints.size
    s!"{label}: wordHints count mismatch"
  if let some (args, want) := evalCase? then
    let some rAuto := loadedAuto.root? | throw (IO.userError s!"{label}: loadAuto missing root")
    let some rEq := loadedEq.root? | throw (IO.userError s!"{label}: load missing root")
    let resAuto ← runRoot loadedAuto.program 100000 rAuto args
    let resEq ← runRoot loadedEq.program 100000 rEq args
    expectEq a (natOf resAuto) (some want) s!"{label}: loadAuto Src.run {args}"
    expectEq a (natOf resEq) (some want) s!"{label}: load Src.run {args}"
  pure s!"{label}: loadAuto == load ({loadedAuto.admitted.reached.size} reached, \
    {loadedAuto.tableStats.eqnAccepted.size} eqn [+{extraEqns} extra], \
    {loadedAuto.tableStats.wordAccepted.size} word)"

/-! ## 5. Statement-named 64-bit words, project-local `LimbPins`, and mode-check ordering -/

def testStatementWordsAndLimbs (a : Assert) : IO String := do
  -- 1. Statement-named 64-bit word ops (`Table.statementWordOps`) on `statement-words.ixe`.
  let swBytes ← IO.FS.readBinFile (fixtures / "src-statement-words/statement-words.ixe")
  let swEnv ← IO.ofExcept (V3.decodeAnonymousEnv swBytes)
  let swNames ← IO.ofExcept (extractNamedMap swEnv)
  let swProps := AutoHints.discover swEnv (← fixturePins swEnv)
  let expectedSW : List (String × String × WordOp) := [
    ("StatementWords.mulHi", "StatementWords.mulHi_eqn", .mulWideHi),
    ("StatementWords.mulHiRev", "StatementWords.mulHiRev_eqn", .mulWideHi),
    ("StatementWords.addLo", "StatementWords.addLo_eqn", .addCarryLo),
    ("StatementWords.addOut", "StatementWords.addOut_eqn", .addCarryOut),
    ("StatementWords.subLo", "StatementWords.subLo_eqn", .subBorrowLo),
    ("StatementWords.subOut", "StatementWords.subOut_eqn", .subBorrowOut)
  ]
  for (s, t, _) in expectedSW do
    let some sa := swNames[s]? | throw (IO.userError s!"statement-words: missing {s}")
    let some ta := swNames[t]? | throw (IO.userError s!"statement-words: missing {t}")
    expect a (swProps.any fun p => p.kind == .word && p.subject == sa && p.theorem? == some ta)
      s!"AutoHints.discover must emit .word proposal for {s} ({t})"
  for (s, t) in [
    ("StatementWords.mulHi", "StatementWords.mulHi_eqn_swapped"),
    ("StatementWords.mulHi", "StatementWords.mulHi_comm"),
    ("StatementWords.mulHi", "StatementWords.mulHi_eqn_notation"),
    ("StatementWords.mulLo", "StatementWords.mulLo_eqn"),
    ("StatementWords.mulHi32", "StatementWords.mulHi32_eqn"),
    ("StatementWords.addLo", "StatementWords.addLo_eqn_swapped"),
    ("StatementWords.addLo", "StatementWords.addLo_eqn_notation")
  ] do
    let some sa := swNames[s]? | throw (IO.userError s!"statement-words: missing {s}")
    let some ta := swNames[t]? | throw (IO.userError s!"statement-words: missing {t}")
    expect a (!swProps.any fun p => p.kind == .word && p.subject == sa && p.theorem? == some ta)
      s!"AutoHints.discover should pre-filter near-miss word theorem {t}"
  let swLoaded ← match loadAuto swBytes ["StatementWords.entry"] with
    | .ok l => pure l
    | .error d => throw (IO.userError s!"statement-words loadAuto failed: {d}")
  for (s, t, op) in expectedSW do
    let some sa := swNames[s]? | throw (IO.userError s!"statement-words: missing {s}")
    let some ta := swNames[t]? | throw (IO.userError s!"statement-words: missing {t}")
    let some sc := swLoaded.program.lookup sa | throw (IO.userError s!"statement-words: {s} not read")
    let some tc := swLoaded.program.lookup ta | throw (IO.userError s!"statement-words: {t} not read")
    expect a (swLoaded.program.table.resolveOf sc == some (.word .w64 op tc))
      s!"loadAuto must resolve {s} to .word .w64 {op.leanName .w64}"
  -- 2. Project-local `Pinned.LimbPins` (`discoverWithLimbs`) on `natlib-ground.ixe`.
  let bnBytes ← IO.FS.readBinFile "fixtures/natlib/natlib-ground.ixe"
  let bnEnv ← IO.ofExcept (V3.decodeAnonymousEnv bnBytes)
  let bnNames ← IO.ofExcept (extractNamedMap bnEnv)
  let bnAddrNat (nm : String) : IO Nat := match bnNames[nm]? with
    | some addr => pure (Pinned.addrNat addr)
    | none => throw (IO.userError s!"natlib-ground: missing {nm}")
  let limbOps ← LimbOp.all.mapM fun op => do pure (op, ← bnAddrNat op.leanName)
  let limbPins : Pinned.LimbPins := {
    ops := limbOps
    prodType := some (← bnAddrNat "Prod")
    prodMk := some (← bnAddrNat "Prod.mk")
    natLog2 := some (← bnAddrNat "Nat.log2")
    boolToNat := some (← bnAddrNat "Bool.toNat")
    cond := some (← bnAddrNat "cond")
  }
  let bnProps := AutoHints.discoverWithLimbs bnEnv (← fixturePins bnEnv) limbPins
  for op in LimbOp.all do
    let some sa := bnNames[op.leanName]? | throw (IO.userError s!"natlib-ground: missing {op.leanName}")
    expect a (bnProps.any fun p => p.kind == .limb && p.subject == sa && p.theorem?.isSome)
      s!"discoverWithLimbs must discover .limb proposal for {op.leanName}"
  -- 3. Mode-check ordering on mode-annotated recursive fixture (`WR1.ixe`).
  let wr1Bytes ← IO.FS.readBinFile "fixtures/annotations/WR1.ixe"
  match loadAuto wr1Bytes ["entry"] with
  | .ok _ => expect a true "WR1 loadAuto mode-check with discovered eqns passed"
  | .error d => expect a false s!"WR1 loadAuto failed: {d}"
  pure "statementWordOps (6/6), discoverWithLimbs (5/5), and WR1 mode-check ordering passed"

def run (a : Assert) : IO (Array String) := do
  testK1JsonRoundTrip a
  testRootResolution a
  testSyntheticCompeting a
  let mut out := #["unit + synthetic competing-theorem + root-resolution checks passed"]
  out := out.push (← testStatementWordsAndLimbs a)
  let closures : List (String × FilePath) := [
    ("fib", fixtures / "bench-k1/fib.ixe"),
    ("sfib", fixtures / "bench-k1/sfib.ixe"),
    ("even-odd", fixtures / "bench-k1/even-odd.ixe"),
    ("gcd", fixtures / "bench-k1/gcd.ixe"),
    ("tak", fixtures / "bench-k1/tak.ixe"),
    ("ackermann", fixtures / "bench-k1/ackermann.ixe"),
    ("collatz", fixtures / "bench-k1/collatz.ixe"),
    ("prime-count", fixtures / "bench-k1/prime-count.ixe"),
    ("sum-loop", fixtures / "bench-k1/sum-loop.ixe"),
    ("k1", fixtures / "k1/k1.ixe"),
    ("src-words", fixtures / "src-words/words.ixe"),
    ("rc-real-source", "fixtures/rc/real-source/anonymous.ixe")
  ]
  for (label, ixe) in closures do
    out := out.push (← checkClosureDiscovery a label ixe)
  for (label, ixe, evalCase?) in [
    ("fib", fixtures / "bench-k1/fib.ixe", some ([10], 55)),
    ("even-odd", fixtures / "bench-k1/even-odd.ixe", none),
    ("gcd", fixtures / "bench-k1/gcd.ixe", some ([48, 18], 6)),
    ("src-words", fixtures / "src-words/words.ixe", none)
  ] do
    out := out.push (← checkLoadAutoParity a label ixe evalCase?)
  return out

def main : IO UInt32 := do
  let a ← IO.mkRef 0
  try
    let (lines, ms) ← timed (run a)
    IO.println s!"tests-src (auto-hints): {← a.get} assertions passed in {ms} ms"
    for l in lines do IO.println s!"    {l}"
    return 0
  catch e =>
    IO.eprintln s!"tests-src (auto-hints): FAILED after {← a.get} assertions: {e}"
    return 1

end IxCCTests.Src.AutoHints
