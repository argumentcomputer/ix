import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify

/-! # K at an assumed auxiliary recursor, through the shipped IxVM-C verifier

Lean's kernel gives a recursor K only when its block has exactly one inductive type after the
nested-to-mutual translation, so the auxiliary recursor `T.rec_1` of the nested block
`T : Prop | mk : Foo T → T` (major premise `Foo T`, with `Foo (α : Prop) : Prop | mk : Foo α`
K-like on its own) is not K. `Tests/Ix/Kernel/AuxRecK.lean` holds the kernel-level case.

Here the theorem `auxK`, whose `rfl` proof holds only if `T.rec_1` had K, is added to a copy of
the Lean environment without the kernel's check, and two claims the producer builds for it are
run through `IxCCAiur.IxVM.verify`: a `Check` claim, whose whole closure is owned (`Foo`, `T`
and its recursors installed by the uniform installer), and a `CheckEnv` claim owning the theorem
only, where `Foo`, `T`, its recursors and `MyAcc` reach the verifier as assumed constants (the
assumed-constant builders). The controls (`auxIota`: `T.rec_1` at the constructor `Foo.mk`;
`ctorIota`: `MyAcc.rec` at a constructor application; `Foo` with K; `n = n`) must be accepted
and `auxK` refused, on both claims.

Run from the repository root:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/AssumedAuxRecK.lean
```
-/

namespace AssumedAuxRecK

inductive Foo (α : Prop) : Prop
  | mk : Foo α

inductive T : Prop
  | mk : Foo T → T

inductive MyAcc : Nat → Prop
  | intro (n : Nat) : (∀ m, m < n → MyAcc m) → MyAcc n

axiom stAuxK :
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (h : Foo T) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) h) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- The control at `T.rec_1`: its major premise is the constructor `Foo.mk`, so iota fires
without K. -/
axiom stAuxIota :
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) Foo.mk) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- `stAuxIota` stated as a definition. Lean's `abstractNestedProofs` replaces the major premise
`T.rec_1 … Foo.mk` in a definition body by an auxiliary theorem (`stAuxIotaDef.proof_1`) applied
to the bound variables, and IxCK never unfolds a theorem, so `MyAcc.rec` is stuck on it: refused
by IxVM-C, accepted by Lean. -/
def stAuxIotaDef : Prop :=
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) Foo.mk) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

axiom stCtorIota :
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m),
    @MyAcc.rec (fun _ _ => Nat) F n (MyAcc.intro n k) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

axiom stNatRefl : ∀ n : Nat, n = n

axiom stFooK : ∀ h : Foo True, @Foo.rec True (fun _ => Nat) 0 h = 0

/-- `fun x₁ … xₙ => Eq.refl lhs` for a statement `∀ x₁ … xₙ, lhs = rhs`. -/
partial def rflProof : Lean.Expr → Option Lean.Expr
  | .forallE n t b bi => (rflProof b).map (.lam n t · bi)
  | .mdata _ e => rflProof e
  | e => match e.getAppFn, e.getAppArgs with
    | .const ``Eq us, #[T, l, _] => some (Lean.mkApp2 (.const ``Eq.refl us) T l)
    | _, _ => none

/-- The cases with the verdicts recorded for them, `(Check, CheckEnv)`, and a note. The statements
are axioms, so their types reach the theorems as written; the definition form of `auxIota` is
kept as a control whose refusal is a known difference from Lean (theorem opacity, see
`stAuxIotaDef`). With `auxIota` accepted, `auxK`'s refusal shows that `T.rec_1` has no K. A run
whose verdicts differ from the recorded ones says so. -/
def cases : List (String × Lean.Name × Lean.Name × (String × String) × String) := [
  ("control natRefl", `AssumedAuxRecK.X.natRefl, ``stNatRefl, ("accept", "accept"), ""),
  ("control Foo K", `AssumedAuxRecK.X.fooK, ``stFooK, ("accept", "accept"), ""),
  ("control ctorIota", `AssumedAuxRecK.X.ctorIota, ``stCtorIota, ("accept", "accept"), ""),
  ("control auxIota", `AssumedAuxRecK.X.auxIota, ``stAuxIota, ("accept", "accept"), ""),
  ("control auxIota (def form)", `AssumedAuxRecK.X.auxIotaDef, ``stAuxIotaDef, ("reject", "reject"),
    "refused because the major is a theorem application; Lean accepts"),
  ("auxK", `AssumedAuxRecK.X.auxK, ``stAuxK, ("reject", "reject"), "")]

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify Ix.Kernel

def clip (s : String) (n : Nat) : String := ((s.replace "\n" " ").take n).toString

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) : VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  ({ claim := ((channelEntries io 0).head?.map fun (_, v) => bytesOfGs v).getD .nil
     trees := blobCh 1, consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4, roles := blobCh 6, advice := blobCh 7 },
   w.input.toList.map (·.val.toNat))

def runVerify (p : VerifyParams) (d : List Nat) : Nat :=
  IxCCAiur.IxVM.verify p (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0)
    (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)

/-- The first stage of a `Check` claim that fails: preparing the claim, planning the
declarations, or checking the declaration at some position (with its kind). -/
def diagCheck (p : VerifyParams) (d : List Nat) : String :=
  let s := p.index
  match s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0, d.getD 5 0,
      d.getD 6 0, d.getD 7 0⟩ with
  | none => "claim not read"
  | some cb =>
    let hdr := parseClaimHeader cb
    match prepareCheckStore s hdr.validator hdr.rest with
    | none => "prepare failed"
    | some (.compositional ..) => "compositional"
    | some (.selfContained _ _ _ ds ev preOk) =>
      match planDeclsFinalFrom preOk Ix.Kernel.KeyTrie.empty Ix.Kernel.Env.empty ds with
      | none =>
        let rec planGo (i : Nat) (acc : PlanAcc) : List DeclRec → String
          | [] => "plan passes stepwise"
          | (dl, r) :: rest =>
            match planDeclCisFinal preOk acc dl r with
            | some acc' => planGo (i + 1) acc' rest
            | none =>
              match dl with
              | .indDecl block nP =>
                let shape := indShapeOkIdx acc.trie 0 block
                let pins := (basisPinHitFO block).isSome
                let params := indParamsOkFO nP block
                let parts := blockParts?FO nP block
                let run := match parts with
                  | some p₀ => match Ix.Kernel.checkBlockFO r acc.natOps acc.env block p₀ with
                    | .ok _ => "ok" | .error _ => "refuses"
                  | none => "no parts"
                s!"plan: declaration {i} of {ds.length} (inductive, {block.length} constants) fails: \
                  shape {shape}, basis pin {pins}, params {params}, parts {parts.isSome}, \
                  records {r.isSome}, checkBlockFO {run}"
              | _ => s!"plan: declaration {i} of {ds.length} fails (not inductive)"
        planGo 0 { trie := Ix.Kernel.KeyTrie.empty, env := Ix.Kernel.Env.empty, revPlanned := [] } ds
      | some planned =>
        let kind : Ix.Kernel.Declaration .anon → String
          | .indDecl .. => "inductive" | .defnDecl .. => "definition" | .thmDecl .. => "theorem"
          | _ => "other"
        let rec go (i : Nat) (st : Ix.Kernel.FinalEnv .anon × Nat × Ix.Kernel.Env .anon) :
            List DeclRec → String
          | [] => "all declarations pass"
          | (dl, r) :: rest =>
            match Ix.Kernel.checkDeclTrieFinal claimKernelFuel preOk ev st dl r with
            | .error e =>
              let ref := match Ix.Kernel.Cached.checkDecls .verified ev (ds.map (·.1)).toArray with
                | .ok _ => "IxCK fold accepts"
                | .error (e', j) => s!"IxCK fold rejects decl {j}: {clip (toString e') 160}"
              let fireStr : Ix.Kernel.RecRuleFire .anon → String
                | .inert => "inert" | .plain => "plain" | .nested l p => s!"nested({l.length},{p.length})"
              let recs := planned.filterMap fun ci => match ci with
                | .recInfo _ mI rP rules => some s!"[mI {mI} rP {rP}: \
                    {rules.map fun ru => (fireStr ru.fire, ru.k, ru.nfields, ru.ctorParams)}]"
                | _ => none
              s!"declaration {i} of {ds.length} fails: {kind dl}, records {r.isSome}: \
                {clip (toString e) 160}; {ref}; recursors {recs}"
            | .ok st' => go (i + 1) st' rest
        let final := Ix.Kernel.mkFinalTrieFrom Ix.Kernel.Env.empty planned
        if !Ix.Kernel.addedRecCtorsOkIdx final 0 [] then "added recursor constructors check fails"
        else
          let ctx0 := Ix.Kernel.mkFinalEnvWith true final 0
          go 0 (ctx0, 0, Ix.Kernel.Env.empty) ds

/-- The first stage of a `CheckEnv` claim that fails. -/
def diagShard (p : VerifyParams) (d : List Nat) : String :=
  let s := p.index
  match s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0, d.getD 5 0,
      d.getD 6 0, d.getD 7 0⟩ with
  | none => "claim not read"
  | some cb =>
    let hdr := parseClaimHeader cb
    match prepareCheckEnvStore s hdr.validator hdr.rest with
    | none =>
      let payload := hdr.rest
      let pCtx := parseClaimContext payload
      let pRoot := parseAddrWords pCtx.rest
      let pAsm := parseOptAddrWords pRoot.rest
      match loadRoleTableStore s pCtx.bindingAddr with
      | none => "prepare: role table"
      | some rt =>
        let rootRes := loadAssumptionTreeStore s pRoot.addr
        let ownedLeaves := rootRes.leaves
        let ownedList := digestWordsListToList ownedLeaves
        let asmRes : ParseATreeLoad :=
          match pAsm.hasAddr with
          | true => loadAssumptionTreeStore s pAsm.addr
          | false => { ok := true, leaves := .nil }
        let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
        let origOwnedSet := addrSetOfDigestWordsList .empty ownedLeaves
        match collectOwnedSetEnvStoreFuel s rt true asmSet origOwnedSet claimWalkFuel
            (mkOwnedSetItems true ownedList) .empty default with
        | none => s!"prepare: owned-set walk ({ownedList.length} owned, asm {pAsm.hasAddr})"
        | some (ownedSet, stPre) =>
          let stInit : LoadedEnv :=
            { (default : LoadedEnv) with
              consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor }
          match collectStoreFuel s rt pAsm.hasAddr pAsm.hasAddr asmSet ownedSet claimWalkFuel
              (mkWorkItems pAsm.hasAddr ownedList) .empty stInit with
          | none => "prepare: store walk"
          | some st1 =>
            match promoteAssumedModeledLoopStore s rt true origOwnedSet ownedList 8 asmSet ownedSet
                .empty stPre st1 with
            | none => "prepare: modeled promotion"
            | some _ => "prepare: a later step"
    | some (.selfContained ..) => "self-contained"
    | some (.compositional rt st seeds) =>
      match runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt blake3PureWords st with
      | none => "interleaved run fails"
      | some res =>
        if seedsStored rt blake3PureWords st res.1.trie seeds then "passes" else "seeds not stored"

def leanVerdict (kenv : Lean.Kernel.Environment) (d : Lean.Declaration) : IO String := do
  match kenv.addDecl {} d with
  | .ok _ => return "accept"
  | .error e => return s!"reject: {((← (e.toMessageData {}).toString).replace "\n" " ").take 140}"

def run (leanEnv : Lean.Environment) : IO (List String) := do
  let mut kenv := leanEnv.toKernelEnv
  let mut rows : Array (String × Lean.Name × String × (String × String) × String) := #[]
  for (label, thm, stmt, recorded, note) in cases do
    let ty ← match leanEnv.find? stmt with
      | some (.axiomInfo av) => pure av.type
      | some (.defnInfo dv) => pure dv.value
      | _ => throw (IO.userError s!"no statement {stmt}")
    let some pf := rflProof ty | throw (IO.userError s!"{stmt} is not an Eq telescope")
    let d : Lean.Declaration := .thmDecl { name := thm, levelParams := [], type := ty, value := pf }
    let fresh : Lean.Declaration :=
      .thmDecl { name := thm ++ `oracle, levelParams := [], type := ty, value := pf,
                 all := [thm ++ `oracle] }
    let lv ← leanVerdict kenv fresh
    kenv ← match kenv.addDeclWithoutChecking d with
      | .ok k => pure k
      | .error _ => throw (IO.userError s!"{thm} could not be added")
    rows := rows.push (label, thm, lv, recorded, note)
  let env' := Lean.Environment.ofKernelEnv kenv
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv (rows.map (·.2.1)) env'
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let mut out : List String := []
  for (label, thm, lv, recorded, note) in rows do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon thm
    let verdict ← match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly) with
      | .error e => pure s!"producer error: {e}"
      | .ok w =>
        let (p, d) := paramsOfWitness w
        let v ← IO.lazyPure fun _ => runVerify p d
        pure (if v == 1 then "accept" else s!"reject ({diagCheck p d})")
    let shard ← match _root_.IxVM.ClaimHarness.buildShardCheckEnvWitness ixon #[a] (form := .headsOnly) with
      | .error e => pure s!"producer error: {e}"
      | .ok (_, w) =>
        let (p, d) := paramsOfWitness w
        let v ← IO.lazyPure fun _ => runVerify p d
        pure (if v == 1 then "accept" else s!"reject ({diagShard p d})")
    let now := (verdict.take 6 |>.toString, shard.take 6 |>.toString)
    let cmp := if now == recorded then "as recorded" else s!"CHANGED from recorded {recorded}"
    let note := if note.isEmpty then "" else s!" [{note}]"
    out := out ++ [s!"{label}: Lean {lv.take 6}, IxVM-C Check (closure owned) {verdict}, \
      CheckEnv (theorem owned, rest assumed) {shard}; {cmp}{note}"]
  return out

end AssumedAuxRecK

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rows ← liftCoreM do
    let env ← getEnv
    AssumedAuxRecK.run env
  for r in rows do logInfo r
