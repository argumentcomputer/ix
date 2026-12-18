import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify

/-! # K at an assumed auxiliary recursor, through the shipped IxVM-C verifier

Lean's kernel gives a recursor K only when its block has exactly one inductive type after the
nested-to-mutual translation, so the auxiliary recursor `T.rec_1` of the nested block
`T : Prop | mk : Foo T → T` (major premise `Foo T`, with `Foo (α : Prop) : Prop | mk : Foo α`
K-like on its own) is not K. `Tests/Ix/Kernel/AuxRecK.lean` holds the kernel-level case.

Here the theorem `auxK`, whose `rfl` proof holds only if `T.rec_1` had K, is added to a copy of
the Lean environment without the kernel's check, and the `Check` claim the producer builds for
it is run through `IxCCAiur.IxVM.verify`. The claim checks `auxK` only: `Foo`, `T`, its
recursors and `MyAcc` reach the verifier as assumed constants, so this exercises the
assumed-constant builders. The control `ctorIota` (`MyAcc.rec` at a constructor application)
must be accepted, `auxK` refused.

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

def stAuxK : Prop :=
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (h : Foo T) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) h) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

/-- The control at `T.rec_1`: its major premise is the constructor `Foo.mk`, so iota fires
without K. -/
def stAuxIota : Prop :=
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m) (c1 : ∀ _ : Foo T, MyAcc n → MyAcc n),
    @MyAcc.rec (fun _ _ => Nat) F n
        (@T.rec_1 (fun _ => MyAcc n) (fun _ => MyAcc n) c1 (MyAcc.intro n k) Foo.mk) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

def stCtorIota : Prop :=
  ∀ (F : (n : Nat) → (∀ m, m < n → MyAcc m) → ((m : Nat) → m < n → Nat) → Nat)
    (n : Nat) (k : ∀ m, m < n → MyAcc m),
    @MyAcc.rec (fun _ _ => Nat) F n (MyAcc.intro n k) =
      F n k (fun m hm => @MyAcc.rec (fun _ _ => Nat) F m (k m hm))

def stNatRefl : Prop := ∀ n : Nat, n = n

def stFooK : Prop := ∀ h : Foo True, @Foo.rec True (fun _ => Nat) 0 h = 0

/-- `fun x₁ … xₙ => Eq.refl lhs` for a statement `∀ x₁ … xₙ, lhs = rhs`. -/
partial def rflProof : Lean.Expr → Option Lean.Expr
  | .forallE n t b bi => (rflProof b).map (.lam n t · bi)
  | .mdata _ e => rflProof e
  | e => match e.getAppFn, e.getAppArgs with
    | .const ``Eq us, #[T, l, _] => some (Lean.mkApp2 (.const ``Eq.refl us) T l)
    | _, _ => none

def cases : List (String × Lean.Name × Lean.Name) := [
  ("control natRefl", `AssumedAuxRecK.X.natRefl, ``stNatRefl),
  ("control Foo K", `AssumedAuxRecK.X.fooK, ``stFooK),
  ("control ctorIota", `AssumedAuxRecK.X.ctorIota, ``stCtorIota),
  ("control auxIota", `AssumedAuxRecK.X.auxIota, ``stAuxIota),
  ("auxK", `AssumedAuxRecK.X.auxK, ``stAuxK)]

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify Ix.Kernel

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
            | .error _ => s!"declaration {i} of {ds.length} fails: {kind dl}, records {r.isSome}"
            | .ok st' => go (i + 1) st' rest
        let final := Ix.Kernel.mkFinalTrieFrom Ix.Kernel.Env.empty planned
        if !Ix.Kernel.addedRecCtorsOkIdx final 0 [] then "added recursor constructors check fails"
        else
          let ctx0 := Ix.Kernel.mkFinalEnvWith true final 0
          go 0 (ctx0, 0, Ix.Kernel.Env.empty) ds

def leanVerdict (kenv : Lean.Kernel.Environment) (d : Lean.Declaration) : IO String := do
  match kenv.addDecl {} d with
  | .ok _ => return "accept"
  | .error e => return s!"reject: {((← (e.toMessageData {}).toString).replace "\n" " ").take 140}"

def run (leanEnv : Lean.Environment) : IO (List String) := do
  let mut kenv := leanEnv.toKernelEnv
  let mut rows : Array (String × Lean.Name × String) := #[]
  for (label, thm, stmt) in cases do
    let some (.defnInfo dv) := leanEnv.find? stmt | throw (IO.userError s!"no statement {stmt}")
    let some pf := rflProof dv.value | throw (IO.userError s!"{stmt} is not an Eq telescope")
    let d : Lean.Declaration := .thmDecl { name := thm, levelParams := [], type := dv.value, value := pf }
    let fresh : Lean.Declaration :=
      .thmDecl { name := thm ++ `oracle, levelParams := [], type := dv.value, value := pf,
                 all := [thm ++ `oracle] }
    let lv ← leanVerdict kenv fresh
    kenv ← match kenv.addDeclWithoutChecking d with
      | .ok k => pure k
      | .error _ => throw (IO.userError s!"{thm} could not be added")
    rows := rows.push (label, thm, lv)
  let env' := Lean.Environment.ofKernelEnv kenv
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv (rows.map (·.2.1)) env'
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let mut out : List String := []
  for (label, thm, lv) in rows do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon thm
    let verdict ← match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) with
      | .error e => pure s!"producer error: {e}"
      | .ok w =>
        let (p, d) := paramsOfWitness w
        let v ← IO.lazyPure fun _ => runVerify p d
        pure (if v == 1 then "accept" else s!"reject ({diagCheck p d})")
    let shard ← match _root_.IxVM.ClaimHarness.buildShardCheckEnvWitness ixon #[a] with
      | .error e => pure s!"producer error: {e}"
      | .ok (_, w) =>
        let (p, d) := paramsOfWitness w
        let v ← IO.lazyPure fun _ => runVerify p d
        pure (if v == 1 then "accept" else "reject")
    out := out ++ [s!"{label}: Lean {lv.take 6}, IxVM-C Check (closure owned) {verdict}, \
      CheckEnv (theorem owned, rest assumed) {shard}"]
  return out

end AssumedAuxRecK

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rows ← liftCoreM do
    let env ← getEnv
    AssumedAuxRecK.run env
  for r in rows do logInfo r
