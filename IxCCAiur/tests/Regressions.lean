import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify

/-! # Projection and eta regression theorems through the shipped IxVM-C verifier

Each case is a theorem `t : stmt := rfl` (`fun x… => Eq.refl lhs`) added to a copy of the Lean
environment without the kernel's check, so that the producer can compile statements Lean's
kernel refuses. For each the file prints Lean's own verdict on the theorem
(`Lean.Kernel.Environment.addDecl` under a fresh name) and the verdict of
`IxCCAiur.IxVM.verify` on the `Check` claim the producer builds for it
(`IxVM.ClaimHarness.loadSharedIxonEnv`, `buildClaimWitness`, channels converted to
`VerifyParams` as in `ParamsOfEnv.lean`).

The statements:

* `iLone` / `iPos`: `∀ p, (match p with | ⟨a, _⟩ => a) = p.<first field>` where `p` is a
  structure that is a member of a mutual block (`Lone` with a non-recursive peer; `Pos` in a
  recursive block with `Tm`). Lean accepts `iLone` and rejects `iPos`.
* `ePos`: structure eta `∀ p : Pos, p = Pos.mk p.line p.col`. Lean rejects it.
* `projRec`: for the nested structure `S` (`n : Nat`, `xs : List S`),
  `∀ s, s.n = S.rec (fun _ => Nat) (fun _ => PUnit) (fun n _ _ => n) PUnit.unit
  (fun _ _ _ _ => PUnit.unit) s`. Lean rejects it: `S` is recursive, so a neutral `s` has no
  structure eta and the two sides are distinct neutral terms.

A final section tries to add, without checking, an inductive whose constructor nests the type
under a loose bound variable (`mk : (α : Type) → List (α × T) → T`), which Lean's kernel
refuses. If it is added, the producer compiles it, and the file reports whether its block got a
model payload and the native verdict on `Check T`.

Run from the repository root:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/Regressions.lean
```
-/

namespace E1Reg

mutual
  structure Lone where
    a : Nat
    b : Bool
  inductive Other where
    | mk : Nat → Other
end
mutual
  structure Pos where
    line : Nat
    col : Nat
  inductive Tag where
    | t : Tag
  inductive Tm where
    | var : Nat → Tm
    | at : Pos → Tm → Tm
    | tag : Tag → Tm → Tm
end

structure S where
  n : Nat
  xs : List S

def stLonei : Prop := ∀ p : Lone, (match p with | ⟨a, _⟩ => a) = p.a
def stPosi : Prop := ∀ p : Pos, (match p with | ⟨a, _⟩ => a) = p.line
def stPos : Prop := ∀ p : Pos, p = Pos.mk p.line p.col
def stProjRec : Prop := ∀ s : S, s.n =
  @S.rec.{1} (fun _ => Nat) (fun _ => PUnit.{1}) (fun n _ _ => n) PUnit.unit
    (fun _ _ _ _ => PUnit.unit) s

/-- Print `s`, and append it to the file `$E1_LOG` when that is set (`#eval` output appears
only once the command finishes). -/
def say (s : String) : IO Unit := do
  IO.println s
  if let some path ← IO.getEnv "E1_LOG" then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn s
    h.flush

/-- `fun x₁ … xₙ => Eq.refl lhs` for a statement `∀ x₁ … xₙ, lhs = rhs`
(the same construction as `Tests.Ix.IxVM.MustReject.rflProof`). -/
partial def rflProof : Lean.Expr → Option Lean.Expr
  | .forallE n t b bi => (rflProof b).map (.lam n t · bi)
  | .mdata _ e => rflProof e
  | e => match e.getAppFn, e.getAppArgs with
    | .const ``Eq us, #[T, l, _] => some (Lean.mkApp2 (.const ``Eq.refl us) T l)
    | _, _ => none

def cases : List (String × Lean.Name × Lean.Name) := [
  ("eta/control-iLone", `E1Reg.T.iLone, ``stLonei),
  ("eta/iPos", `E1Reg.T.iPos, ``stPosi),
  ("eta/ePos", `E1Reg.T.ePos, ``stPos),
  ("R11 §6 projRec", `E1Reg.T.projRec, ``stProjRec)]

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

/-- The entries of channel `ch` of `io` (as in `ParamsOfEnv.lean`). -/
def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

/-- The witness's channels as `VerifyParams`, and its digest words (as in `ParamsOfEnv.lean`). -/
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

/-- Lean's kernel verdict on `d` over `kenv`. -/
def leanVerdict (kenv : Lean.Kernel.Environment) (d : Lean.Declaration) : IO String := do
  match kenv.addDecl {} d with
  | .ok _ => return "accept"
  | .error e => return s!"reject: {((← (e.toMessageData {}).toString).replace "\n" " ").take 140}"

def run (leanEnv : Lean.Environment) : IO Unit := do
  let mut kenv := leanEnv.toKernelEnv
  let mut rows : Array (String × Lean.Name × String) := #[]
  for (label, thm, stmt) in cases do
    let some (.defnInfo dv) := leanEnv.find? stmt | throw (IO.userError s!"no statement {stmt}")
    let some pf := rflProof dv.value | throw (IO.userError s!"{stmt} is not an Eq telescope")
    let d : Lean.Declaration := .thmDecl { name := thm, levelParams := [], type := dv.value, value := pf }
    let fresh : Lean.Declaration :=
      .thmDecl { name := thm ++ `oracle, levelParams := [], type := dv.value, value := pf, all := [thm ++ `oracle] }
    let lv ← leanVerdict kenv fresh
    kenv ← match kenv.addDeclWithoutChecking d with
      | .ok k => pure k
      | .error _ => throw (IO.userError s!"{thm} could not be added")
    rows := rows.push (label, thm, lv)
  let env' := Lean.Environment.ofKernelEnv kenv
  let t0 ← IO.monoMsNow
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv (rows.map (·.2.1)) env'
  let t1 ← IO.monoMsNow
  say s!"producer: {t1 - t0} ms, consts {ixon.consts.size}, payloads {ixon.models.size}"
  let assumed := (← IO.getEnv "E1_VALIDATOR") == some "assumed"
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon assumed)
  say "| case | Lean kernel | IxVM-C native verify | ms |"
  say "| --- | --- | --- | --- |"
  for (label, thm, lv) in rows do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon thm
    match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly) with
    | .error e => say s!"| {label} | {lv} | producer error: {e} | |"
    | .ok w =>
      let (p, d) := paramsOfWitness w
      let s0 ← IO.monoMsNow
      let v ← IO.lazyPure fun _ => runVerify p d
      let s1 ← IO.monoMsNow
      say s!"| {label} | {lv} | {if v == 1 then "accept" else "reject"} | {s1 - s0} |"

/-- The inductive `T` with `mk : (α : Type) → List (α × T) → T`. -/
def looseNestedDecl : Lean.Declaration :=
  let tN : Lean.Name := `E1Reg.Loose.T
  let ty : Lean.Expr := .sort (.succ (.succ .zero))
  let listProd (α : Lean.Expr) : Lean.Expr :=
    Lean.mkApp (.const ``List [.succ .zero])
      (Lean.mkApp2 (.const ``Prod [.succ .zero, .succ .zero]) α (.const tN []))
  let mkTy : Lean.Expr :=
    .forallE `α (.sort (.succ .zero)) (.forallE `xs (listProd (.bvar 0)) (.const tN []) .default) .default
  .inductDecl [] 0 [{ name := tN, type := ty, ctors := [{ name := tN ++ `mk, type := mkTy }] }] false

def runLoose (leanEnv : Lean.Environment) : IO Unit := do
  let kenv := leanEnv.toKernelEnv
  say s!"loose-nested T, Lean kernel: {← leanVerdict kenv looseNestedDecl}"
  match kenv.addDeclWithoutChecking looseNestedDecl with
  | .error e => say s!"loose-nested T, addDeclWithoutChecking: refused: \
      {((← (e.toMessageData {}).toString).replace "\n" " ").take 200}"
  | .ok k =>
    let env' := Lean.Environment.ofKernelEnv k
    say s!"loose-nested T added without checking; T.rec present: {env'.contains `E1Reg.Loose.T.rec}"
    let t0 ← IO.monoMsNow
    let ixon ← try
        pure (some (← _root_.IxVM.ClaimHarness.loadSharedIxonEnv #[`E1Reg.Loose.T] env'))
      catch e => say s!"loose-nested T, producer: {(toString e).take 300}"; pure none
    let t1 ← IO.monoMsNow
    let some ixon := ixon | return
    say s!"loose-nested T, producer: {t1 - t0} ms, consts {ixon.consts.size}, payloads {ixon.models.size}"
    let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon `E1Reg.Loose.T
    let blk := match ixon.getConst? a with
      | some c => match c.info with
        | .iPrj p => some p.block
        | _ => none
      | none => none
    say s!"loose-nested T, modeled payload for its block: {blk.map ixon.models.contains}"
    match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly) with
    | .error e => say s!"loose-nested T, witness: producer error {e}"
    | .ok w =>
      let (p, d) := paramsOfWitness w
      let v ← IO.lazyPure fun _ => runVerify p d
      say s!"loose-nested T, Check T through native verify: {if v == 1 then "ACCEPT" else "reject"}"

end E1Reg

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  if (← IO.getEnv "E1_DRY") == some "1" then return
  E1Reg.runLoose env
  if (← IO.getEnv "E1_LOOSE_ONLY") != some "1" then
    E1Reg.run env
