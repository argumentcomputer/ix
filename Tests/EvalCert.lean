import Ix.AssumptionTree
import Ix.Claim
import Ix.ClaimContext
import Ix.IxVM.ClaimHarness
import Ix.IxVM.Model
import Ix.Ixon
import Ix.Store

/-! # `evalcert-claim`: an `Eval` claim in the context an `.ixe` carries (manual driver)

`ix claim eval IN OUT` builds its claim in the default role table's context (or
the one `--binding` names) with no user axiom. An environment `ix compile`
writes for a selected closure carries a role binding of its own (the support,
certificates and table generated for that closure), so a claim about its
constants has to be stated in that binding's context, as `ix check` states its
`check` claims (`Ix.ClaimContext.ofEnv`: the binding and the user-axiom tree the
environment carries). This driver does that for an `Eval` claim:

`IX_EVC_IXE=F IX_EVC_INPUT=A IX_EVC_OUTPUT=B [IX_EVC_ASM=R] IxManualTests evalcert-claim`

reads the environment `F`, forms `Eval(A, B)` (optionally modulo the assumption
tree rooted at `R`, which must already be in the store, or with `IX_EVC_ASSUME_DEPS=1`
modulo the canonical tree of every constant the two endpoints reach but themselves,
which it persists) in `ClaimContext.ofEnv F`,
persists the claim's bytes in the content-addressed store (`~/.ix/store`) and
prints the context, the endpoints and the claim's digest, which `ix check
--claim`, `ix prove --claim` and `ix verify` take. Written for the IxCC
evaluation-certificate lane (`IxCC/IxCCTests/EvalCert/`). -/

namespace Tests.EvalCert

private def hexEnv (name : String) : IO Address := do
  let some s ← IO.getEnv name | throw <| IO.userError s!"{name} is not set"
  let some a := Address.fromString s | throw <| IO.userError s!"{name}: not a 64-digit hex address: {s}"
  return a

def run : IO UInt32 := do
  let some path ← IO.getEnv "IX_EVC_IXE" | throw <| IO.userError "IX_EVC_IXE is not set"
  let env ← match Ixon.deEnvAnon (← IO.FS.readBinFile path) with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"{path}: {e}"
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env)
  let input ← hexEnv "IX_EVC_INPUT"
  let output ← hexEnv "IX_EVC_OUTPUT"
  -- with `IX_EVC_CHECK=T`, the claim is `check(T)` (the theorem `T`, the closed equation
  -- `input = output` proved by reduction) in the same context, modulo the same assumptions:
  -- what the endpoints reach, so the constants of `T`'s own proof are checked
  let check? ← match ← IO.getEnv "IX_EVC_CHECK" with
    | some _ => some <$> hexEnv "IX_EVC_CHECK"
    | none => pure none
  for (label, a) in [("input", input), ("output", output)] ++ (check?.map ("theorem", ·)).toList do
    unless env.consts.contains a do
      IO.eprintln s!"error: the {label} {a} is not a constant of {path}"
      return 1
  let asm ← match ← IO.getEnv "IX_EVC_ASM", ← IO.getEnv "IX_EVC_ASSUME_DEPS" with
    | some _, _ => some <$> hexEnv "IX_EVC_ASM"
    | none, some _ =>
      -- every constant the two endpoints reach but the endpoints themselves
      let modeled ← IO.ofExcept (IxVM.Model.attach env)
      let leaves := (IxVM.ClaimHarness.closureFromRoots modeled #[input, output]).toArray.filter
        fun a => a != input && a != output
      if let some t := check? then
        if leaves.contains t then
          IO.eprintln s!"error: the theorem {t} is among the endpoints' dependencies"
          return 1
      let some tree := Ix.AssumptionTree.canonical leaves
        | throw <| IO.userError "the endpoints reach no dependency"
      StoreIO.toIO (Store.writeAt tree.root (Ix.AssumptionTree.ser tree))
      IO.println s!"assumed {leaves.size} dependencies"
      pure (some tree.root)
    | none, none => pure none
  let claim := match check? with
    | some t => Ix.Claim.check ctx t asm
    | none => Ix.Claim.eval ctx input output asm
  let digest ← StoreIO.toIO (Store.write (Ix.Claim.ser claim))
  IO.println s!"binding {ctx.binding}"
  IO.println s!"axioms {ctx.axioms}"
  IO.println s!"input {input}"
  IO.println s!"output {output}"
  if let some t := check? then IO.println s!"check {t}"
  IO.println s!"asm {asm}"
  IO.println s!"claim {digest}"
  return 0

/-! ## `evalcert-forge`: a false equation theorem, for the `check` claim's negative control

Lean's kernel and `ix compile` (which checks what it compiles) refuse a false theorem, so the
control is made on the compiled environment: `IX_EVC_IXE=F IX_EVC_THM=T IX_EVC_FROM=A
IX_EVC_TO=B IX_EVC_KEEP=K₁,K₂ IX_EVC_OUT=G IxManualTests evalcert-forge` rewrites the theorem `T`
and every constant of its own proof (what `T` reaches that the kept constants `Kᵢ`, the
computation's endpoints, do not) so that each reference to `A` (the literal the computation
equals) names `B` instead (the literal with one byte changed), stores the rewritten constants
under their new addresses, writes the environment to `G` and prints the rewritten theorem's
address. Its proof is unchanged; its statement is now the false equation, which a `check`
claim must refuse. -/

def forge : IO UInt32 := do
  let some path ← IO.getEnv "IX_EVC_IXE" | throw <| IO.userError "IX_EVC_IXE is not set"
  let some outPath ← IO.getEnv "IX_EVC_OUT" | throw <| IO.userError "IX_EVC_OUT is not set"
  let thm ← hexEnv "IX_EVC_THM"
  let src ← hexEnv "IX_EVC_FROM"
  let dst ← hexEnv "IX_EVC_TO"
  let some keepS ← IO.getEnv "IX_EVC_KEEP" | throw <| IO.userError "IX_EVC_KEEP is not set"
  let keep ← (keepS.splitOn ",").toArray.mapM fun s => match Address.fromString s with
    | some a => pure a
    | none => throw <| IO.userError s!"IX_EVC_KEEP: not an address: {s}"
  let env ← match Ixon.deEnv (← IO.FS.readBinFile path) with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"{path}: {e}"
  let modeled ← IO.ofExcept (IxVM.Model.attach env)
  let kept := IxVM.ClaimHarness.closureFromRoots modeled keep
  let own := (IxVM.ClaimHarness.closureFromRoots modeled #[thm]).toArray.filter (!kept.contains ·)
  IO.println s!"the theorem's own constants: {own.size}"
  -- rewrite a constant after the own constants it references (the reference graph is
  -- acyclic, so `own.size + 1` rounds settle every one)
  let mut done : Std.HashMap Address Address := {}
  let mut forged := env
  for _ in [0:own.size + 1] do
    for a in own do
      if done.contains a then continue
      let some c := env.getConst? a | throw <| IO.userError s!"{a} does not decode"
      unless c.refs.all (fun r => !own.contains r || done.contains r) do continue
      let refs := c.refs.map fun r => if r == src then dst else (done.get? r).getD r
      let c' := { c with refs }
      let a' := Address.blake3 (Ixon.serConstant c')
      forged := forged.storeConstKeepModels a' c'
      done := done.insert a a'
      IO.println s!"rewrote {a} -> {a'} ({(c.refs.filter (· == src)).size} references to {src})"
  let some thm' := done.get? thm | throw <| IO.userError "the theorem was not rewritten"
  let bytes ← IO.ofExcept (Ixon.serEnv forged)
  IO.FS.writeBinFile outPath bytes
  IO.println s!"forged {thm'}"
  return 0

/-! ## `evalcert-bytes`: the consumer's comparison of a file with a claim's literal list -/

/-- A sharing node resolved (fuel: a constant's sharing vector is acyclic). -/
private def resolve (c : Ixon.Constant) : Nat → Ixon.Expr → Ixon.Expr
  | fuel + 1, .share i => match c.sharing[i.toNat]? with
    | some e => resolve c fuel e
    | none => .share i
  | _, e => e

/-- The head and the arguments of an application spine, sharing resolved. -/
private def spine (c : Ixon.Constant) : Nat → Ixon.Expr → List Ixon.Expr → Ixon.Expr × List Ixon.Expr
  | 0, e, args => (e, args)
  | fuel + 1, e, args => match resolve c c.sharing.size.succ e with
    | .app f a => spine c fuel f (a :: args)
    | h => (h, args)

private def natOfLE (b : ByteArray) : Nat := b.data.foldr (fun byte n => n * 256 + byte.toNat) 0

/-- The literal list `[n₀, n₁, …]` (`List.cons`/`List.nil` with `Nat` literal heads)
that `e` spells in constant `c`, or why not. -/
private def literalList (env : Ixon.Env) (c : Ixon.Constant) (cons nil : Address) :
    Nat → Ixon.Expr → Except String (List Nat)
  | 0, _ => throw "list too long"
  | fuel + 1, e => do
    let (h, args) := spine c (fuel + 1) e []
    let .ref i _ := h | throw "not an application of a constant"
    let some a := c.refs[i.toNat]? | throw "reference out of range"
    if a == nil && args.length == 1 then return []
    unless a == cons && args.length == 3 do throw s!"not List.cons/List.nil (head {a})"
    let .nat j := resolve c c.sharing.size.succ args[1]! | throw "a list element is not a Nat literal"
    let some blob := c.refs[j.toNat]? >>= env.blobs.get? | throw "a Nat literal's blob is missing"
    let rest ← literalList env c cons nil fuel args[2]!
    return natOfLE blob :: rest

/-- `IX_EVC_IXE=F IX_EVC_CLAIM=D IX_EVC_LIST=A IX_EVC_FILE=X IxManualTests evalcert-bytes`:
the claim `D` (from the store) is an `Eval` claim; the constant `A` of `F` (its bytes
authenticated by their BLAKE3 address) is a definition whose value is the literal list
`[b₀, b₁, …]` of bytes, or `Except.ok` of one; and that list is exactly the bytes of the
file `X`. With `A` the claim's output, this is the comparison of the file with what the
claim says the input evaluates to; with `A` a constant the input compares its run with
(the decided form, `decide (run = .ok A) ⟶ true`), the same through the input's
statement. -/
def bytes : IO UInt32 := do
  let some path ← IO.getEnv "IX_EVC_IXE" | throw <| IO.userError "IX_EVC_IXE is not set"
  let some file ← IO.getEnv "IX_EVC_FILE" | throw <| IO.userError "IX_EVC_FILE is not set"
  let digest ← hexEnv "IX_EVC_CLAIM"
  let listAddr ← hexEnv "IX_EVC_LIST"
  let claim ← IO.ofExcept (Ix.Claim.de (← StoreIO.toIO (Store.read digest)))
  let .eval ctx input output asm := claim
    | IO.eprintln s!"error: claim {digest} is not an Eval claim"; return 1
  IO.println s!"claim {digest}: Eval input {input} output {output} binding {ctx.binding} asm {asm}"
  let env ← match Ixon.deEnv (← IO.FS.readBinFile path) with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"{path}: {e}"
  let some lazy := env.consts.get? listAddr
    | IO.eprintln s!"error: {listAddr} is not a constant of {path}"; return 1
  unless Address.blake3 lazy.rawBytes == listAddr do
    IO.eprintln s!"error: the bytes of {listAddr} do not hash to it"; return 1
  let some c := env.getConst? listAddr | IO.eprintln s!"error: {listAddr} does not decode"; return 1
  let .defn d := c.info | IO.eprintln s!"error: {listAddr} is not a definition"; return 1
  let cons ← IxVM.ClaimHarness.lookupAddr env ``List.cons
  let nil ← IxVM.ClaimHarness.lookupAddr env ``List.nil
  let ok ← IxVM.ClaimHarness.lookupAddr env ``Except.ok
  let data ← IO.FS.readBinFile file
  -- `Except.ok ε α l`, or `l` itself
  let (h, args) := spine c (c.sharing.size + 8) d.value []
  let body := match h, args with
    | .ref i _, [_, _, l] => if c.refs[i.toNat]? == some ok then l else d.value
    | _, _ => d.value
  match literalList env c cons nil (data.size + 2) body with
  | .error e => IO.eprintln s!"error: {listAddr}'s value is not a literal byte list: {e}"; return 1
  | .ok ns =>
    let same := ns.length == data.size && (ns.zip data.data.toList).all fun (n, b) => n == b.toNat
    IO.println s!"list {listAddr}: {ns.length} literals; file {file}: {data.size} bytes, blake3 {Address.blake3 data}"
    if same then
      IO.println "bytes: the file is exactly the claim's list"
      return 0
    let firstDiff := ((ns.zip data.data.toList).zipIdx.find? fun ((n, b), _) => n != b.toNat).map (·.2)
    IO.println s!"bytes: MISMATCH (first difference at {firstDiff}, lengths {ns.length} and {data.size})"
    return 1

/-- `IX_EVC_PROOF=P IX_EVC_CLAIM=D IxManualTests evalcert-tamper`: the negative control
of the verifier. The proof wrapper `P` (from the store) with its claim replaced by the
claim `D` (from the store) and its STARK bytes kept, persisted; prints the new wrapper's
address, which `ix verify` must refuse. -/
def tamper : IO UInt32 := do
  let proofAddr ← hexEnv "IX_EVC_PROOF"
  let digest ← hexEnv "IX_EVC_CLAIM"
  let wrapper ← IO.ofExcept (Ixon.Proof.de (← StoreIO.toIO (Store.read proofAddr)))
  let claim ← IO.ofExcept (Ix.Claim.de (← StoreIO.toIO (Store.read digest)))
  let forged : Ixon.Proof := { wrapper with claim }
  let addr ← StoreIO.toIO (Store.write (Ixon.Proof.ser forged))
  IO.println s!"proof {proofAddr} states {Address.blake3 (Ix.Claim.ser wrapper.claim)}"
  IO.println s!"forged {addr} states {digest} with the same STARK bytes"
  return 0

end Tests.EvalCert
