import IxCCAiur.IxVM.Fixtures

/-! # The two kernel drivers on the fixture stores

`IxCCAiur.IxVM.verify` reaches the kernel through one of two drivers: a claim without an
assumption tree is self-contained and runs `runCertifiedKernelTrie preOk ev ds` on the
declarations `buildDeclsFromLoaded` builds; a claim with one runs `runInterleavedWith` on the
loaded environment. This file takes every self-contained claim of `IxCCAiur.IxVM.Fixtures` that
reaches a prepared kernel input, runs both drivers on that same input (`runInterleavedWith`
with the claim's native-primitive flag, `validatorAllowsNativePrims`, and the loaded
environment, whose assumed set is empty), and prints for each:

* both verdicts and `seedsStored` under each;
* whether the final environments agree: the same keys, and at each key the same
  `ConstantInfo`; the keys only one side holds, and the keys whose declaration differs;
* whether the two `FinalEnv` flags `hasNat` agree.

Run from the repository root:

```
lake -d IxCCAiur env lean IxCCAiur/tests/KernelDrivers.lean
```
-/

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.Fixtures

namespace E1KernelDrivers

/-- The prepared kernel input of a claim, by claim kind. -/
def prepared (p : VerifyParams) : Option (Nat × PreparedKernelClaim) :=
  let s := p.index
  let d := blake3PureWords p.claim
  match s.readClaim d with
  | none => none
  | some claimBytes =>
    let hdr := parseClaimHeader claimBytes
    match hdr.kind with
    | .check => (prepareCheckStore s hdr.validator hdr.rest).map (hdr.validator, ·)
    | .checkEnv => (prepareCheckEnvStore s hdr.validator hdr.rest).map (hdr.validator, ·)
    | .eval => (prepareEvalStore s hdr.validator hdr.rest).map fun e => (hdr.validator, e.kernel)
    | _ => none

def keyStr (k : Ix.Kernel.Key .anon) : String := ((reprStr k).take 60).toString

/-- Keys present on one side only, and keys whose `ConstantInfo` differs. -/
def envDiff (a b : Ix.Kernel.Env .anon) :
    List String × List String × List String := Id.run do
  let mut onlyA := []
  let mut onlyB := []
  let mut differ := []
  for ca in a.consts do
    match b.find? ca.name with
    | none => onlyA := keyStr ca.name :: onlyA
    | some cb => if ca != cb then differ := keyStr ca.name :: differ
  for cb in b.consts do
    if (a.find? cb.name).isNone then onlyB := keyStr cb.name :: onlyB
  return (onlyA.reverse, onlyB.reverse, differ.reverse)

def compare (label : String) (p : VerifyParams) : IO Unit := do
  let shipped := runVerifyOn p
  match prepared p with
  | none => IO.println s!"| {label} | {shipped} | no kernel input (prepare none) | | | |"
  | some (_, .compositional ..) =>
    IO.println s!"| {label} | {shipped} | compositional (has assumptions): not compared | | | |"
  | some (v, .selfContained rt st seeds ds ev preOk) =>
    let a := runCertifiedKernelTrie preOk ev ds
    let b := runInterleavedWith (validatorAllowsNativePrims v) rt blake3PureWords st
    let sa := a.map fun r => seedsStored rt blake3PureWords st r.1.trie seeds
    let sb := b.map fun r => seedsStored rt blake3PureWords st r.1.trie seeds
    let envCmp := match a, b with
      | some ra, some rb =>
        let (oa, ob, df) := envDiff ra.2 rb.2
        s!"sizes {ra.2.consts.length}/{rb.2.consts.length}; onlyTrie {oa}; onlyInterleaved {ob}; differ {df}; hasNat {ra.1.hasNat}/{rb.1.hasNat}"
      | _, _ => "n/a"
    IO.println s!"| {label} | {shipped} | trie {a.isSome} seeds {sa} | interleaved {b.isSome} seeds {sb} | preOk {preOk}, decls {ds.length}, order {st.order.length} | {envCmp} |"

/-- A private definition of `IxCCAiur.IxVM.Fixtures`, by its short name, evaluated from the
environment (`_private.IxCCAiur.IxVM.Fixtures.0.IxCCAiur.IxVM.Fixtures.<name>`). -/
unsafe def priv (α : Type) (env : Lean.Environment) (n : String) : IO α := do
  let base : Lean.Name := .num (`_private ++ `IxCCAiur.IxVM.Fixtures) 0
  let nm := base ++ (`IxCCAiur.IxVM.Fixtures).str n
  match env.evalConst α {} nm with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{nm}: {e}")

unsafe def cases (env : Lean.Environment) : IO (List (String × VerifyParams)) := do
  let s (n : String) : IO (ByteList × ByteList) := priv (ByteList × ByteList) env n
  let f (n : String) : IO Frames := priv Frames env n
  let r (n : String) : IO ByteList := priv ByteList env n
  let sealedId ← s "sealedId"; let sealedSharedId ← s "sealedSharedId"
  let sealedAliasId ← s "sealedAliasId"; let sealedFalseBlk ← s "sealedFalseBlk"
  let sealedFalseProj ← s "sealedFalseProj"; let sealedRecProj ← s "sealedRecProj"
  let sealedFalseFam ← s "sealedFalseFam"; let sealedSepProj ← s "sealedSepProj"
  let sealedSepRec ← s "sealedSepRec"; let sealedForgedFalse ← s "sealedForgedFalse"
  let sealedBoxBlk ← s "sealedBoxBlk"; let sealedBoxProj ← s "sealedBoxProj"
  let sealedUnbox ← s "sealedUnbox"; let sealedPUnitCPrj ← s "sealedPUnitCPrj"
  let sealedEvalIn ← s "sealedEvalIn"; let sealedEvalOut ← s "sealedEvalOut"
  let sealedUnattachedRec ← s "sealedUnattachedRec"
  let checkEnvStore ← f "checkEnvStore"; let unownedDepStore ← f "unownedDepStore"
  let missingDepStore ← f "missingDepStore"; let punitStore ← f "punitStore"
  let treeRoot ← r "treeRoot"; let badEnvTreeRoot ← r "badEnvTreeRoot"
  let punitRoleAddr ← r "punitRoleAddr"
  return [
  ("Check id", (mkStore [sealedId]).params (checkClaim 3 emptyRoleAddr sealedId.1)),
  ("Check sharedId", (mkStore [sealedSharedId]).params (checkClaim 3 emptyRoleAddr sealedSharedId.1)),
  ("Check aliasId", (mkStore [sealedId, sealedAliasId]).params (checkClaim 3 emptyRoleAddr sealedAliasId.1)),
  ("Check False iPrj", (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]).params
      (checkClaim 3 emptyRoleAddr sealedFalseProj.1)),
  ("Check False rPrj", (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]).params
      (checkClaim 3 emptyRoleAddr sealedRecProj.1)),
  ("Check False block", (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj]).params
      (checkClaim 3 emptyRoleAddr sealedFalseBlk.1)),
  ("Check separated False rec", (mkStore [sealedFalseFam, sealedSepProj, sealedSepRec]).params
      (checkClaim 3 emptyRoleAddr sealedSepRec.1)),
  ("Check forged False (neg)", (mkStore [sealedFalseBlk, sealedFalseProj, sealedRecProj, sealedForgedFalse]).params
      (checkClaim 3 emptyRoleAddr sealedForgedFalse.1)),
  ("CheckEnv tree", checkEnvStore.params (checkEnvClaim 3 emptyRoleAddr treeRoot none)),
  ("CheckEnv unowned dep", unownedDepStore.params (checkEnvClaim 3 emptyRoleAddr badEnvTreeRoot none)),
  ("CheckEnv missing dep (neg)", missingDepStore.params (checkEnvClaim 3 emptyRoleAddr badEnvTreeRoot none)),
  ("Eval alias->id", (mkStore [sealedId, sealedAliasId]).params (evalClaim 3 emptyRoleAddr sealedAliasId.1 sealedId.1)),
  ("Eval id->alias (neg)", (mkStore [sealedId, sealedAliasId]).params (evalClaim 3 emptyRoleAddr sealedId.1 sealedAliasId.1)),
  ("Check unbox", (mkStore [sealedBoxBlk, sealedBoxProj, sealedUnbox]).params (checkClaim 3 emptyRoleAddr sealedUnbox.1)),
  ("Check box block", (mkStore [sealedBoxBlk, sealedBoxProj]).params (checkClaim 3 emptyRoleAddr sealedBoxBlk.1)),
  ("Check PUnit cPrj", punitStore.params (checkClaim 3 punitRoleAddr sealedPUnitCPrj.1)),
  ("Eval beta", (mkStore [sealedEvalIn, sealedEvalOut]).params (evalClaim 3 emptyRoleAddr sealedEvalIn.1 sealedEvalOut.1)),
  ("Eval in->in (neg)", (mkStore [sealedEvalIn, sealedEvalOut]).params (evalClaim 3 emptyRoleAddr sealedEvalIn.1 sealedEvalIn.1)),
  ("Check unattached rec (neg)", (mkStore [sealedId, sealedUnattachedRec]).params
      (checkClaim 3 emptyRoleAddr sealedUnattachedRec.1)),
  ("Check id, validator 4", (mkStore [sealedId]).params (checkClaim 4 emptyRoleAddr sealedId.1))]

end E1KernelDrivers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let cs ← unsafe E1KernelDrivers.cases env
  IO.println "| store | verify | runCertifiedKernelTrie | runInterleavedWith | input | final environments |"
  IO.println "| --- | --- | --- | --- | --- | --- |"
  for (l, p) in cs do
    E1KernelDrivers.compare l p
