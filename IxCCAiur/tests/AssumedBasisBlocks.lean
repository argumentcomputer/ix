import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify

/-! # Assumed basis blocks through the shipped IxVM-C verifier

An assumed basis block (`Eq`, `Nat`, `PUnit`, `Empty`, `False`) is accepted when its formers
and constructors are the pin's, member for member (`isCanonicalBasisMutsBlock`); its recursor is
a record of its own, pinned where it is loaded.

This file checks, for the compiled prelude blocks:
- each theorem below, as a `CheckEnv` claim owning the theorem and assuming the rest
  (`buildShardCheckEnvWitness`, recursor heads only), is accepted by `IxCCAiur.IxVM.verify`;
- every basis block the verifier loads is recognised by `isCanonicalBasisMutsBlock`;
- the same block with one constructor altered (its field count raised by one; its type replaced
  by the former's type) is refused, and a constructor added to a block without constructors is
  refused.

Run from the repository root:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/AssumedBasisBlocks.lean
```
-/

namespace AssumedBasisBlocks

theorem natRefl : ∀ n : Nat, n = n := fun _ => rfl

theorem punitRefl : (PUnit.unit : PUnit.{1}) = PUnit.unit := rfl

theorem emptyElim : Empty → False := fun e => Empty.rec (motive := fun _ => False) e

theorem falseElim : False → Nat = Nat := fun h => False.rec (fun _ => Nat = Nat) h

theorem allBasis : ((∀ n : Nat, n = n) ∧ (PUnit.unit : PUnit.{1}) = PUnit.unit) ∧
    (Empty → False) ∧ (False → Nat = Nat) :=
  ⟨⟨natRefl, punitRefl⟩, emptyElim, falseElim⟩

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify Ix.Kernel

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

/-- `ms` with the constructor at position `j` of its first former replaced by `f` of it. -/
def alterCtor (ms : List WMutConst) (j : Nat) (f : WInd → WCtor → WCtor) : List WMutConst :=
  match ms with
  | .indc ind :: rest =>
    .indc { ind with ctors := ind.ctors.mapIdx fun i c => if i == j then f ind c else c } :: rest
  | m :: rest => m :: alterCtor rest j f
  | [] => []

/-- `ms` with a copy of `c` appended to its first former's constructors. -/
def addCtor (ms : List WMutConst) (c : WCtor) : List WMutConst :=
  match ms with
  | .indc ind :: rest => .indc { ind with ctors := ind.ctors ++ [{ c with cidx := ind.ctors.length }] } :: rest
  | m :: rest => m :: addCtor rest c
  | [] => []

def kindStr : BasisKind → String
  | .eqK => "Eq" | .natK => "Nat" | .punitK => "PUnit" | .emptyK => "Empty" | .falseK => "False"
  | .quotK => "Quot"

def run (leanEnv : Lean.Environment) : IO (List String) := do
  let names := #[``natRefl, ``punitRefl, ``emptyElim, ``falseElim, ``allBasis]
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv names leanEnv
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let mut out : List String := []
  let mut ok := true
  for n in names do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon n
    let v ← match _root_.IxVM.ClaimHarness.buildShardCheckEnvWitness ixon #[a] (form := .headsOnly) with
      | .error e => pure s!"producer error: {e}"
      | .ok (_, w) =>
        let (p, d) := paramsOfWitness w
        pure (if (← IO.lazyPure fun _ => runVerify p d) == 1 then "accept" else "reject")
    if v != "accept" then ok := false
    out := out ++ [s!"CheckEnv {n} (theorem owned, rest assumed): {v}"]
  let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon ``allBasis
  let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly))
  let (p, d) := paramsOfWitness w
  let st := p.index
  let some cb := st.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0,
      d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return out ++ ["FAIL: claim not read"]
  let hdr := parseClaimHeader cb
  let some (.selfContained rt ld _ _ _ _) := prepareCheckStore st hdr.validator hdr.rest
    | return out ++ ["FAIL: the claim does not prepare as self-contained"]
  let mut seen : List String := []
  for addr in ld.order do
    let some lc := constTrieLookup ld.consts addr | continue
    let .muts ms := lc.c.info | continue
    let some (firstPos, firstInd) := findFirstIndc 0 ms | continue
    let firstKey := keyOfAddr rt (mutMemberProjAddr blake3PureWords addr firstPos (.indc firstInd))
    let some bk := basisKindOfKey? firstKey | continue
    seen := seen ++ [kindStr bk]
    let canon (ms' : List WMutConst) : Bool :=
      isCanonicalBasisMutsBlock rt blake3PureWords bk addr { lc.c with info := .muts ms' } ms'
    let genuine := canon ms
    let altered : List (String × Bool) :=
      match firstInd.ctors with
      | [] =>
        let extra : WCtor :=
          { isUnsafe := false
            lvls := firstInd.lvls
            cidx := 0
            params := firstInd.params
            fields := 0
            listedModes := false
            fieldModes := .nil
            typ := firstInd.typ }
        [("constructor added", canon (addCtor ms extra))]
      | cs =>
        let j := cs.length - 1
        [("last constructor's field count + 1", canon (alterCtor ms j fun _ c => { c with fields := c.fields + 1 })),
         ("last constructor's type := the former's", canon (alterCtor ms j fun i c => { c with typ := i.typ }))]
    let refusedAll := altered.all (!·.2)
    if !genuine || !refusedAll then ok := false
    out := out ++ [s!"{kindStr bk}: genuine block {if genuine then "accepted" else "REFUSED"}; " ++
      ", ".intercalate (altered.map fun (l, b) => s!"{l}: {if b then "ACCEPTED" else "refused"}")]
  for k in ["Eq", "Nat", "PUnit", "Empty", "False"] do
    if !seen.contains k then
      ok := false
      out := out ++ [s!"FAIL: no {k} block reached the verifier"]
  return out ++ [if ok then "all basis checks pass" else "FAIL"]

end AssumedBasisBlocks

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rows ← liftCoreM do
    let env ← getEnv
    AssumedBasisBlocks.run env
  for r in rows do logInfo r
