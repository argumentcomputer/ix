import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Model.PartitionCoherenceBase

/-! # Assumed-constant builders against the installer, constant by constant

For a `Check` claim whose whole closure is owned, the verifier installs every inductive block
through the uniform installer (`checkBlockFO`). This file then runs the assumed-constant
builders (`buildAssumedMutsIndCis`, `buildAssumedMutsRecsCis`, `buildAssumedStandaloneRecCis`)
on the same loaded bytes, each over the installed environment without the block's own
formers, constructors, projection tables and recursors (what an assuming shard holds), and
compares every built constant with the installed one by `ConstantInfo.canonCoherent`, the
equality `CoherentAssumed` demands.

Mismatches are counted by component (former type, former caps, constructor, projection table,
recursor type, rule right-hand sides, rule bits) with one example each; a block the builder
refuses, a built constant the installer did not add, and a projection table the installer added
and the builder did not are counted too.

Then each theorem of `shardTheorems` goes through `IxCCAiur.IxVM.verify` as a `CheckEnv`
claim that owns the theorem and assumes the rest; every one must be accepted.

`DIFF_ROOTS=more` runs the second root (`everythingMore`), `DIFF_ROOTS=all` both.

Run from the repository root:

```
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/AssumedDifferential.lean
```
-/

namespace AssumedDifferential

inductive Foo (α : Prop) : Prop
  | mk : Foo α

inductive T : Prop
  | mk : Foo T → T

inductive MyAcc : Nat → Prop
  | intro (n : Nat) : (∀ m, m < n → MyAcc m) → MyAcc n

mutual
  structure Lone where
    a : Nat
    b : Bool
  inductive Other where
    | mk : Nat → Other
end

mutual
  inductive Ev : Nat → Prop
    | zero : Ev 0
    | succ : Od n → Ev (n + 1)
  inductive Od : Nat → Prop
    | succ : Ev n → Od (n + 1)
end

structure S where
  n : Nat
  xs : List S

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | node : List (Tree α) → Tree α

structure PProp (p : Prop) : Prop where
  intro :: (h : p)

structure Pt where
  x : Nat
  y : Nat

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

class inductive Nonempty' (α : Sort u) : Prop where
  | intro (val : α) : Nonempty' α

inductive W (α : Type) (β : α → Type) where
  | sup (a : α) (f : β a → W α β) : W α β

inductive Rose where
  | node : Nat → Array Rose → Rose

mutual
  inductive AExp where
    | num : Nat → AExp
    | ite : BExp → AExp → AExp → AExp
    | many : List AExp → AExp
  inductive BExp where
    | tt : BExp
    | le : AExp → AExp → BExp
end

inductive Le' : Nat → Nat → Prop where
  | refl (n : Nat) : Le' n n
  | step {n m : Nat} : Le' n m → Le' n (m + 1)

inductive Sub1 : Prop where
  | intro : Nat → Sub1

structure Pt3 extends Pt where
  z : Nat

structure Dep where
  n : Nat
  v : Vec Nat n

inductive Term' : Nat → Type where
  | var : Fin n → Term' n
  | lam : Term' (n + 1) → Term' n
  | app : Term' n → Term' n → Term' n

/-- A second root reaching more prelude blocks and further block shapes: reflexive, nested
through `Array` and `List`, mutual nested, indexed in `Prop`, a `Prop` with a `Type` field,
structures extending a structure, a field typed by an indexed family, an index that varies. -/
def everythingMore : List Type :=
  [W Nat (fun _ => Nat), Rose, AExp, BExp, Le' 0 0 → Nat, Sub1 → Nat, Pt3, Dep, Term' 0,
   PProd Nat Nat, PSum Nat Nat, PSigma (fun _ : Nat => Nat), Iff True True → Nat,
   Decidable True, Ordering, Except Nat Nat, ForInStep Nat, Nonempty Nat → Nat, Inhabited Nat,
   Char, UInt8, Int, Thunk Nat, Array Nat, String]

/-- Theorems whose `CheckEnv` claim (theorem owned, rest assumed) has the verifier build an
assumed indexed family, mutual indexed families, and assumed structures whose projection
tables the theorem uses (one in a mutual block, one nested, one a `Prop` structure). -/
theorem vecNil : (Vec.nil : Vec Nat 0) = Vec.nil := rfl
theorem evZero : Ev 0 := Ev.zero
theorem odOne : Od 1 := Od.succ Ev.zero
theorem loneA : (Lone.mk 1 true).a = 1 := rfl
theorem sN : (S.mk 1 []).n = 1 := rfl
theorem ptY : (Pt.mk 1 2).y = 2 := rfl
theorem ppropH : ∀ h : PProp True, h.h = True.intro := fun _ => rfl

def shardTheorems : List Lean.Name :=
  [``vecNil, ``evZero, ``odOne, ``loneA, ``sN, ``ptY, ``ppropH]

/-- One definition whose closure reaches every fixture block. -/
def everything : List Type :=
  [Foo True → Nat, T → Nat, MyAcc 0 → Nat, Lone, Other, Ev 0 → Nat, Od 1 → Nat, S, Tree Nat,
   PProp True → Nat, Pt, Vec Nat 0, Nonempty' Nat → Nat, Nat, List Nat, Option Nat, Prod Nat Nat,
   Sum Nat Nat, Subtype (fun n : Nat => n = n), Sigma (fun _ : Nat => Nat), PUnit, Unit,
   Bool, Fin 2, Acc Nat.lt 0 → Nat, And True True → Nat, Or True True → Nat,
   Exists (fun n : Nat => n = n) → Nat, Eq 0 0 → Nat, HEq 0 0 → Nat, Empty, PEmpty]

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify Ix.Kernel

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

def runVerify (p : VerifyParams) (d : List Nat) : Nat :=
  IxCCAiur.IxVM.verify p (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0)
    (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)

def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) : VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  ({ claim := ((channelEntries io 0).head?.map fun (_, v) => bytesOfGs v).getD .nil
     trees := blobCh 1, consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4, roles := blobCh 6, advice := blobCh 7 },
   w.input.toList.map (·.val.toNat))

/-- A mismatch tally: per component, the count and the first eight examples. -/
abbrev Tally := Std.HashMap String (Nat × String)

def Tally.add (t : Tally) (comp ex : String) : Tally :=
  match t[comp]? with
  | some (n, e) => t.insert comp (n + 1, if n < 8 then e ++ "; " ++ ex else e)
  | none => t.insert comp (1, ex)

def canonEq (a b : ConstantInfo .anon) : Bool :=
  decide (a.canonCoherent = b.canonCoherent)

def stripBits (r : RecRule .anon) : RecRule .anon :=
  { r with k := false, eta := false, fire := .inert, paramsBlind := false }

def bitsOf (r : RecRule .anon) : Bool × Bool × Bool × Nat × Nat :=
  (r.k, r.eta, r.paramsBlind, r.ctorParams, r.nfields)

def clip (n : Nat) (x : String) : String := String.ofList (x.toList.take n)

def keyStr (k : Key .anon) : String := clip 60 (reprStr k)

/-- Compare one built constant with the installed one of the same name. -/
def compareOne (env : Env .anon) (t : Tally) (ci : ConstantInfo .anon) : Tally × Bool :=
  match env.find? ci.name with
  | none => (t.add "built, not installed" (keyStr ci.name), false)
  | some cX =>
    if canonEq ci cX then (t, true) else
    let ex := keyStr ci.name
    match ci, cX with
    | .indInfo cv caps, .indInfo cv' caps' =>
      let t := if canonEq (.indInfo cv {}) (.indInfo cv' {}) then t else t.add "former type" ex
      let t := if decide (caps = caps') then t
        else t.add "former caps" s!"{ex}: built {clip 200 (reprStr caps)} / installed {clip 200 (reprStr caps')}"
      (t, false)
    | .ctorInfo .., .ctorInfo .. => (t.add "constructor" ex, false)
    | .projInfo .., .projInfo .. => (t.add "projection table" ex, false)
    | .recInfo cv mI rP rs, .recInfo cv' mI' rP' rs' =>
      let t := if canonEq (.recInfo cv mI rP []) (.recInfo cv' mI' rP' []) then t
        else t.add "recursor type" ex
      let t := if canonEq (.recInfo cv' mI' rP' (rs.map stripBits)) (.recInfo cv' mI' rP' (rs'.map stripBits))
        then t else t.add "rule right-hand sides" ex
      let t := if rs.map bitsOf == rs'.map bitsOf then t
        else t.add "rule bits (k, eta, paramsBlind, ctorParams, nfields)"
          s!"{ex}: built {rs.map bitsOf} / installed {rs'.map bitsOf}"
      let t := if rs.length == rs'.length &&
          (rs.zip rs').all (fun (a, b) => decide (a.fire = b.fire)) then t
        else t.add "rule firing mode" ex
      (t, false)
    | _, _ => (t.add "kind" ex, false)

/-- The installed environment without the constants named in `names`, as an assuming shard's
trie: every constant at counter `0`, as the interleaved run's overlays hold them (a trie from
`mkFinalTrieFrom` hides its constants from the builders' `limit = 0` lookups). -/
def trieWithout (planned : List (ConstantInfo .anon)) (names : List (Key .anon)) : FinalTrie .anon :=
  mkTrieOfEnv ⟨(planned.filter fun c => !names.contains c.name).reverse⟩

structure Stats where
  tally : Tally := {}
  blocks : Nat := 0
  refused : Nat := 0
  built : Nat := 0
  equal : Nat := 0

def Stats.compareAll (s : Stats) (env : Env .anon) (label : String)
    (cis : List (ConstantInfo .anon)) : Stats := Id.run do
  let mut s := s
  for ci in cis do
    let (t, ok) := compareOne env s.tally ci
    let t := if ok then t else t.add "  blocks with a mismatch" label
    s := { s with tally := t, built := s.built + 1, equal := s.equal + (if ok then 1 else 0) }
  -- a table the installer added for a built former and the builder did not
  for ci in cis do
    if let .indInfo cv _ := ci then
      let tn := projTableName cv.name
      if (env.find? tn).isSome && !(cis.any fun c => c.name == tn) then
        s := { s with tally := s.tally.add "projection table installed, not built" label }
  return s

/-- The verdict of `IxCCAiur.IxVM.verify` on each `shardTheorems` claim; every one must accept. -/
def runShards (leanEnv : Lean.Environment) : IO (List String) := do
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv shardTheorems.toArray leanEnv
  let mut out := []
  let mut ok := true
  for n in shardTheorems do
    let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon n
    let v ← match _root_.IxVM.ClaimHarness.buildShardCheckEnvWitness ixon #[a] (form := .headsOnly) with
      | .error e => pure s!"producer error: {e}"
      | .ok (_, w) =>
        let (p, d) := paramsOfWitness w
        pure (if (← IO.lazyPure fun _ => runVerify p d) == 1 then "accept" else "reject")
    if v != "accept" then ok := false
    out := out ++ [s!"CheckEnv {n} (theorem owned, rest assumed): {v}"]
  return out ++ [if ok then "every assuming shard accepted" else "FAIL: an assuming shard is refused"]

def run (leanEnv : Lean.Environment) (root : Lean.Name) : IO (List String) := do
  let ixon ← _root_.IxVM.ClaimHarness.loadSharedIxonEnv #[root] leanEnv
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon root
  let w ← IO.ofExcept (_root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly))
  let (p, d) := paramsOfWitness w
  let st := p.index
  let some cb := st.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0, d.getD 4 0,
      d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return ["claim not read"]
  let hdr := parseClaimHeader cb
  let some (.selfContained rt ld _ ds ev preOk) := prepareCheckStore st hdr.validator hdr.rest
    | return ["the claim is not self-contained or does not prepare"]
  let some planned := planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds
    | return ["planning fails"]
  let some (_, env) := runCertifiedKernelTrie preOk ev ds
    | return ["the installer refuses the closure"]
  let wordsOfAddr (a : Address) : DigestWords :=
    digestWordsOfByteList (byteListOfNatList (a.hash.toList.map (·.toNat)))
  let names : List (DigestWords × String) :=
    ixon.addrToName.toList.map fun (a, n) => (wordsOfAddr a, toString n)
  let nameOf (w : DigestWords) : Option String := (names.find? (·.1 == w)).map (·.2)
  let blockOf : List (DigestWords × String) := ld.order.filterMap fun a =>
    match constTrieLookup ld.consts a with
    | some lc => match lc.c.info with
      | .iPrj _ blk | .rPrj _ blk => (nameOf a).map (blk, ·)
      | _ => none
    | none => none
  let label (a : DigestWords) : String :=
    match nameOf a with
    | some n => n
    | none => match blockOf.find? (·.1 == a) with
      | some (_, n) => s!"block of {n}"
      | none => "unnamed"
  -- The keys of a block's own members (formers, constructors, projection tables, recursors),
  -- under both key derivations, which an assuming shard does not hold.
  let memberKeys (blk : DigestWords) (ms : List WMutConst) : List (Key .anon) := Id.run do
    let mut ks := []
    for (m, i) in ms.zipIdx do
      let a := mutMemberProjAddr blake3PureWords blk i m
      let k := keyOfAddr rt a
      ks := ks ++ [k, keyOfAddrWith rt ld.modelKeys a]
      if let .indc ind := m then
        ks := ks ++ [projTableName k]
        for j in [0:ind.ctors.length] do
          let ca := mutCtorProjAddr blake3PureWords blk i j
          ks := ks ++ [keyOfAddr rt ca, keyOfAddrWith rt ld.modelKeys ca]
    return ks
  let mut s : Stats := {}
  for addr in ld.order do
    let some lc := constTrieLookup ld.consts addr | continue
    match lc.c.info with
    | .muts ms =>
      if mutsHasIndc ms then
        s := { s with blocks := s.blocks + 1 }
        let recKeys := match addrDigestLookup ld.modelRecBlocks addr with
          | some rb => match constTrieLookup ld.consts rb with
            | some rlc => match rlc.c.info with
              | .muts rms => memberKeys rb rms
              | _ => []
            | none => []
          | none => []
        match buildAssumedMutsIndCis rt blake3PureWords ld addr lc.c ms
            (trieWithout planned (memberKeys addr ms ++ recKeys)) with
        | none => s := { s with refused := s.refused + 1, tally := s.tally.add "builder refuses an inductive block" (label addr) }
        | some cis => s := s.compareAll env (label addr) cis
      else if mutsAllRecr ms then
        s := { s with blocks := s.blocks + 1 }
        match buildAssumedMutsRecsCis rt blake3PureWords ld addr lc.c ms
            (trieWithout planned (memberKeys addr ms)) with
        | none => s := { s with refused := s.refused + 1, tally := s.tally.add "builder refuses a recursor block" (label addr) }
        | some cis => s := s.compareAll env (label addr) cis
    | .recr r =>
      s := { s with blocks := s.blocks + 1 }
      let rKey := keyOfAddrWith rt ld.modelKeys addr
      match buildAssumedStandaloneRecCis rt blake3PureWords ld addr lc.c r (trieWithout planned [rKey]) with
      | none => s := { s with refused := s.refused + 1, tally := s.tally.add "builder refuses a standalone recursor" (label addr) }
      | some cis => s := s.compareAll env (label addr) cis
    | _ => pure ()
  let mut out := [s!"root {root}: blocks and standalone recursors: {s.blocks}, refused by the builder: {s.refused}, \
    built constants: {s.built}, equal to the installed: {s.equal}"]
  for (comp, (n, ex)) in s.tally.toList do
    out := out ++ [s!"  {comp}: {n} (e.g. {ex})"]
  return out

end AssumedDifferential

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rows ← liftCoreM do
    let env ← getEnv
    let roots := match (← IO.getEnv "DIFF_ROOTS") with
      | some "more" => [``AssumedDifferential.everythingMore]
      | some "all" => [``AssumedDifferential.everything, ``AssumedDifferential.everythingMore]
      | _ => [``AssumedDifferential.everything]
    let mut rows : List String := []
    for r in roots do rows := rows ++ (← AssumedDifferential.run env r)
    pure (rows ++ (← AssumedDifferential.runShards env))
  for r in rows do logInfo r
