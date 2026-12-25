import Ix.Cert.ProgramBridge.ClosedLinkCerts
import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.MultiStark.IxVMKey
import Ix.Prover.KeyLean
import MultiStark.FixedIxvmKey
import Ix.Address.Pure

/-! # Pure-Lean Sharded Closed-Link Certificate Emitter (`W7` / Phase C2-B `G4`)

Emits the sharded kernel-checked `IxClosedLinks` Lean library under `.lake/closed-links/`
(gitignored, non-default Lake target) for the four tree-constant Multi-STARK packages:

* `recursion` (`verifier`, 128 circuits)
* `aggregation` (`aggregation`, 145 circuits)
* `aggregation-c` (`aggregation-c`, 154 circuits, specialized to the pinned `ixvm-c` key)
* `ixvm-a` (`ixvm-a`, 247 circuits)

For every package:
1. Builds the certified compilation plan and `lowerFullInputs`, and verifies `planOnlyCheck`,
   `fixedTablesCheck`, and `rootChecksOfB` / `rootChecksB`. For `aggregation-c`,
   `--aggregation-c-ixa` instead reads the circuit inputs from the pinned compiled package
   (`Ix.FormalKeyLean.ixaKeyInputs`, identity checked against `tools/formal-aiur.keys`); the
   interpreted fixed-IxVM-key compile is too slow to run here. Either way the verifying key's
   pure-Lean BLAKE3 digest must match `tools/formal-aiur.keys` (fail-closed).
2. Emits one independent `CircuitSemCert` Lean module per circuit (`IxClosedLinks/<Pkg>/C<ddd>.lean`),
   checking `checkCircuitSemInputFast` + `noMemsegTagFast` (or `keyCircuitMemsegWidth?` on ROM
   circuits) purely in the Lean 4 kernel (`by decide +kernel`, zero `native_decide`, zero
   `compileCircuit`/`retune` reduction). Every emitted certificate is re-checked natively first.
3. Emits grouped assembly modules (`G<gg>.lean`, default 32 circuits/group), package metadata
   (`Meta.lean`), package closed-link assembly (`Assemble.lean` proving `ClosedKeyLinkCert`,
   C2-A `NatBlake3Cert` + `KeyStructuralCert` plug-in hooks, and closed `ProgramLink`/`IxVMLink`
   with an elaboration-time `Lean.collectAxioms` guard strictly `⊆ [propext, Classical.choice,
   Quot.sound]`), and umbrella `IxClosedLinks.lean` covering every assembled package.

Zero Python, zero external tools, fail-closed on every check. -/

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Aiur Aiur.MultiStarkSpec
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.ProgramBridge
open Ix.Cert.ProgramBridge.CircuitCert
open Ix.Cert.ProgramBridge.ClosedLinks

namespace EmitClosedLinkCerts

/-! ## Formatting Helpers -/

private def padNat (width n : Nat) : String :=
  let s := toString n
  if s.length < width then String.ofList (List.replicate (width - s.length) '0') ++ s else s

private def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length == 1 then "0" ++ s else s

private def hexBytes (bs : ByteArray) : String :=
  String.join (bs.toList.map hexByte)

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexBytes (s : String) : Except String ByteArray := do
  let cs := s.toList
  unless cs.length % 2 == 0 do
    throw s!"odd-length hex string: {s}"
  let rec go : List Char → Array UInt8 → Except String ByteArray
    | [], acc => .ok ⟨acc⟩
    | c1 :: c2 :: rest, acc => do
      let some hi := hexDigitVal? c1 | throw s!"invalid hex char '{c1}'"
      let some lo := hexDigitVal? c2 | throw s!"invalid hex char '{c2}'"
      go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | [_], _ => throw "odd-length hex string"
  go cs #[]

private def fmtU32Hex (w : UInt32) : String :=
  s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}"

private def fmtDigest (d : Digest) : String :=
  s!"Digest.mk {fmtU32Hex d.w0} {fmtU32Hex d.w1} {fmtU32Hex d.w2} {fmtU32Hex d.w3} " ++
    s!"{fmtU32Hex d.w4} {fmtU32Hex d.w5} {fmtU32Hex d.w6} {fmtU32Hex d.w7}"

private def fmtByteArray (bs : ByteArray) : String :=
  let parts := bs.toList.map fun b => s!"0x{hexByte b}"
  s!"ByteArray.mk #[{", ".intercalate parts}]"

private def fmtNode : Node Goldilocks → String
  | .const g => s!"nc {g.toNat}"
  | .var col =>
    match col.source, col.next with
    | .main, false => s!"vm {col.index}"
    | .main, true => s!"vn {col.index}"
    | .preprocessed, false => s!"vp {col.index}"
    | .preprocessed, true => s!"vpn {col.index}"
    | .stage2, false => s!"vs {col.index}"
    | .stage2, true => s!"vsn {col.index}"
  | .pub i => s!"np {i}"
  | .isFirstRow => "nfr"
  | .isLastRow => "nlr"
  | .isTransition => "ntr"
  | .add a b => s!"na {a} {b}"
  | .sub a b => s!"ns {a} {b}"
  | .mul a b => s!"nm {a} {b}"
  | .neg a => s!"nn {a}"

private def fmtKeyLookup (lk : Cryptix.CertiFRI.Stark.Lookup) : String :=
  let args := ", ".intercalate (lk.args.toList.map toString)
  s!"klk {lk.multiplicity} #[{args}]"

private def fmtAirExpr : AirExpr Fp → String
  | .const c => s!"(ec {c.val})"
  | .main col => s!"(em {col})"
  | .mainNext col => s!"(en {col})"
  | .preprocessed col => s!"(ep {col})"
  | .isFirstRow => "efr"
  | .isLastRow => "elr"
  | .isTransition => "etr"
  | .add a b => s!"(ea {fmtAirExpr a} {fmtAirExpr b})"
  | .sub a b => s!"(es {fmtAirExpr a} {fmtAirExpr b})"
  | .mul a b => s!"(eu {fmtAirExpr a} {fmtAirExpr b})"
  | .neg a => s!"(eg {fmtAirExpr a})"

private def fmtAirLookup (l : AirLookup Fp) : String :=
  let args := ", ".intercalate (l.args.map fmtAirExpr)
  s!"ilk {fmtAirExpr l.multiplicity} [{args}]"

private def fmtExprHint : ExprHint → String
  | .leaf => "hl"
  | .add l r comm => s!"(ha {fmtExprHint l} {fmtExprHint r} {comm})"
  | .addConst za zb cx cy l r => s!"(hac {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .addZeroL za l r => s!"(hazl {za} {fmtExprHint l} {fmtExprHint r})"
  | .addZeroR zb l r => s!"(hazr {zb} {fmtExprHint l} {fmtExprHint r})"
  | .sub l r => s!"(hs {fmtExprHint l} {fmtExprHint r})"
  | .subConst za zb cx cy l r => s!"(hsc {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .subSame id l r => s!"(hss {id} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroR zb l r => s!"(hszr {zb} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroL za l r => s!"(hszl {za} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroLCancel za ib l r => s!"(hszc {za} {ib} {fmtExprHint l} {fmtExprHint r})"
  | .mul l r comm => s!"(hm {fmtExprHint l} {fmtExprHint r} {comm})"
  | .mulConst za zb cx cy l r => s!"(hmc {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .mulZeroL za l => s!"(hmzl {za} {fmtExprHint l})"
  | .mulZeroR zb r => s!"(hmzr {zb} {fmtExprHint r})"
  | .mulOneL za l r => s!"(hmol {za} {fmtExprHint l} {fmtExprHint r})"
  | .mulOneR zb l r => s!"(hmor {zb} {fmtExprHint l} {fmtExprHint r})"
  | .neg a => s!"(hn {fmtExprHint a})"
  | .negConst za cx a => s!"(hnc {za} {cx.val} {fmtExprHint a})"
  | .negCancel ia a => s!"(hnx {ia} {fmtExprHint a})"

private def fmtConstraintCert : ConstraintCert → String
  | .constZero z h => s!"cz {z} {fmtExprHint h}"
  | .zeroIdx idx h => s!"zi {idx} {fmtExprHint h}"
  | .trivialZero => "tz"

private def fmtLookupSemCert (p : Nat × LookupCert) : String :=
  let args := ", ".intercalate (p.2.args.map fmtExprHint)
  s!"lc {p.1} {fmtExprHint p.2.mult} [{args}]"

private def fmtChunkedArray (indent : String) (items : List String) (perLine : Nat := 6) : String :=
  if items.isEmpty then "#[]"
  else
    let rec go : Nat → List String → List String → List String
      | 0, _, acc => acc.reverse
      | _, [], acc => acc.reverse
      | fuel + 1, xs, acc =>
        let chunk := xs.take perLine
        go fuel (xs.drop perLine) ((indent ++ ", ".intercalate chunk) :: acc)
    "#[\n" ++ ",\n".intercalate (go items.length items []) ++ "\n]"

private def fmtChunkedList (indent : String) (items : List String) (perLine : Nat := 1) : String :=
  if items.isEmpty then "[]"
  else
    let rec go : Nat → List String → List String → List String
      | 0, _, acc => acc.reverse
      | _, [], acc => acc.reverse
      | fuel + 1, xs, acc =>
        let chunk := xs.take perLine
        go fuel (xs.drop perLine) ((indent ++ ", ".intercalate chunk) :: acc)
    "[\n" ++ ",\n".intercalate (go items.length items []) ++ "\n]"

/-! ### Hash-Consed & Depth-Bounded DAG Pool for Deep Circuit Shards -/

private def airExprDepth : AirExpr Fp → Nat
  | .const _ | .main _ | .mainNext _ | .preprocessed _
  | .isFirstRow | .isLastRow | .isTransition => 0
  | .add a b | .sub a b | .mul a b => max (airExprDepth a) (airExprDepth b) + 1
  | .neg a => airExprDepth a + 1

private def exprHintDepth : ExprHint → Nat
  | .leaf => 0
  | .add l r _ | .addConst _ _ _ _ l r | .addZeroL _ l r | .addZeroR _ l r
  | .sub l r | .subConst _ _ _ _ l r | .subSame _ l r | .subZeroR _ l r
  | .subZeroL _ l r | .subZeroLCancel _ _ l r
  | .mul l r _ | .mulConst _ _ _ _ l r | .mulOneL _ l r | .mulOneR _ l r =>
    max (exprHintDepth l) (exprHintDepth r) + 1
  | .mulZeroL _ a | .mulZeroR _ a | .neg a | .negConst _ _ a | .negCancel _ a =>
    exprHintDepth a + 1

private inductive DagNode where
  | leaf (s : String)
  | unary (head : String) (a : Nat)
  | binary (head : String) (a b : Nat) (tail : String := "")
  deriving Inhabited

private structure DagPool where
  keyToId : Std.HashMap String Nat := {}
  nodes : Array DagNode := #[]
  inDeg : Array Nat := #[]

private def DagPool.internLeaf (p : DagPool) (key s : String) : Nat × DagPool :=
  match p.keyToId[key]? with
  | some id => (id, p)
  | none =>
    let id := p.nodes.size
    (id, { keyToId := p.keyToId.insert key id, nodes := p.nodes.push (.leaf s), inDeg := p.inDeg.push 0 })

private def DagPool.internUnary (p : DagPool) (head : String) (a : Nat) : Nat × DagPool :=
  let key := s!"u:{head}:{a}"
  match p.keyToId[key]? with
  | some id => (id, p)
  | none =>
    let id := p.nodes.size
    let inDeg := (p.inDeg.set! a (p.inDeg[a]! + 1)).push 0
    (id, { keyToId := p.keyToId.insert key id, nodes := p.nodes.push (.unary head a), inDeg })

private def DagPool.internBinary (p : DagPool) (head : String) (a b : Nat) (tail : String := "") :
    Nat × DagPool :=
  let key := s!"b:{head}:{a}:{b}:{tail}"
  match p.keyToId[key]? with
  | some id => (id, p)
  | none =>
    let id := p.nodes.size
    let inDeg := p.inDeg.set! a (p.inDeg[a]! + 1)
    let inDeg := inDeg.set! b (inDeg[b]! + 1)
    let inDeg := inDeg.push 0
    (id, { keyToId := p.keyToId.insert key id, nodes := p.nodes.push (.binary head a b tail), inDeg })

private def DagPool.addRoot (p : DagPool) (id : Nat) : DagPool :=
  { p with inDeg := p.inDeg.set! id (p.inDeg[id]! + 1) }

private def DagPool.render (p : DagPool) (pfx tyName : String) (maxDepth : Nat := 12) :
    Array String × Array String := Id.run do
  let mut defs : Array String := #[]
  let mut refs : Array (String × Nat) := Array.mkEmpty p.nodes.size
  for i in [:p.nodes.size] do
    match p.nodes[i]! with
    | .leaf s => refs := refs.push (s, 0)
    | .unary head a =>
      let (sa, da) := refs[a]!
      let d := da + 1
      if p.inDeg[i]! ≥ 2 || d ≥ maxDepth then
        let name := s!"{pfx}{defs.size}"
        defs := defs.push s!"private noncomputable def {name} : {tyName} := {head} {sa}"
        refs := refs.push (name, 0)
      else
        refs := refs.push (s!"({head} {sa})", d)
    | .binary head a b tail =>
      let (sa, da) := refs[a]!
      let (sb, db) := refs[b]!
      let d := max da db + 1
      if p.inDeg[i]! ≥ 2 || d ≥ maxDepth then
        let name := s!"{pfx}{defs.size}"
        defs := defs.push s!"private noncomputable def {name} : {tyName} := {head} {sa} {sb}{tail}"
        refs := refs.push (name, 0)
      else
        refs := refs.push (s!"({head} {sa} {sb}{tail})", d)
  return (defs, refs.map Prod.fst)

private def internAirExpr (e : AirExpr Fp) (p : DagPool) : Nat × DagPool :=
  match e with
  | .const c => p.internLeaf s!"c:{c.val}" s!"(ec {c.val})"
  | .main col => p.internLeaf s!"m:{col}" s!"(em {col})"
  | .mainNext col => p.internLeaf s!"n:{col}" s!"(en {col})"
  | .preprocessed col => p.internLeaf s!"p:{col}" s!"(ep {col})"
  | .isFirstRow => p.internLeaf "fr" "efr"
  | .isLastRow => p.internLeaf "lr" "elr"
  | .isTransition => p.internLeaf "tr" "etr"
  | .add a b =>
    let (ia, p) := internAirExpr a p
    let (ib, p) := internAirExpr b p
    p.internBinary "ea" ia ib
  | .sub a b =>
    let (ia, p) := internAirExpr a p
    let (ib, p) := internAirExpr b p
    p.internBinary "es" ia ib
  | .mul a b =>
    let (ia, p) := internAirExpr a p
    let (ib, p) := internAirExpr b p
    p.internBinary "eu" ia ib
  | .neg a =>
    let (ia, p) := internAirExpr a p
    p.internUnary "eg" ia

private def internExprHint (h : ExprHint) (p : DagPool) : Nat × DagPool :=
  match h with
  | .leaf => p.internLeaf "l" "hl"
  | .add l r comm =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary "ha" il ir s!" {comm}"
  | .addConst za zb cx cy l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hac {za} {zb} {cx.val} {cy.val}" il ir
  | .addZeroL za l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hazl {za}" il ir
  | .addZeroR zb l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hazr {zb}" il ir
  | .sub l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary "hs" il ir
  | .subConst za zb cx cy l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hsc {za} {zb} {cx.val} {cy.val}" il ir
  | .subSame id l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hss {id}" il ir
  | .subZeroR zb l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hszr {zb}" il ir
  | .subZeroL za l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hszl {za}" il ir
  | .subZeroLCancel za ib l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hszc {za} {ib}" il ir
  | .mul l r comm =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary "hm" il ir s!" {comm}"
  | .mulConst za zb cx cy l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hmc {za} {zb} {cx.val} {cy.val}" il ir
  | .mulZeroL za l =>
    let (il, p) := internExprHint l p
    p.internUnary s!"hmzl {za}" il
  | .mulZeroR zb r =>
    let (ir, p) := internExprHint r p
    p.internUnary s!"hmzr {zb}" ir
  | .mulOneL za l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hmol {za}" il ir
  | .mulOneR zb l r =>
    let (il, p) := internExprHint l p
    let (ir, p) := internExprHint r p
    p.internBinary s!"hmor {zb}" il ir
  | .neg a =>
    let (ia, p) := internExprHint a p
    p.internUnary "hn" ia
  | .negConst za cx a =>
    let (ia, p) := internExprHint a p
    p.internUnary s!"hnc {za} {cx.val}" ia
  | .negCancel ia a =>
    let (iA, p) := internExprHint a p
    p.internUnary s!"hnx {ia}" iA

private def formatInpAndCert (inp : CircuitInput Fp) (cert : CircuitSemCert) :
    String × String × String × String × String := Id.run do
  let mut maxD := 0
  for e in inp.constraints do
    maxD := max maxD (airExprDepth e)
  for l in inp.lookups do
    maxD := max maxD (airExprDepth l.multiplicity)
    for a in l.args do
      maxD := max maxD (airExprDepth a)
  for cc in cert.constraints do
    match cc with
    | .constZero _ h | .zeroIdx _ h => maxD := max maxD (exprHintDepth h)
    | .trivialZero => pure ()
  for (_, lc) in cert.lookups do
    maxD := max maxD (exprHintDepth lc.mult)
    for a in lc.args do
      maxD := max maxD (exprHintDepth a)
  if maxD ≤ 32 then
    return (
      "",
      fmtChunkedList "    " (inp.constraints.map fmtAirExpr) 1,
      fmtChunkedList "    " (inp.lookups.map fmtAirLookup) 1,
      fmtChunkedList "    " (cert.constraints.map fmtConstraintCert) 1,
      fmtChunkedList "    " (cert.lookups.map fmtLookupSemCert) 1
    )
  let mut ep : DagPool := {}
  let mut consIds : Array Nat := Array.mkEmpty inp.constraints.length
  for e in inp.constraints do
    let (id, p) := internAirExpr e ep
    ep := p.addRoot id
    consIds := consIds.push id
  let mut lkIds : Array (Nat × List Nat) := Array.mkEmpty inp.lookups.length
  for l in inp.lookups do
    let (mid, p) := internAirExpr l.multiplicity ep
    ep := p.addRoot mid
    let mut aids : Array Nat := Array.mkEmpty l.args.length
    for a in l.args do
      let (aid, p') := internAirExpr a ep
      ep := p'.addRoot aid
      aids := aids.push aid
    lkIds := lkIds.push (mid, aids.toList)
  let (eDefs, eRefs) := ep.render "_e" "AirExpr Fp"
  let mut hp : DagPool := {}
  let mut cConsEntries : Array (Option (Bool × Nat × Nat)) := Array.mkEmpty cert.constraints.length
  for cc in cert.constraints do
    match cc with
    | .constZero z h =>
      let (id, p) := internExprHint h hp
      hp := p.addRoot id
      cConsEntries := cConsEntries.push (some (false, z, id))
    | .zeroIdx idx h =>
      let (id, p) := internExprHint h hp
      hp := p.addRoot id
      cConsEntries := cConsEntries.push (some (true, idx, id))
    | .trivialZero =>
      cConsEntries := cConsEntries.push none
  let mut cLkEntries : Array (Nat × Nat × List Nat) := Array.mkEmpty cert.lookups.length
  for (i, lc) in cert.lookups do
    let (mid, p) := internExprHint lc.mult hp
    hp := p.addRoot mid
    let mut aids : Array Nat := Array.mkEmpty lc.args.length
    for a in lc.args do
      let (aid, p') := internExprHint a hp
      hp := p'.addRoot aid
      aids := aids.push aid
    cLkEntries := cLkEntries.push (i, mid, aids.toList)
  let (hDefs, hRefs) := hp.render "_h" "ExprHint"
  let poolBlock :=
    (if eDefs.isEmpty then "" else "\n".intercalate eDefs.toList ++ "\n\n") ++
    (if hDefs.isEmpty then "" else "\n".intercalate hDefs.toList ++ "\n\n")
  let inpConsStr := fmtChunkedList "    " (consIds.toList.map fun id => eRefs[id]!) 1
  let inpLksStr := fmtChunkedList "    " (lkIds.toList.map fun (mid, aids) =>
    let args := ", ".intercalate (aids.map fun id => eRefs[id]!)
    s!"ilk {eRefs[mid]!} [{args}]") 1
  let certConsStr := fmtChunkedList "    " (cConsEntries.toList.map fun
    | none => "tz"
    | some (false, z, id) => s!"cz {z} {hRefs[id]!}"
    | some (true, idx, id) => s!"zi {idx} {hRefs[id]!}") 1
  let certLksStr := fmtChunkedList "    " (cLkEntries.toList.map fun (i, mid, aids) =>
    let args := ", ".intercalate (aids.map fun id => hRefs[id]!)
    s!"lc {i} {hRefs[mid]!} [{args}]") 1
  return (poolBlock, inpConsStr, inpLksStr, certConsStr, certLksStr)

/-! ## Pin File Lookup -/

private def lookupPinKey (pinText : String) (prog : String) : Except String String := do
  for raw in pinText.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " with
    | p :: _ :: vk :: _ =>
      if p == prog then return vk
    | _ => continue
  throw s!"pin file does not contain key digest for '{prog}'"

/-! ## Package Specification & Compilation -/

private inductive PkgKind where
  | recursion
  | aggregation
  | aggregationC
  | ixvmA
  deriving BEq, Repr

private def PkgKind.cliName : PkgKind → String
  | .recursion => "recursion"
  | .aggregation => "aggregation"
  | .aggregationC => "aggregation-c"
  | .ixvmA => "ixvm-a"

private def PkgKind.pinName : PkgKind → String
  | .recursion => "verifier"
  | .aggregation => "aggregation"
  | .aggregationC => "aggregation-c"
  | .ixvmA => "ixvm-a"

private def PkgKind.modName : PkgKind → String
  | .recursion => "Recursion"
  | .aggregation => "Aggregation"
  | .aggregationC => "AggregationC"
  | .ixvmA => "IxVMA"

private def PkgKind.claimLen : PkgKind → Nat
  | .recursion => 18
  | .aggregation => 18
  | .aggregationC => 18
  | .ixvmA => 10

private def PkgKind.parse? : String → Option PkgKind
  | "recursion" | "verifier" => some .recursion
  | "aggregation" => some .aggregation
  | "aggregation-c" => some .aggregationC
  | "ixvm-a" => some .ixvmA
  | _ => none

private structure PreparedPkg where
  kind : PkgKind
  key : Key
  inputs : List (CircuitInput Fp)
  romWidths : List Nat
  nFn : Nat
  nTbl : Nat
  vkDigestHex : String
  vkDigestBytes : ByteArray

private structure EmitOpts where
  outDir : System.FilePath := ".lake/closed-links"
  pinsPath : System.FilePath := "tools/formal-aiur.keys"
  ixvmCVk? : Option System.FilePath := none
  ixvmCIxa? : Option System.FilePath := none
  recursionVk? : Option System.FilePath := none
  aggregationVk? : Option System.FilePath := none
  aggregationCVk? : Option System.FilePath := none
  ixvmAVk? : Option System.FilePath := none
  aggregationCIxa? : Option System.FilePath := none
  groupSize : Nat := 32
  packages : List PkgKind := []

private def parseArgs (args : List String) : Except String EmitOpts := go {} args
where
  go (acc : EmitOpts) : List String → Except String EmitOpts
    | [] =>
      let pkgs := if acc.packages.isEmpty then [.recursion, .aggregation, .aggregationC, .ixvmA]
        else acc.packages
      .ok { acc with packages := pkgs }
    | "--out" :: d :: rest => go { acc with outDir := d } rest
    | "--pins" :: p :: rest => go { acc with pinsPath := p } rest
    | "--ixvm-c-vk" :: p :: rest => go { acc with ixvmCVk? := some p } rest
    | "--ixvm-c-ixa" :: p :: rest => go { acc with ixvmCIxa? := some p } rest
    | "--recursion-vk" :: p :: rest => go { acc with recursionVk? := some p } rest
    | "--aggregation-vk" :: p :: rest => go { acc with aggregationVk? := some p } rest
    | "--aggregation-c-vk" :: p :: rest => go { acc with aggregationCVk? := some p } rest
    | "--ixvm-a-vk" :: p :: rest => go { acc with ixvmAVk? := some p } rest
    | "--aggregation-c-ixa" :: p :: rest => go { acc with aggregationCIxa? := some p } rest
    | "--group-size" :: n :: rest => do
      let some k := n.toNat? | throw s!"invalid --group-size: {n}"
      if k == 0 then throw "--group-size must be positive"
      go { acc with groupSize := k } rest
    | "all" :: rest =>
      go { acc with packages := acc.packages ++ [.recursion, .aggregation, .aggregationC, .ixvmA] } rest
    | arg :: rest =>
      match PkgKind.parse? arg with
      | some k => go { acc with packages := acc.packages ++ [k] } rest
      | none =>
        throw s!"unknown argument '{arg}'\nusage: emit-closed-link-certs [--out <dir>] [--pins <path>] [--ixvm-c-vk <path> | --ixvm-c-ixa <path>] [--<pkg>-vk <path>] [--group-size <n>] [recursion|aggregation|aggregation-c|ixvm-a|all]"

private def loadOrDeriveKey (label : String) (vkPath? : Option System.FilePath)
    (derive : Unit → Except String Key) (expectedHex : String) : IO (Key × ByteArray) := do
  let (key, rawBytes) ← match vkPath? with
    | some p => do
      let bs ← IO.FS.readBinFile p
      let some k := decodeKey bs
        | throw (IO.userError s!"{label}: decodeKey failed on {p}")
      pure (k, bs)
    | none => do
      let k ← IO.ofExcept (derive ())
      pure (k, encodeKey k)
  let gotHex := hexBytes (Address.blake3Pure rawBytes).hash
  unless gotHex == expectedHex do
    throw (IO.userError s!"{label}: verifying key BLAKE3 mismatch: got {gotHex}, pinned {expectedHex}")
  let encBytes := encodeKey key
  let encHex := hexBytes (Address.blake3Pure encBytes).hash
  unless encHex == expectedHex do
    throw (IO.userError s!"{label}: re-encoded key BLAKE3 mismatch: got {encHex}, pinned {expectedHex}")
  let digestBytes ← IO.ofExcept (parseHexBytes expectedHex)
  pure (key, digestBytes)

private def loadIxvmCVkBytes (opts : EmitOpts) (pinText : String) : IO ByteArray := do
  let expectedHex ← IO.ofExcept (lookupPinKey pinText "ixvm-c")
  let rawBytes ← match opts.ixvmCVk?, opts.ixvmCIxa? with
    | some p, _ => IO.FS.readBinFile p
    | none, some ixaPath => do
      let ixaBytes ← IO.FS.readBinFile ixaPath
      let ki ← IO.ofExcept (Ix.FormalKeyLean.ixaKeyInputs ixaBytes)
      let k ← IO.ofExcept ki.key
      pure (encodeKey k)
    | none, none =>
      throw (IO.userError "aggregation-c requires --ixvm-c-vk <path> or --ixvm-c-ixa <path>")
  let gotHex := hexBytes (Address.blake3Pure rawBytes).hash
  unless gotHex == expectedHex do
    throw (IO.userError s!"ixvm-c: verifying key BLAKE3 mismatch: got {gotHex}, pinned {expectedHex}")
  pure rawBytes

private def stepLog (label : String) (t0 : Nat) : IO Unit := do
  IO.println s!"[emit]   {label} (+{(← IO.monoMsNow) - t0} ms)"
  (← IO.getStdout).flush

private def prepareStandardProgram (kind : PkgKind) (spec : ProgramSpec)
    (vkPath? : Option System.FilePath) (pinText : String) : IO PreparedPkg := do
  let t0 ← IO.monoMsNow
  let expectedHex ← IO.ofExcept (lookupPinKey pinText kind.pinName)
  let built ← IO.ofExcept (buildExportedOf spec.source spec.entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (spec.source.exportExecution [spec.entry])
  let bc := certBytecodeOf built.2 ex
  let callableId := Ix.Cert.IxVMBridge.callableIndexFast bc
  let fixedMaps ← IO.ofExcept (fixedMapsOf bc)
  let romWidths := romWidthsOfPlan bc built.2.plan
  let fns := lowerPlanFunctionsOrdered callableId built.2.plan
  let tbls := lowerFixedTables (F := Fp) fixedMaps 2
  let inputs := lowerFullInputs callableId built.2.plan fixedMaps romWidths 2 true .vectorized
  unless planOnlyCheck built.2.plan do
    throw (IO.userError s!"{kind.cliName}: planOnlyCheck failed")
  unless fixedTablesCheck bc (Aiur.Optimized.Depth.system built.2.cfg built.2.prepared.system) callableId do
    throw (IO.userError s!"{kind.cliName}: fixedTablesCheck failed")
  unless rootChecksOfB built.2 spec.widths callableId spec.entryIndex do
    throw (IO.userError s!"{kind.cliName}: rootChecksOfB failed")
  let (key, digestBytes) ← loadOrDeriveKey kind.cliName vkPath?
    (fun _ => formalKeyOfCertOf built.2 ex spec.entryIndex) expectedHex
  unless key.circuits.size == inputs.length do
    throw (IO.userError s!"{kind.cliName}: circuit count mismatch: key={key.circuits.size}, inputs={inputs.length}")
  IO.println s!"[emit] prepared {kind.cliName}: {inputs.length} circuits (nFn={fns.length}, nTbl={tbls.length}, roms={romWidths}), vk={expectedHex} ({(← IO.monoMsNow) - t0} ms)"
  pure {
    kind, key, inputs, romWidths, nFn := fns.length, nTbl := tbls.length,
    vkDigestHex := expectedHex, vkDigestBytes := digestBytes
  }

private def prepareAggregationC (opts : EmitOpts) (pinText : String) : IO PreparedPkg := do
  let t0 ← IO.monoMsNow
  let expectedHex ← IO.ofExcept (lookupPinKey pinText PkgKind.aggregationC.pinName)
  let ixvmCVk ← loadIxvmCVkBytes opts pinText
  stepLog "aggregation-c: ixvm-c vk" t0
  let prog ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure ixvmCVk)
  stepLog "aggregation-c: aggregateProgramWithIxvmKeyPure" t0
  let prepared ← IO.ofExcept (Aiur.Modules.prepareWithKey ZMod.val prog [MultiStark.aggregateEntry])
  stepLog "aggregation-c: prepareWithKey" t0
  let specialized ← IO.ofExcept
    (Aiur.Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
  stepLog "aggregation-c: specializeWithKey" t0
  let inlined ← IO.ofExcept
    (Aiur.Inlining.prepareChecked specialized.program specialized.valid.1
      specialized.inlineNames prepared.entries)
  stepLog "aggregation-c: prepareChecked" t0
  let ex ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
  stepLog "aggregation-c: exportExecutionFromInlined" t0
  let built ← IO.ofExcept (buildFromExport prepared.environment.source MultiStark.aggregateEntry
    MultiStark.FixedIxvmKey.fixedIxvmFunctionGroups ex)
  stepLog "aggregation-c: buildFromExport" t0
  let bc := certBytecodeOf built.2 ex
  let callableId := Ix.Cert.IxVMBridge.callableIndexFast bc
  let fixedMaps ← IO.ofExcept (fixedMapsOf bc)
  stepLog "aggregation-c: fixedMapsOf" t0
  let romWidths := romWidthsOfPlan bc built.2.plan
  let fns := lowerPlanFunctionsOrdered callableId built.2.plan
  let tbls := lowerFixedTables (F := Fp) fixedMaps 2
  let inputs := lowerFullInputs callableId built.2.plan fixedMaps romWidths 2 true .vectorized
  IO.println s!"[emit]   aggregation-c: inputs={inputs.length} fns={fns.length} tbls={tbls.length} roms={romWidths}"
  stepLog "aggregation-c: lowerFullInputs" t0
  unless planOnlyCheck built.2.plan do
    throw (IO.userError "aggregation-c: planOnlyCheck failed")
  stepLog "aggregation-c: planOnlyCheck" t0
  unless fixedTablesCheck bc (Aiur.Optimized.Depth.system built.2.cfg built.2.prepared.system) callableId do
    throw (IO.userError "aggregation-c: fixedTablesCheck failed")
  stepLog "aggregation-c: fixedTablesCheck" t0
  unless rootChecksOfB built.2 [8, 8] callableId 0 do
    throw (IO.userError "aggregation-c: rootChecksOfB failed")
  stepLog "aggregation-c: rootChecksOfB" t0
  let (key, digestBytes) ← loadOrDeriveKey "aggregation-c" opts.aggregationCVk?
    (fun _ => formalKeyOfCertOf built.2 ex 0) expectedHex
  stepLog "aggregation-c: key" t0
  unless key.circuits.size == inputs.length do
    throw (IO.userError s!"aggregation-c: circuit count mismatch: key={key.circuits.size}, inputs={inputs.length}")
  IO.println s!"[emit] prepared aggregation-c: {inputs.length} circuits (nFn={fns.length}, nTbl={tbls.length}, roms={romWidths}), vk={expectedHex} ({(← IO.monoMsNow) - t0} ms)"
  pure {
    kind := .aggregationC, key, inputs, romWidths, nFn := fns.length, nTbl := tbls.length,
    vkDigestHex := expectedHex, vkDigestBytes := digestBytes
  }

private def lookupPinIdentity (pinText : String) (prog : String) : Except String String := do
  for raw in pinText.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " with
    | p :: ident :: _ =>
      if p == prog then return ident
    | _ => continue
  throw s!"pin file does not contain identity for '{prog}'"

/-- `aggregation-c` from its pinned compiled package (`.ixa`, identity checked against
`tools/formal-aiur.keys`): the circuit inputs exactly as the batch backend lowers the package
(`Ix.FormalKeyLean.ixaKeyInputs`). Every emitted shard re-checks `checkCircuitSemInputFast`
against the pinned key's circuit, so a mismatch fails closed here. Avoids re-running the
fixed-IxVM-key compiler pipeline in the interpreter. -/
private def prepareAggregationCFromIxa (opts : EmitOpts) (ixaPath : System.FilePath)
    (pinText : String) : IO PreparedPkg := do
  let t0 ← IO.monoMsNow
  let expectedHex ← IO.ofExcept (lookupPinKey pinText PkgKind.aggregationC.pinName)
  let identHex ← IO.ofExcept (lookupPinIdentity pinText PkgKind.aggregationC.pinName)
  let ixaBytes ← IO.FS.readBinFile ixaPath
  let gotIdent := toString (Address.blake3 ixaBytes)
  unless gotIdent == identHex do
    throw (IO.userError s!"aggregation-c: .ixa BLAKE3 {gotIdent} does not match pinned identity {identHex}")
  stepLog "aggregation-c: ixa identity" t0
  let ki ← IO.ofExcept (Ix.FormalKeyLean.ixaKeyInputs ixaBytes)
  stepLog "aggregation-c: ixaKeyInputs" t0
  let pkg ← IO.ofExcept
    (Aiur.Tiling.Ixa.decodePackage (F := Fp) Aiur.Library.U32.Goldilocks.modulus ixaBytes)
  let bc := pkg.program.bytecode
  let chips := pkg.trace.chips.map (·.1)
  let fixedMaps ← IO.ofExcept (fixedMapsOf bc)
  let romWidths := romWidthsOf bc (chips.any fun c => !c.memory.isEmpty)
  let nTbl := (lowerFixedTables (F := Fp) fixedMaps 2).length
  let inputs := ki.inputs
  unless nTbl + romWidths.length ≤ inputs.length do
    throw (IO.userError "aggregation-c: fewer inputs than fixed tables + ROM circuits")
  let nFn := inputs.length - nTbl - romWidths.length
  let (key, digestBytes) ← loadOrDeriveKey "aggregation-c" opts.aggregationCVk?
    (fun _ => ki.key) expectedHex
  stepLog "aggregation-c: key" t0
  unless key.circuits.size == inputs.length do
    throw (IO.userError s!"aggregation-c: circuit count mismatch: key={key.circuits.size}, inputs={inputs.length}")
  IO.println s!"[emit] prepared aggregation-c (from .ixa): {inputs.length} circuits (nFn={nFn}, nTbl={nTbl}, roms={romWidths}), vk={expectedHex} ({(← IO.monoMsNow) - t0} ms)"
  pure {
    kind := .aggregationC, key, inputs, romWidths, nFn, nTbl,
    vkDigestHex := expectedHex, vkDigestBytes := digestBytes
  }

private def prepareIxvmA (opts : EmitOpts) (pinText : String) : IO PreparedPkg := do
  let t0 ← IO.monoMsNow
  let expectedHex ← IO.ofExcept (lookupPinKey pinText PkgKind.ixvmA.pinName)
  let built ← IO.ofExcept (Ix.Cert.MultiStark.FormalKey.buildExported IxVM_A.functionGroups)
  stepLog "ixvm-a: buildExported" t0
  let ex ← IO.ofExcept (IxVM_A.source.exportExecution [IxVM_A.entry])
  stepLog "ixvm-a: exportExecution" t0
  let bc := Ix.Cert.MultiStark.FormalKey.certBytecode built.2 ex
  let callableId := Ix.Cert.IxVMBridge.callableIndexFast bc
  let fixedMaps ← IO.ofExcept (fixedMapsOf bc)
  let romWidths := romWidthsOfPlan bc built.2.plan
  let fns := lowerPlanFunctionsOrdered callableId built.2.plan
  let tbls := lowerFixedTables (F := Fp) fixedMaps 2
  let inputs := lowerFullInputs callableId built.2.plan fixedMaps romWidths 2 true .vectorized
  IO.println s!"[emit]   ixvm-a: inputs={inputs.length} fns={fns.length} tbls={tbls.length} roms={romWidths}"
  stepLog "ixvm-a: lowerFullInputs" t0
  unless planOnlyCheck built.2.plan do
    throw (IO.userError "ixvm-a: planOnlyCheck failed")
  stepLog "ixvm-a: planOnlyCheck" t0
  unless fixedTablesCheck bc (Aiur.Optimized.Depth.system built.2.cfg built.2.prepared.system) callableId do
    throw (IO.userError "ixvm-a: fixedTablesCheck failed")
  stepLog "ixvm-a: fixedTablesCheck" t0
  unless Ix.Cert.IxVMBridge.rootChecksB built.2 callableId Ix.Cert.MultiStark.FormalKey.entryIndex do
    throw (IO.userError "ixvm-a: rootChecksB failed")
  stepLog "ixvm-a: rootChecksB" t0
  let (key, digestBytes) ← loadOrDeriveKey "ixvm-a" opts.ixvmAVk?
    (fun _ => Ix.Cert.MultiStark.FormalKey.formalKeyOfCert built.2 ex) expectedHex
  unless key.circuits.size == inputs.length do
    throw (IO.userError s!"ixvm-a: circuit count mismatch: key={key.circuits.size}, inputs={inputs.length}")
  IO.println s!"[emit] prepared ixvm-a: {inputs.length} circuits (nFn={fns.length}, nTbl={tbls.length}, roms={romWidths}), vk={expectedHex} ({(← IO.monoMsNow) - t0} ms)"
  pure {
    kind := .ixvmA, key, inputs, romWidths, nFn := fns.length, nTbl := tbls.length,
    vkDigestHex := expectedHex, vkDigestBytes := digestBytes
  }

/-! ## Sharded Module Codegen -/

/-- Why `noMemsegTagFast` fails on `kc` (first few channel arguments it cannot classify). -/
private def memsegDiag (kc : KeyCircuit) : String :=
  let nodesV := kc.graph.nodes.toList.map nodeViewOf
  let nt := braunTrie nodesV
  let bad := kc.graph.lookups.toList.filterMap fun lk =>
    match lk.args.toList with
    | [a0, _, _] =>
      if chanNotMemseg nt a0 then none
      else some s!"a0={a0} aff={repr ((affNode nt AFF_FUEL a0).map (·.map (·.terms.size)))} node={repr (nodesV.getD a0 default)}"
    | _ => none
  s!"{bad.length} lookups: " ++ ", ".intercalate (bad.take 3)

private structure CircuitArtifact where
  idx : Nat
  modTag : String
  memsegWidth? : Option Nat
  useFastNoMemseg : Bool
  romSlot? : Option (Nat × Nat)
  source : String

private def renderCircuitShard (pkgMod : String) (idx : Nat) (kc : KeyCircuit)
    (inp : CircuitInput Fp) (cert : CircuitSemCert)
    (romSlot? : Option (Nat × Nat)) : Except String CircuitArtifact := do
  let modTag := s!"C{padNat 3 idx}"
  let memseg? := Pinned.keyCircuitMemsegWidth? kc
  let useFastNoMemseg := match memseg? with
    | none => noMemsegTagFast kc
    | some _ => false
  if let some (_, w) := romSlot? then
    unless memseg? == some w do
      throw s!"{pkgMod}.{modTag}: expected ROM width {w}, got {memseg?}"
    unless Aiur.MultiStarkBridge.romLayoutLanes .vectorized w ≤ Pinned.keyCircuitRowWeight kc do
      throw s!"{pkgMod}.{modTag}: romLayoutLanes check failed for width {w}"
  let nodesStr := fmtChunkedArray "    " (kc.graph.nodes.toList.map fmtNode) 6
  let zerosStr := fmtChunkedArray "    " (kc.graph.zeros.toList.map toString) 16
  let keyLookupsStr := fmtChunkedArray "    " (kc.graph.lookups.toList.map fmtKeyLookup) 2
  let (poolBlock, inpConsStr, inpLksStr, certConsStr, certLksStr) := formatInpAndCert inp cert
  let zeroPosStr := fmtChunkedList "    " (cert.zeroPos.map toString) 16
  let lookupInvStr := fmtChunkedList "    " (cert.lookupInv.map toString) 16
  let memsegBlock := match memseg? with
    | none =>
      if useFastNoMemseg then
        "theorem noMemseg_ok : noMemsegTagFast kc = true := by decide +kernel\n\n" ++
        "theorem memseg_none : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none :=\n" ++
        "  keyCircuitMemsegWidth_none_of_fast noMemseg_ok\n"
      else
        "theorem memseg_none : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none := by\n" ++
        "  decide +kernel\n"
    | some w =>
      s!"theorem memseg_some : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some {w} := by\n" ++
      "  decide +kernel\n"
  let romLanesBlock := match romSlot? with
    | none => ""
    | some (_, w) =>
      s!"\ntheorem romLanes_ok :\n" ++
      s!"    Aiur.MultiStarkBridge.romLayoutLanes .vectorized {w} ≤\n" ++
      s!"      Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc := by\n" ++
      s!"  decide +kernel\n"
  let src :=
    "import Ix.Cert.ProgramBridge.ClosedLinkCerts\n\n" ++
    "set_option autoImplicit false\n\n" ++
    s!"namespace IxClosedLinks.{pkgMod}.{modTag}\n\n" ++
    "open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Aiur.MultiStarkSpec\n" ++
    "open Ix.Cert.MultiStark Ix.Cert.ProgramBridge.CircuitCert Ix.Cert.ProgramBridge.ClosedLinks\n" ++
    "open Ix.Cert.ProgramBridge.ClosedLinks.DSL\n\n" ++
    s!"noncomputable def kc : KeyCircuit where\n" ++
    s!"  mainWidth := {kc.mainWidth}\n" ++
    s!"  preprocessedWidth := {kc.preprocessedWidth}\n" ++
    s!"  preprocessedHeight := {kc.preprocessedHeight}\n" ++
    s!"  maxConstraintDegree := {kc.maxConstraintDegree}\n" ++
    s!"  lookupGroupSize := {kc.lookupGroupSize}\n" ++
    s!"  lookupPrefixLen := {kc.lookupPrefixLen}\n" ++
    s!"  graph := \{\n" ++
    s!"    nodes := {nodesStr}\n" ++
    s!"    zeros := {zerosStr}\n" ++
    s!"    lookups := {keyLookupsStr}\n" ++
    s!"  }\n\n" ++
    poolBlock ++
    s!"noncomputable def inp : CircuitInput Fp where\n" ++
    s!"  name := {reprStr inp.name}\n" ++
    s!"  mainWidth := {inp.mainWidth}\n" ++
    s!"  preprocessed := \{ width := {inp.preprocessed.width}, height := {inp.preprocessed.height} }\n" ++
    s!"  constraints := {inpConsStr}\n" ++
    s!"  lookups := {inpLksStr}\n" ++
    s!"  lookupGroupSize := {inp.lookupGroupSize}\n\n" ++
    s!"noncomputable def cert : CircuitSemCert where\n" ++
    s!"  constraints := {certConsStr}\n" ++
    s!"  lookups := {certLksStr}\n" ++
    s!"  zeroPos := {zeroPosStr}\n" ++
    s!"  lookupInv := {lookupInvStr}\n\n" ++
    "theorem sem_ok : checkCircuitSemInputFast kc inp cert = true := by decide +kernel\n\n" ++
    "theorem circuitSem : CircuitSem kc (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3 inp) :=\n" ++
    "  circuitSem_of_checkInputFast sem_ok\n\n" ++
    memsegBlock ++
    romLanesBlock ++
    s!"\nend IxClosedLinks.{pkgMod}.{modTag}\n"
  pure { idx, modTag, memsegWidth? := memseg?, useFastNoMemseg, romSlot?, source := src }

private def renderMetaModule (pkg : PreparedPkg) : String :=
  let pkgMod := pkg.kind.modName
  let commitStr := match pkg.key.preprocessedCommit with
    | none => "none"
    | some cap => s!"some #[{", ".intercalate (cap.toList.map fmtDigest)}]"
  let prepIdxStr := ", ".intercalate (pkg.key.preprocessedIndices.toList.map fun
    | none => "none"
    | some k => s!"some {k}")
  let romStr := ", ".intercalate (pkg.romWidths.map toString)
  "import Ix.Cert.ProgramBridge.ClosedLinkCerts\n\n" ++
  "set_option autoImplicit false\n\n" ++
  s!"namespace IxClosedLinks.{pkgMod}.Meta\n\n" ++
  "open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire\n\n" ++
  s!"def vkDigest : Digest := {fmtDigest pkg.key.vkDigest}\n\n" ++
  s!"def preprocessedCommit : Option (Array Digest) := {commitStr}\n\n" ++
  s!"def preprocessedIndices : Array (Option Nat) := #[{prepIdxStr}]\n\n" ++
  s!"def romWidths : List Nat := [{romStr}]\n\n" ++
  s!"def nFn : Nat := {pkg.nFn}\n" ++
  s!"def nTbl : Nat := {pkg.nTbl}\n" ++
  s!"def claimLen : Nat := {pkg.kind.claimLen}\n\n" ++
  s!"def expectedVkDigestHex : String := {reprStr pkg.vkDigestHex}\n\n" ++
  s!"def expectedVkDigest : ByteArray := {fmtByteArray pkg.vkDigestBytes}\n\n" ++
  s!"end IxClosedLinks.{pkgMod}.Meta\n"

private def renderGroupModule (pkgMod : String) (gIdx : Nat) (cs : List CircuitArtifact) : String :=
  let gTag := s!"G{padNat 2 gIdx}"
  let imports := String.join (cs.map fun c => s!"import IxClosedLinks.{pkgMod}.{c.modTag}\n")
  let kcList := ", ".intercalate (cs.map fun c => s!"{c.modTag}.kc")
  let inpList := ", ".intercalate (cs.map fun c => s!"{c.modTag}.inp")
  let forall2Proof := cs.foldr (init := "List.Forall₂.nil") fun c acc =>
    s!"List.Forall₂.cons {c.modTag}.circuitSem ({acc})"
  let memCases :=
    if cs.isEmpty then "  cases hkc\n"
    else
      let pats := " | ".intercalate (List.replicate cs.length "rfl")
      let branches := String.join (cs.map fun c =>
        match c.memsegWidth? with
        | none => s!"  · exact Or.inl {c.modTag}.memseg_none\n"
        | some w => s!"  · exact Or.inr ⟨{w}, by decide +kernel, {c.modTag}.memseg_some⟩\n")
      "  simp only [kcs, List.mem_cons, List.not_mem_nil, or_false] at hkc\n" ++
      s!"  rcases hkc with {pats}\n" ++
      branches
  s!"import IxClosedLinks.{pkgMod}.Meta\n" ++
  imports ++ "\n" ++
  "set_option autoImplicit false\n\n" ++
  s!"namespace IxClosedLinks.{pkgMod}.{gTag}\n\n" ++
  "open Cryptix.CertiFRI.P3.Wire Aiur.MultiStarkSpec Ix.Cert.MultiStark Ix.Cert.ProgramBridge.ClosedLinks\n\n" ++
  s!"noncomputable def kcs : List KeyCircuit := [{kcList}]\n" ++
  s!"noncomputable def inps : List (CircuitInput Fp) := [{inpList}]\n\n" ++
  "theorem sem_forall₂ :\n" ++
  "    List.Forall₂ (fun kc inp => CircuitSem kc (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3 inp))\n" ++
  "      kcs inps :=\n" ++
  s!"  {forall2Proof}\n\n" ++
  "theorem memseg_ok : ∀ kc ∈ kcs,\n" ++
  "    Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none ∨\n" ++
  "      ∃ w ∈ Meta.romWidths, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some w := by\n" ++
  "  intro kc hkc\n" ++
  memCases ++
  s!"\nend IxClosedLinks.{pkgMod}.{gTag}\n"

private def renderRightFold (op : String) : List String → String
  | [] => "[]"
  | [x] => x
  | x :: xs => s!"{x} {op} ({renderRightFold op xs})"

private def renderForall2Append : List String → String
  | [] => "List.Forall₂.nil"
  | [g] => s!"{g}.sem_forall₂"
  | g :: gs => s!"forall₂_append {g}.sem_forall₂ ({renderForall2Append gs})"

private def renderAssembleModule (pkg : PreparedPkg) (groupTags : List String) : String :=
  let pkgMod := pkg.kind.modName
  let imports :=
    s!"import IxClosedLinks.{pkgMod}.Meta\n" ++
    String.join (groupTags.map fun g => s!"import IxClosedLinks.{pkgMod}.{g}\n")
  let allKcsExpr := renderRightFold "++" (groupTags.map fun g => s!"{g}.kcs")
  let allInpsExpr := renderRightFold "++" (groupTags.map fun g => s!"{g}.inps")
  let semProof := renderForall2Append groupTags
  let keyRomProof :=
    if groupTags.isEmpty then "  simp [key, allKcs]\n"
    else
      let pats := " | ".intercalate (List.replicate groupTags.length "h")
      let branches := String.join (groupTags.map fun g => s!"  · exact {g}.memseg_ok kc h\n")
      "  refine keyRomWidths_subset_of_perCircuit ?_\n" ++
      "  intro kc hkc\n" ++
      "  have hkc' : kc ∈ allKcs := by simpa [key] using hkc\n" ++
      "  simp only [allKcs, List.mem_append] at hkc'\n" ++
      s!"  rcases hkc' with {pats}\n" ++
      branches
  -- Per-package shape of the closed link theorems (their statements are the exact conclusion
  -- types of the `ClosedLinkCerts` assembly lemmas, written with `type_of%`).
  let (extraBinders, certTy, exTy, bc, hchkTy, linkThm, authThm, linkName) :
      String × String × String × String × String × String × String × String :=
    match pkg.kind with
    | .recursion =>
      ("", "Ix.Cert.ProgramBridge.CompiledCertOf Ix.Cert.ProgramBridge.recursionSource Ix.Cert.ProgramBridge.recursionEntry id",
       "Aiur.Execution.Export Fp", "Ix.Cert.ProgramBridge.certBytecodeOf cert ex",
       "Ix.Cert.ProgramBridge.rootChecksOfB cert [8, 8] (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) Ix.Cert.ProgramBridge.recursionEntryIndex = true",
       "recursionLink_of_closedKeyCert", "authenticated_programLink_of_closedCert", "programLink_closed")
    | .aggregation =>
      ("", "Ix.Cert.ProgramBridge.CompiledCertOf Ix.Cert.ProgramBridge.aggrSource Ix.Cert.ProgramBridge.aggrEntry id",
       "Aiur.Execution.Export Fp", "Ix.Cert.ProgramBridge.certBytecodeOf cert ex",
       "Ix.Cert.ProgramBridge.rootChecksOfB cert [8, 8] (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) Ix.Cert.ProgramBridge.aggrEntryIndex = true",
       "aggrLink_of_closedKeyCert", "authenticated_programLink_of_closedCert", "programLink_closed")
    | .aggregationC =>
      ("    {source : Aiur.Generic.Source Fp} {entryIdx : Nat}\n",
       "Ix.Cert.ProgramBridge.CompiledCertOf source Ix.Cert.ProgramBridge.aggrEntry id",
       "Aiur.Execution.Export Fp", "Ix.Cert.ProgramBridge.certBytecodeOf cert ex",
       "Ix.Cert.ProgramBridge.rootChecksOfB cert [8, 8] (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.ProgramBridge.certBytecodeOf cert ex)) entryIdx = true",
       "fixedAggrLink_of_closedKeyCert", "authenticated_programLink_of_closedCert", "programLink_closed")
    | .ixvmA =>
      ("", "IxVM_A.CompiledCert id", "Aiur.Execution.Export IxVM_A.F",
       "Ix.Cert.MultiStark.FormalKey.certBytecode cert ex",
       "Ix.Cert.IxVMBridge.rootChecksB cert (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) Ix.Cert.MultiStark.FormalKey.entryIndex = true",
       "ixvmLink_of_closedKeyCert_and_rootChecks", "authenticated_ixvmLink_of_closedCert", "ixvmLink_closed")
  let cid := s!"Ix.Cert.MultiStark.FormalKey.callableIndexOf ({bc})"
  let binders :=
    extraBinders ++
    "    {id : String → Except String Nat}\n" ++
    s!"    \{cert : {certTy}}\n" ++
    s!"    \{ex : {exTy}} \{fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta}\n" ++
    s!"    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf ({bc}))\n" ++
    s!"    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf ({bc}) = .ok fixedMaps)\n" ++
    s!"    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered ({cid}) cert.plan).length = Meta.nFn)\n" ++
    "    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = Meta.nTbl)\n" ++
    s!"    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs ({cid}) cert.plan\n" ++
    "      fixedMaps Meta.romWidths 2 true .vectorized = inputs)\n" ++
    "    (hplan : planOnlyCheck cert.plan = true)\n" ++
    s!"    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck ({bc})\n" ++
    s!"      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system) ({cid}) = true)\n" ++
    s!"    (hchk : {hchkTy})"
  let args := "hid hfm hnFn hnTbl hinputs hplan hft hchk"
  let linkBody := s!"{linkThm} closedKeyLinkCert {args}"
  let authBody := s!"{authThm} (closedAuthenticatedKeyCert_of_c2a hDig hStr) {args}"
  let linkDecls :=
    s!"theorem {linkName}\n{binders} :\n    type_of% ({linkBody}) :=\n  {linkBody}\n\n" ++
    "theorem authenticated_link_closed\n" ++
    "    (hDig : KeyDigestProof (encodeKey key) Meta.expectedVkDigest)\n" ++
    "    (hStr : KeyStructuralFacts key sys Meta.claimLen)\n" ++
    s!"{binders} :\n    type_of% ({authBody}) :=\n  {authBody}\n"
  let guardNames := [linkName, "authenticated_link_closed"]
  let allGuardNames :=
    ["toPinnedSystem_eq", "prepIndices_eq", "semLowering", "keyGraphSem_closed",
     "romNodup", "romWidthsLt", "keyRom", "romLanes", "closedKeyLinkCert",
     "closedAuthenticatedKeyCert_of_c2a"] ++ guardNames
  let guardList := ",\n    ".intercalate (allGuardNames.map fun n => s!"``IxClosedLinks.{pkgMod}.Assemble.{n}")
  let sysCommitExpr := match pkg.key.preprocessedCommit with
    | none => "none"
    | some cap =>
      match cap.toList with
      | [d] => s!"some ({fmtDigest d})"
      | _ => "none"
  imports ++ "\n" ++
  "set_option autoImplicit false\n\n" ++
  s!"namespace IxClosedLinks.{pkgMod}.Assemble\n\n" ++
  "open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Aiur.MultiStarkSpec\n" ++
  "open Ix.Cert.MultiStark Ix.Cert.ProgramBridge.ClosedLinks\n\n" ++
  s!"noncomputable def allKcs : List KeyCircuit := {allKcsExpr}\n\n" ++
  s!"noncomputable def inputs : List (CircuitInput Fp) := {allInpsExpr}\n\n" ++
  "noncomputable def key : Key where\n" ++
  "  vkDigest := Meta.vkDigest\n" ++
  "  params := Ix.Cert.MultiStark.FormalKey.batchKeyParams\n" ++
  "  circuits := allKcs.toArray\n" ++
  "  preprocessedCommit := Meta.preprocessedCommit\n" ++
  "  preprocessedIndices := Meta.preprocessedIndices\n\n" ++
  "noncomputable def sys : System Goldilocks Digest where\n" ++
  "  circuits := key.circuits.map KeyCircuit.toCircuit\n" ++
  s!"  preprocessedCommit := {sysCommitExpr}\n" ++
  "  preprocessedIndices := key.preprocessedIndices\n" ++
  "  fri := key.params.toFriParams\n" ++
  "  maxLogDegree := Cryptix.CertiFRI.P3.Wire.twoAdicity - key.params.logBlowup\n\n" ++
  "theorem toPinnedSystem_eq : key.toPinnedSystem = some sys := rfl\n\n" ++
  "theorem prepIndices_ok :\n" ++
  "    (key.preprocessedIndices.toList == prepIndicesList 0 key.circuits.toList) = true := by\n" ++
  "  decide +kernel\n\n" ++
  "theorem prepIndices_eq : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits :=\n" ++
  "  prepIndices_eq_of_list prepIndices_ok\n\n" ++
  "theorem semLowering :\n" ++
  "    KeyGraphSemLowering key (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3)) :=\n" ++
  s!"  keyGraphSemLowering_of_forall₂ ({semProof})\n\n" ++
  "theorem keyGraphSem_closed :\n" ++
  "    Ix.Cert.IxVMBridge.KeyGraphSem sys (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3)) :=\n" ++
  "  keyGraphSem_of_semLowering semLowering toPinnedSystem_eq\n\n" ++
  "theorem romNodup : Meta.romWidths.Nodup := by decide +kernel\n\n" ++
  "theorem romWidthsLt : ∀ w ∈ Meta.romWidths, w < 2 ^ 63 := by decide +kernel\n\n" ++
  "theorem keyRom : ∀ w ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths key).toList, w ∈ Meta.romWidths := by\n" ++
  keyRomProof ++ "\n" ++
  "theorem romLanes : ∀ (j : Nat) (hj : j < Meta.romWidths.length),\n" ++
  "    Aiur.MultiStarkBridge.romLayoutLanes .vectorized Meta.romWidths[j] ≤\n" ++
  "      Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight (key.circuits.getD (Meta.nFn + Meta.nTbl + j) default)\n" ++
  "  := by decide +kernel\n\n" ++
  "theorem closedKeyLinkCert :\n" ++
  "    ClosedKeyLinkCert key sys inputs Meta.romWidths Meta.nFn Meta.nTbl where\n" ++
  "  toPinnedSystem := toPinnedSystem_eq\n" ++
  "  prepIndicesEq := prepIndices_eq\n" ++
  "  semLowering := semLowering\n" ++
  "  romNodup := romNodup\n" ++
  "  romWidthsLt := romWidthsLt\n" ++
  "  keyRom := keyRom\n" ++
  "  romLanes := romLanes\n\n" ++
  "theorem closedAuthenticatedKeyCert_of_c2a\n" ++
  "    (hDig : KeyDigestProof (encodeKey key) Meta.expectedVkDigest)\n" ++
  "    (hStr : KeyStructuralFacts key sys Meta.claimLen) :\n" ++
  "    ClosedAuthenticatedKeyCert key sys inputs Meta.romWidths Meta.nFn Meta.nTbl Meta.claimLen\n" ++
  "      Meta.expectedVkDigest :=\n" ++
  "  ⟨closedKeyLinkCert, hDig, hStr⟩\n\n" ++
  linkDecls ++ "\n" ++
  "run_cmd Lean.Elab.Command.liftTermElabM do\n" ++
  "  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]\n" ++
  "  let decls : Array Lean.Name := #[\n" ++
  s!"    {guardList}\n" ++
  "  ]\n" ++
  "  for n in decls do\n" ++
  "    let ci ← Lean.getConstInfo n\n" ++
  "    unless ci matches .thmInfo _ do\n" ++
  "      throwError \"expected theorem {n}\"\n" ++
  "    let axs ← Lean.collectAxioms n\n" ++
  "    for ax in axs do\n" ++
  "      unless allowed.contains ax do\n" ++
  "        throwError \"disallowed axiom {ax} in {n} (got {axs.toList})\"\n\n" ++
  s!"end IxClosedLinks.{pkgMod}.Assemble\n"

private def chunkList (k : Nat) (xs : List α) : List (List α) :=
  let rec go : Nat → List α → List (List α) → List (List α)
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | fuel + 1, ys, acc => go fuel (ys.drop k) (ys.take k :: acc)
  go xs.length xs []

private def writeFileIfChanged (path : System.FilePath) (content : String) : IO Unit := do
  if ← path.pathExists then
    let old ← IO.FS.readFile path
    if old == content then return
  IO.FS.writeFile path content

private def emitPackage (opts : EmitOpts) (pkg : PreparedPkg) : IO Unit := do
  let t0 ← IO.monoMsNow
  let pkgMod := pkg.kind.modName
  let pkgDir := opts.outDir / "IxClosedLinks" / pkgMod
  IO.FS.createDirAll pkgDir
  let romBase := pkg.nFn + pkg.nTbl
  let tasks := (pkg.key.circuits.toList.zip pkg.inputs).zipIdx.map fun ((kc, inp), idx) =>
    let romSlot? : Option (Nat × Nat) :=
      if romBase ≤ idx && idx < romBase + pkg.romWidths.length then
        let j := idx - romBase
        some (j, pkg.romWidths.getD j 0)
      else none
    Task.spawn (prio := .default) fun _ => do
      let cert ← emitCircuitSemCert inp kc
      renderCircuitShard pkgMod idx kc inp cert romSlot?
  let arts ← tasks.mapM fun t => IO.ofExcept t.get
  -- Verify fast-shortcut coverage and write per-circuit shards.
  let mut fastNoMemsegCount := 0
  let mut fallbackNoMemsegCount := 0
  let mut totalNodes := 0
  let mut maxNodes := 0
  let mut romArts : List (Nat × CircuitArtifact) := []
  for (art, kc) in arts.zip pkg.key.circuits.toList do
    let n := kc.graph.nodes.size
    totalNodes := totalNodes + n
    if n > maxNodes then maxNodes := n
    match art.memsegWidth? with
    | none =>
      if art.useFastNoMemseg then fastNoMemsegCount := fastNoMemsegCount + 1
      else
        fallbackNoMemsegCount := fallbackNoMemsegCount + 1
        IO.println s!"[emit]   {pkgMod}.{art.modTag}: noMemsegTagFast fails ({kc.graph.nodes.size} nodes): {memsegDiag kc}"
    | some _ => pure ()
    if let some (j, _) := art.romSlot? then
      romArts := romArts ++ [(j, art)]
    writeFileIfChanged (pkgDir / s!"{art.modTag}.lean") art.source
  writeFileIfChanged (pkgDir / "Meta.lean") (renderMetaModule pkg)
  let groups := (chunkList opts.groupSize arts).zipIdx
  let mut groupTags : List String := []
  for (gArts, gIdx) in groups do
    let gTag := s!"G{padNat 2 gIdx}"
    groupTags := groupTags ++ [gTag]
    writeFileIfChanged (pkgDir / s!"{gTag}.lean") (renderGroupModule pkgMod gIdx gArts)
  unless romArts.length == pkg.romWidths.length do
    throw (IO.userError s!"{pkgMod}: {romArts.length} ROM shards for {pkg.romWidths.length} ROM widths")
  writeFileIfChanged (pkgDir / "Assemble.lean") (renderAssembleModule pkg groupTags)
  IO.println s!"[emit] wrote {pkgMod}: {arts.length} circuit shards ({totalNodes} nodes, max {maxNodes}), {groupTags.length} groups, {romArts.length} ROM slots, noMemseg fast={fastNoMemsegCount} fallback={fallbackNoMemsegCount} ({(← IO.monoMsNow) - t0} ms)"

private def writeUmbrella (outDir : System.FilePath) (pkgs : List PkgKind) : IO Unit := do
  let imports := String.join (pkgs.map fun k => s!"import IxClosedLinks.{k.modName}.Assemble\n")
  let checks := ",\n".intercalate (pkgs.map fun k =>
    let m := k.modName
    let linkThm := if k == .ixvmA then "ixvmLink_closed" else "programLink_closed"
    s!"    ``IxClosedLinks.{m}.Assemble.closedKeyLinkCert,\n" ++
    s!"    ``IxClosedLinks.{m}.Assemble.{linkThm},\n" ++
    s!"    ``IxClosedLinks.{m}.Assemble.authenticated_link_closed")
  let src :=
    imports ++ "\n" ++
    "set_option autoImplicit false\n\n" ++
    "/-! # Umbrella Axiom Guard for `IxClosedLinks` (`W7` / `G4`) -/\n\n" ++
    "run_cmd Lean.Elab.Command.liftTermElabM do\n" ++
    "  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]\n" ++
    "  let roots : Array Lean.Name := #[\n" ++
    checks ++ "\n" ++
    "  ]\n" ++
    "  for n in roots do\n" ++
    "    let axs ← Lean.collectAxioms n\n" ++
    "    for ax in axs do\n" ++
    "      unless allowed.contains ax do\n" ++
    "        throwError \"disallowed axiom {ax} in {n} (got {axs.toList})\"\n"
  IO.FS.createDirAll outDir
  writeFileIfChanged (outDir / "IxClosedLinks.lean") src

def run (args : List String) : IO UInt32 := do
  let opts ← IO.ofExcept (parseArgs args)
  let pinText ← IO.FS.readFile opts.pinsPath
  let mut emitted : List PkgKind := []
  for kind in opts.packages do
    if emitted.contains kind then continue
    let pkg ← match kind with
      | .recursion => prepareStandardProgram .recursion recursionSpec opts.recursionVk? pinText
      | .aggregation => prepareStandardProgram .aggregation aggrSpec opts.aggregationVk? pinText
      | .aggregationC =>
        match opts.aggregationCIxa? with
        | some p => prepareAggregationCFromIxa opts p pinText
        | none => prepareAggregationC opts pinText
      | .ixvmA => prepareIxvmA opts pinText
    emitPackage opts pkg
    emitted := emitted ++ [kind]
  -- The umbrella covers every package whose assembly is present (this run or an earlier one).
  let mut present : List PkgKind := []
  for k in [PkgKind.recursion, .aggregation, .aggregationC, .ixvmA] do
    if ← (opts.outDir / "IxClosedLinks" / k.modName / "Assemble.lean").pathExists then
      present := present ++ [k]
  writeUmbrella opts.outDir present
  IO.println s!"[emit] done: emitted {emitted.length} package(s) into {opts.outDir}"
  return 0

end EmitClosedLinkCerts

def main (args : List String) : IO UInt32 := EmitClosedLinkCerts.run args
