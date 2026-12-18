import Ix.Cert.ProgramBridge.DynMemsegTierA
open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert
open Ix.Cert.ProgramBridge.DynamicMemsegCert

/-! # Dynamic-Channel `MEMSEG` Tier A Witness Generator

Builds the read-only affine witness, the sparse node witness, the boolean-column and
disjointness tables, and the per-lookup outlier witnesses consumed by
`keyCircuitHasForbiddenMemseg_false_of_dynWit`. It checks them natively with the same checker the
kernel runs and emits one certificate module per requested circuit. Nothing here is trusted:
every emitted certificate is re-checked by the kernel via `decide +kernel`. -/

def r16Mk {α : Type} (get : Nat → Option α) (n : Nat) : Nat → Nat → Radix16 α
  | 0, idx => match get idx with | some a => .leaf a | none => .empty
  | lvl + 1, pre =>
    if pre * 16 ^ (lvl + 1) ≥ n then .empty else
    let ch := fun d => r16Mk get n lvl (pre * 16 + d)
    let cs := (List.range 16).map ch
    if cs.all (fun c => match c with | .empty => true | _ => false) then .empty else
    .node (ch 0) (ch 1) (ch 2) (ch 3) (ch 4) (ch 5) (ch 6) (ch 7) (ch 8) (ch 9) (ch 10) (ch 11)
      (ch 12) (ch 13) (ch 14) (ch 15)

def r16Of {α : Type} (get : Nat → Option α) (n : Nat) : Radix16 α := r16Mk get n 4 0

def segOf {α : Type} (xs : List α) (leafSize : Nat) : SegTree α :=
  let chunks := (List.range ((xs.length + leafSize - 1) / leafSize)).map fun i =>
    (xs.drop (i * leafSize)).take leafSize
  let rec pair : List (SegTree α) → List (SegTree α)
    | a :: b :: rest => .node a b :: pair rest
    | r => r
  let rec build : List (SegTree α) → Nat → SegTree α
    | [], _ => .leaf []
    | [t], _ => t
    | ts, 0 => .leaf (ts.flatMap SegTree.flatten)
    | ts, fuel + 1 => build (pair ts) fuel
  build (chunks.map .leaf) 64

def zeroFactors (view : AdmissionSpec.CircuitView) (affs : Array (Option AdmissionSpec.Affine)) (z : Nat) :
    Option (Array AdmissionSpec.Affine) :=
  match AdmissionSpec.collectMulFactorsExt view.nodes z affs with
  | some (0, fs) => if fs.size == 2 && fs.all AdmissionSpec.Affine.isCurOnly then some fs else none
  | _ => none

def treeNodes (nodes : Array AdmissionSpec.NodeView) (affs : Array (Option AdmissionSpec.Affine)) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, id, acc =>
    match affs[id]? with
    | some (some _) => acc
    | _ =>
      let acc := acc.push id
      match nodes[id]? with
      | some (.neg x) => if x < id then treeNodes nodes affs fuel x acc else acc
      | some (.mul x y) =>
        if x < id && y < id then treeNodes nodes affs fuel y (treeNodes nodes affs fuel x acc) else acc
      | _ => acc

def greedyCover (nonEdges : Array (Nat × Nat)) : List Nat := Id.run do
  let mut rem := nonEdges; let mut vc : List Nat := []
  while !rem.isEmpty do
    let mut cnt : Std.HashMap Nat Nat := {}
    for (u, v) in rem do
      cnt := cnt.insert u ((cnt.getD u 0) + 1); cnt := cnt.insert v ((cnt.getD v 0) + 1)
    let mut bv := 0; let mut bd := 0
    for (v, d) in cnt do if d > bd then bd := d; bv := v
    vc := bv :: vc; rem := rem.filter fun (u, v) => u != bv && v != bv
  return vc

structure DynWitA where
  aw : Radix16 (Option AdmissionSpec.Affine)
  nw : Radix16 AdmissionSpec.NodeView
  bt : List (Nat × Nat)
  tab : List DisjEntry
  ws : List (Option (List Nat × Nat × List (List Nat)))
  nodesT : SegTree (Node Goldilocks)

def buildWitA (c : KeyCircuit) : Option DynWitA := Id.run do
  let view := Pinned.KeyCircuit.toAdmissionView c
  let affs := AdmissionSpec.computeAffines view.nodes false
  let n := view.nodes.size
  let mut bt : Array (Nat × Nat) := #[]
  let mut btSet : Std.HashSet Nat := {}
  let mut usedZ : Std.HashSet Nat := {}
  let mut rows : Array (Nat × Array AdmissionSpec.Affine) := #[]
  for zi in [0:view.zeros.size] do
    if let some fs := zeroFactors view affs view.zeros[zi]! then
      rows := rows.push (zi, fs)
      for x in recordPairMarkedBools fs[0]! fs[1]! do
        if let some col := AdmissionSpec.isPosMainCur? x then
          if !btSet.contains col then
            btSet := btSet.insert col; bt := bt.push (col, zi); usedZ := usedZ.insert zi
  let mut tab : Array DisjEntry := #[]
  let mut cover : Std.HashMap (Nat × Nat) Nat := {}
  for (zi, fs) in rows do
    for i in [0:2] do
      let p := fs[i]!; let q := fs[1 - i]!
      let some u := AdmissionSpec.isPosMainCur? p | continue
      if !btSet.contains u then continue
      let mut entry : Option DisjEntry := none
      if q.c == 0 && q.terms.size ≥ 2 then
        let fc := q.terms[0]!.2
        if (fc == 1 || fc == AdmissionSpec.GOLDILOCKS_P_MINUS_1) &&
            q.terms.all (fun (k, c) => k % 2 == 0 && c == fc && btSet.contains (k / 2)) then
          entry := some (zi, i, u, true, q.terms.toList.map (·.1 / 2))
      if entry.isNone then
        if let some v := AdmissionSpec.isPosMainCur? q then
          if btSet.contains v then entry := some (zi, i, u, false, [v])
      if let some e := entry then
        let idx := tab.size
        tab := tab.push e
        usedZ := usedZ.insert zi
        for w in e.2.2.2.2 do
          if w != u then
            if !cover.contains (u, w) then cover := cover.insert (u, w) idx
            if !cover.contains (w, u) then cover := cover.insert (w, u) idx
  let mut ws : Array (Option (List Nat × Nat × List (List Nat))) := #[]
  for lk in c.graph.lookups do
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    if lk.multiplicity < n && mConst == some 0 then ws := ws.push none; continue
    let some chId := lk.args[0]? | return none
    let some ca := affs[chId]?.join | return none
    if ca.asConst?.isSome then ws := ws.push none; continue
    let terms := ca.terms.toList
    let posSum := terms.foldl (init := 0) fun s t => s + t.2
    if ca.c + posSum < 16 then ws := ws.push none; continue
    let cols := terms.map (·.1 / 2)
    let mut nonEdges : Array (Nat × Nat) := #[]
    for i in [0:cols.length] do
      for j in [(i+1):cols.length] do
        let a := cols[i]!; let b := cols[j]!
        if a == b || !cover.contains (a, b) then nonEdges := nonEdges.push (a, b)
    let B := greedyCover nonEdges
    let M := terms.foldl (init := 0) fun m t => max m t.2
    let pw := (List.range cols.length).map fun i =>
      ((List.range cols.length).filter (· > i)).map fun j =>
        (cover.get? (cols[i]!, cols[j]!)).getD 0
    ws := ws.push (some (B, M, pw))
  let mut used : Array Nat := #[]
  for zi in usedZ do
    used := treeNodes view.nodes affs (n + 1) view.zeros[zi]! used
  let usedSet : Std.HashSet Nat := used.foldl (fun s i => s.insert i) {}
  let aw := r16Of (fun i => if i < n then some (affs[i]?.join) else none) n
  let nw := r16Of (fun i => if usedSet.contains i then view.nodes[i]? else none) n
  return some { aw, nw, bt := bt.toList, tab := tab.toList, ws := ws.toList,
                nodesT := segOf c.graph.nodes.toList 128 }

/-! ## Lean-source formatting -/

def fmtGoldilocks (g : Goldilocks) : String := s!"(g {g.val.toNat})"
def fmtSource : CertiFri.Stark.Source → String
  | .preprocessed => ".preprocessed" | .main => ".main" | .stage2 => ".stage2"
def fmtColRef (c : CertiFri.Stark.ColRef) : String := s!"⟨{fmtSource c.source}, {c.next}, {c.index}⟩"
def fmtNode : Node Goldilocks → String
  | .const g => s!".const {fmtGoldilocks g}"
  | .var c => s!".var {fmtColRef c}"
  | .pub i => s!".pub {i}"
  | .isFirstRow => ".isFirstRow" | .isLastRow => ".isLastRow" | .isTransition => ".isTransition"
  | .add a b => s!".add {a} {b}" | .sub a b => s!".sub {a} {b}"
  | .mul a b => s!".mul {a} {b}" | .neg a => s!".neg {a}"
def fmtNodeView : AdmissionSpec.NodeView → String
  | .mul a b => s!"(.mul {a} {b})" | .neg a => s!"(.neg {a})" | .isTransition => ".isTransition"
  | .add a b => s!"(.add {a} {b})" | .sub a b => s!"(.sub {a} {b})" | .const v => s!"(.const {v})"
  | .publicInput i => s!"(.publicInput {i})" | .isFirstRow => ".isFirstRow" | .isLastRow => ".isLastRow"
  | .var c => s!"(.var ⟨{match c.source with | .main => ".main" | .preprocessed => ".preprocessed" | .stage2 => ".stage2"}, {c.next}, {c.index}⟩)"
def fmtAffine (a : AdmissionSpec.Affine) : String :=
  let ts := ", ".intercalate (a.terms.toList.map fun (k, v) => s!"({k}, {v})")
  s!"⟨{a.c}, #[{ts}]⟩"
def fmtOptAffine : Option AdmissionSpec.Affine → String
  | none => "none" | some a => s!"(some {fmtAffine a})"
def fmtR16 {α : Type} (f : α → String) : Radix16 α → String
  | .empty => ".empty"
  | .leaf a => s!"(.leaf {f a})"
  | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    "(.node " ++ " ".intercalate [fmtR16 f c0, fmtR16 f c1, fmtR16 f c2, fmtR16 f c3, fmtR16 f c4,
      fmtR16 f c5, fmtR16 f c6, fmtR16 f c7, fmtR16 f c8, fmtR16 f c9, fmtR16 f c10, fmtR16 f c11,
      fmtR16 f c12, fmtR16 f c13, fmtR16 f c14, fmtR16 f c15] ++ ")"
def fmtSeg {α : Type} (f : α → String) : SegTree α → String
  | .leaf xs => s!"(.leaf [{", ".intercalate (xs.map f)}])"
  | .node l r => s!"(.node {fmtSeg f l} {fmtSeg f r})"
def fmtNatList (xs : List Nat) : String := s!"[{", ".intercalate (xs.map toString)}]"
def fmtLookup (l : CertiFri.Stark.Lookup) : String :=
  s!"⟨{l.multiplicity}, #[{", ".intercalate (l.args.toList.map toString)}]⟩"
def fmtEntry (e : DisjEntry) : String :=
  s!"({e.1}, {e.2.1}, {e.2.2.1}, {e.2.2.2.1}, {fmtNatList e.2.2.2.2})"
def fmtWs : Option (List Nat × Nat × List (List Nat)) → String
  | none => "none"
  | some (B, M, pw) => s!"(some ({fmtNatList B}, {M}, [{", ".intercalate (pw.map fmtNatList)}]))"

/-- Split a `Radix16` into named defs for its depth-2 subtrees. -/
def r16Defs {α : Type} (name ty : String) (f : α → String) (t : Radix16 α) : List String × String :=
  let kids : Radix16 α → List (Radix16 α)
    | .node c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
    | _ => []
  let isEmpty : Radix16 α → Bool := fun r => match r with | .empty => true | _ => false
  match t with
  | .node .. =>
    let (defs, exprs) := (kids t).zipIdx.foldl (init := (([] : List String), ([] : List String)))
      fun (defs, exprs) (c1, i) =>
        if isEmpty c1 then (defs, exprs ++ [".empty"]) else
        let (defs2, exprs2) := (kids c1).zipIdx.foldl (init := (defs, ([] : List String)))
          fun (defs, exprs) (c2, j) =>
            if isEmpty c2 then (defs, exprs ++ [".empty"]) else
            let nm := s!"{name}_{i}_{j}"
            (defs ++ [s!"noncomputable def {nm} : {ty} := {fmtR16 f c2}\n"], exprs ++ [nm])
        let nm := s!"{name}_{i}"
        (defs2 ++ [s!"noncomputable def {nm} : {ty} := (.node {" ".intercalate exprs2})\n"], exprs ++ [nm])
    (defs, s!"(.node {" ".intercalate exprs})")
  | _ => ([], fmtR16 f t)

/-- Chunked list literal as named defs concatenated with `++`. -/
def listDefs {α : Type} (name ty : String) (f : α → String) (xs : List α) (k : Nat := 128) :
    List String × String :=
  let n := (xs.length + k - 1) / k
  let chunks := (List.range n).map fun i => (xs.drop (i * k)).take k
  let defs := chunks.zipIdx.map fun (ch, i) =>
    s!"noncomputable def {name}_{i} : List ({ty}) := [{", ".intercalate (ch.map f)}]\n"
  let expr := if n == 0 then "[]" else " ++ ".intercalate ((List.range n).map fun i => s!"{name}_{i}")
  (defs, s!"({expr})")

/-- `SegTree` of nodes with each leaf and internal node as its own def, plus per-leaf length and
witness-check theorems composed bottom-up in `O(1)` per internal node (avoiding elaborator
recursion on `SegTree.length`). -/
def segDefs (t : SegTree (Node Goldilocks)) (base : Nat) (lCtr nCtr : IO.Ref Nat) :
    IO (List String × String × List String × String × String × String) := do
  match t with
  | .leaf xs =>
    let i ← lCtr.modifyGet fun n => (n, n + 1)
    let nm := s!"nl_{i}"
    let thms := [
      s!"theorem th_len_l_{i} : (SegTree.leaf {nm}).length = {xs.length} := by decide +kernel\n\n",
      s!"theorem th_aff_l_{i} : AffWitOk aw {base} (.leaf {nm}) := by\n  unfold AffWitOk; decide +kernel\n\n",
      s!"theorem th_nw_l_{i} : NodesSparseOk nw {base} (.leaf {nm}) := by\n  unfold NodesSparseOk; decide +kernel\n\n"]
    return ([s!"noncomputable def {nm} : List (Node Goldilocks) := [{", ".intercalate (xs.map fmtNode)}]\n"],
      s!"(.leaf {nm})", thms, s!"th_len_l_{i}", s!"th_aff_l_{i}", s!"th_nw_l_{i}")
  | .node l r =>
    let lLen := l.length
    let rLen := r.length
    let (dl, el, tl, lenl, affl, nwl) ← segDefs l base lCtr nCtr
    let (dr, er, tr, lenr, affr, nwr) ← segDefs r (base + lLen) lCtr nCtr
    let k ← nCtr.modifyGet fun n => (n, n + 1)
    let nt := s!"nt_{k}"
    let defN := s!"noncomputable def {nt} : SegTree (Node Goldilocks) := .node {el} {er}\n"
    let thms := [
      s!"theorem th_len_n_{k} : {nt}.length = {lLen + rLen} := by\n  unfold {nt}; exact seg_len_node_eq {lenl} {lenr} rfl\n\n",
      s!"theorem th_aff_n_{k} : AffWitOk aw {base} {nt} := by\n  unfold {nt}; exact affWitOk_node_eq (seg_add_eq {lenl} rfl) {affl} {affr}\n\n",
      s!"theorem th_nw_n_{k} : NodesSparseOk nw {base} {nt} := by\n  unfold {nt}; exact nodesSparseOk_node_eq (seg_add_eq {lenl} rfl) {nwl} {nwr}\n\n"]
    return (dl ++ dr ++ [defN], nt, tl ++ tr ++ thms, s!"th_len_n_{k}", s!"th_aff_n_{k}", s!"th_nw_n_{k}")

def emitCert (c : KeyCircuit) (w : DynWitA) (tag : String) : IO String := do
  let lCtr ← IO.mkRef 0
  let nCtr ← IO.mkRef 0
  let nNodes := c.graph.nodes.size
  let (nDefs, nExpr, segThms, lenRoot, affRoot, nwRoot) ← segDefs w.nodesT 0 lCtr nCtr
  let (zDefs, zExpr) := listDefs "zs" "Nat" toString c.graph.zeros.toList
  let (lDefs, lExpr) := listDefs "lks" "Lookup" fmtLookup c.graph.lookups.toList
  let (aDefs, aExpr) := r16Defs "aw" "Radix16 (Option AdmissionSpec.Affine)" fmtOptAffine w.aw
  let (wDefs, wExpr) := r16Defs "nw" "Radix16 AdmissionSpec.NodeView" fmtNodeView w.nw
  let (bDefs, bExpr) := listDefs "bt" "Nat × Nat" (fun (a, b) => s!"({a}, {b})") w.bt
  let (tDefs, tExpr) := listDefs "tab" "DisjEntry" fmtEntry w.tab
  let (sDefs, sExpr) := listDefs "ws" "Option (List Nat × Nat × List (List Nat))" fmtWs w.ws 32
  return "import Ix.Cert.ProgramBridge.DynMemsegTierA\n\n" ++
    "open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark\nopen Ix.Cert.MultiStark\n" ++
    "open Ix.Cert.ProgramBridge.KeyStructuralCert\nopen Ix.Cert.ProgramBridge.DynamicMemsegCert\n\n" ++
    s!"namespace DynCert{tag}\n\n" ++
    "private abbrev g (n : Nat) : Goldilocks := Goldilocks.ofNat n\n\n" ++
    String.join nDefs ++
    s!"noncomputable def nodesT : SegTree (Node Goldilocks) := {nExpr}\n\n" ++
    String.join zDefs ++ String.join lDefs ++
    s!"noncomputable def kc : KeyCircuit := \{ mainWidth := {c.mainWidth}, preprocessedWidth := {c.preprocessedWidth}, " ++
    s!"preprocessedHeight := {c.preprocessedHeight}, maxConstraintDegree := {c.maxConstraintDegree}, " ++
    s!"lookupGroupSize := {c.lookupGroupSize}, lookupPrefixLen := {c.lookupPrefixLen}, " ++
    s!"graph := \{ nodes := ⟨nodesT.flatten⟩, zeros := {zExpr}.toArray, lookups := {lExpr}.toArray } }\n\n" ++
    String.join aDefs ++ s!"noncomputable def aw : Radix16 (Option AdmissionSpec.Affine) := {aExpr}\n\n" ++
    String.join wDefs ++ s!"noncomputable def nw : Radix16 AdmissionSpec.NodeView := {wExpr}\n\n" ++
    String.join bDefs ++ s!"noncomputable def bt : List (Nat × Nat) := {bExpr}\n\n" ++
    String.join tDefs ++ s!"noncomputable def tab : List DisjEntry := {tExpr}\n\n" ++
    String.join sDefs ++ s!"noncomputable def ws : List (Option (List Nat × Nat × List (List Nat))) := {sExpr}\n\n" ++
    String.join segThms ++
    s!"theorem aff_ok : AffWitOk aw 0 nodesT := by unfold nodesT; exact {affRoot}\n\n" ++
    s!"theorem nw_ok : NodesSparseOk nw 0 nodesT := by unfold nodesT; exact {nwRoot}\n\n" ++
    s!"theorem cap_ok : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH := by\n  unfold nodesT; rw [{lenRoot}]; decide\n\n" ++
    s!"theorem nNodes_eq : kc.graph.nodes.size = {nNodes} := by\n  change nodesT.flatten.length = {nNodes}\n  rw [← SegTree.length_eq_flatten_length]; unfold nodesT; exact {lenRoot}\n\n" ++
    s!"theorem chk_ok' : checkDynAW nw aw {nNodes} kc.graph.zeros kc.graph.lookups.toList bt tab ws = true := by\n  decide +kernel\n\n" ++
    "theorem chk_ok : checkDynAW nw aw kc.graph.nodes.size kc.graph.zeros kc.graph.lookups.toList bt tab ws = true := by\n" ++
    "  rw [nNodes_eq]; exact chk_ok'\n\n" ++
    "theorem cert : Pinned.keyCircuitHasForbiddenMemseg kc = false :=\n" ++
    "  keyCircuitHasForbiddenMemseg_false_of_dynWit rfl cap_ok aff_ok nw_ok bt tab ws chk_ok\n\n" ++
    s!"end DynCert{tag}\n"

def isDyn (c : KeyCircuit) : Bool :=
  let cv := Pinned.KeyCircuit.toAdmissionView c
  if (AdmissionSpec.circuitMemsegWidth? cv).isSome || cv.lookups.isEmpty then false else
  let affs := AdmissionSpec.computeAffines cv.nodes false
  cv.lookups.any fun lk =>
    let mConst := (affs[lk.multiplicity]?.join).bind AdmissionSpec.Affine.asConst?
    !(lk.multiplicity < cv.nodes.size && mConst == some 0) && !lk.args.isEmpty &&
      ((affs[lk.args[0]!]?.join).bind AdmissionSpec.Affine.asConst?).isNone

/-- `lean --run Scripts/EmitDynMemsegCerts.lean KEY.bin OUTDIR TAG [ci ...]`: decode the key, build and
natively check the Tier A witness of every dynamic-channel circuit, print the coverage, and write a
kernel-checked certificate module `OUTDIR/DynCert_TAG_ci.lean` for each listed circuit index. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | keyPath :: outDir :: name :: cis =>
    let emitList := cis.map String.toNat!
    let bytes ← IO.FS.readBinFile keyPath
    let some key := decodeKey bytes | throw (IO.userError "key decode failed")
    let mut nDyn := 0; let mut nPass := 0; let mut fails : Array Nat := #[]
    for ci in [0:key.circuits.size] do
      let c := key.circuits[ci]!
      if !isDyn c then continue
      nDyn := nDyn + 1
      match buildWitA c with
      | none => fails := fails.push ci
      | some w =>
        let n := c.graph.nodes.size
        let ok := checkAffWitTree w.aw 0 w.nodesT && checkNodesSparseTree w.nw 0 w.nodesT &&
          checkDynAW w.nw w.aw n c.graph.zeros c.graph.lookups.toList w.bt w.tab w.ws
        if ok then nPass := nPass + 1 else fails := fails.push ci
        if emitList.contains ci && !ok then
          IO.eprintln s!"  refusing to emit {name} ci={ci}: the witness check fails"
        if emitList.contains ci && ok then
          let tag := s!"{name.replace "-" "_"}_{ci}"
          IO.FS.writeFile s!"{outDir}/DynCert_{tag}.lean" (← emitCert c w tag)
          IO.println s!"  emitted {name} ci={ci} nodes={n} ok={ok}"
    IO.println s!"{name}: dynamicCircuits={nDyn} tierA={nPass} other={fails.size} other={fails}"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run Scripts/EmitDynMemsegCerts.lean KEY.bin OUTDIR TAG [ci ...]"
    return 1
