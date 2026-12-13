import Ix.Cert.MultiStark.KeyGraph
import Ix.Cert.MultiStark.FormalKey
import Ix.Cert.MultiStark.FieldModel
import Ix.Cert.MultiStark.OuterCompact
import Aiur.MultiStarkSpec
import Aiur.Tiling.PeriodicFixed
import Aiur.Tiling.SingleCircuit

set_option autoImplicit false

/-! Executable comparisons of the key's constraint graph, lookup multiset and fixed columns
with a tiling circuit. The proof of their interpretation is in `OuterTiling2LinkCheck`. -/

namespace Ix.Cert.ProgramBridge.Tiling2Check

open CertiFri CertiFri.P3 CertiFri.Stark
open Aiur.MultiStarkSpec
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.MultiStark.FormalKey (toFelt)
open CertiFri.P3.FixedKeygen (FixedTrace)

/-- Row `r` of the fixed trace of circuit `ci` in `T`, read in `Fp`: entry `j` of that row below
the fixed width of the key circuit, zero beyond it. -/
def keyFixedRow (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci r : ℕ) :
    ℕ → Fp :=
  fun j => if j < (sys.circuits.getD ci default).preprocessedWidth then
    baseToFp (((T.getD ci #[]).getD r #[]).getD j 0) else 0

/-! ## Circuit check -/

/-- A row-local tiling expression of main width `W` as a multi-stark expression: variable `j` is
main column `j` below `W` and preprocessed column `j - W` from `W` on. -/
def tilingAir (W : ℕ) : Aiur.Scalar.Circuit.ArithExpr Fp → AirExpr Fp
  | .const c => .const c
  | .var j => if j < W then .main j else .preprocessed (j - W)
  | .add l r => .add (tilingAir W l) (tilingAir W r)
  | .sub l r => .sub (tilingAir W l) (tilingAir W r)
  | .mul l r => .mul (tilingAir W l) (tilingAir W r)

/-- The multi-stark circuit input the backend builds from `C`. -/
def tilingInput (C : Aiur.Tiling.Circuit Fp) : CircuitInput Fp where
  name := ""
  mainWidth := C.width
  preprocessed := { width := C.fixedWidth, height := 0 }
  constraints := C.constraints.map (tilingAir C.width)
  lookups := C.lookups.map fun l =>
    ⟨tilingAir C.width l.multiplicity, l.args.map (tilingAir C.width)⟩

/-- Lexicographic order on lookup node ids (multiplicity, then arguments). -/
def idsLe (a b : ℕ × List ℕ) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))

/-- The node ids of the lookups of a key circuit. -/
def keyLookupIds (kc : CertiFri.Stark.Circuit Goldilocks) : List (ℕ × List ℕ) :=
  kc.graph.lookups.toList.map fun lk => (lk.multiplicity, lk.args.toList)

/-- Whether the compiled graph `g` of `C` is the graph of `kc`. -/
def graphMatchB (kc : CertiFri.Stark.Circuit Goldilocks) (g : RawGraph Fp) : Bool :=
  decide (kc.graph.nodes = g.interner.nodes.map (mapNode toFelt)) &&
    decide (kc.graph.zeros.toList = g.zeros) &&
    decide ((keyLookupIds kc).mergeSort idsLe = g.lookups.mergeSort idsLe)

/-- **Executable check for `TilingCircuitSem kc C`.** -/
def tilingCircuitSemB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp) :
    Bool :=
  decide (kc.mainWidth = C.width) && decide (kc.preprocessedWidth = C.fixedWidth) &&
    Aiur.Tiling.SingleCircuit.Circuit.inBounds C &&
    match compileGraph (tilingInput C) with
    | .error _ => false
    | .ok g => graphMatchB kc g


/-! ## Fixed-trace checks -/

/-- `p i && p (i + 1) && … && p (i + k - 1)`, as a tail-recursive loop. -/
def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 => p i && allFrom p (i + 1) k

section Fixed

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci : ℕ)

/-- The fixed width of circuit `ci` of the key. -/
abbrev keyFixedWidth : ℕ := (sys.circuits.getD ci default).preprocessedWidth

/-- The shape conditions of `TilingFixedMatch`: a fixed trace, of height `rows > 0`. -/
def fixedHeaderB (rows : ℕ) : Bool :=
  (sys.preprocessedIndices.getD ci none).isSome &&
    decide ((sys.circuits.getD ci default).preprocessedHeight = rows) && decide (0 < rows)

/-- Row `p` of the key's fixed trace of circuit `ci` agrees with `row` on the key's fixed width. -/
def rowMatchB (p : ℕ) (row : Array Fp) : Bool :=
  allFrom (fun j => decide (keyFixedRow sys T ci p j = row.getD j 0)) 0 (keyFixedWidth sys ci)

/-- Row `p` of the key's fixed trace of circuit `ci` is zero on the key's fixed width. -/
def rowZeroB (p : ℕ) : Bool :=
  allFrom (fun j => decide (keyFixedRow sys T ci p j = 0)) 0 (keyFixedWidth sys ci)

/-- **Executable check for `TilingFixedMatch sys T ci rows fixed`**, one call of `fixed` per cell. -/
def tilingFixedMatchB (rows : ℕ) (fixed : ℕ → ℕ → Fp) : Bool :=
  fixedHeaderB sys ci rows &&
    allFrom (fun r => allFrom (fun j => decide (keyFixedRow sys T ci r j = fixed r j)) 0
      (keyFixedWidth sys ci)) 0 rows

end Fixed

/-! ## Fast fixed-trace checks for narrow shards and compact tables -/

section FastFixed

open Aiur.Tiling.Periodic (Sharded Layout Template2 Row2 Compact CPart Buses blockOffset)

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci : ℕ)

/-- The row-message columns of an instance with id `id`, from those `rm` at id `0`. -/
def rowMsgCols (rm : List Fp) (key : Bool) (id : Fp) : List Fp :=
  (List.range 5).map fun k => if k = 3 then (if key then id else 0) else rm.getD k 0

/-- The label columns for label base `lb`, from a row's cells padded to the width. -/
def labelCols (cellsW : List (Option ℕ)) (lb : ℕ) : List Fp :=
  cellsW.map fun c => match c with
    | some s => ((lb + s + 1 : ℕ) : Fp)
    | none => 0

/-- Every instance of template `f` of `L` (shadow system `sh`): the key's fixed row at the
instance row's closed-form place is the emitted fixed row, and the row's cells are slots. -/
def shardTemplateB (S : Sharded Fp) (L : Layout Fp) (sh : Aiur.Tiling.System Fp) (f : ℕ) :
    Bool :=
  match L.templates[f]? with
  | none => true
  | some Tm =>
    let table := Sharded.multTable Tm
    let pb := sh.blockBase sh.rowCount f
    let rc := sh.rowCount f
    let lb0 := sh.blockBase sh.slotCount f
    let sc := sh.slotCount f
    let id0 := sh.instId f 0
    Tm.rows.zipIdx.all fun x =>
      let cells := Tm.rowCells x.1
      (cells.all fun c => c.all (· < Tm.slots.length)) &&
        let pre := S.staticCols Tm x.1
        let rm := (List.range 5).map (x.1.rowMsg Tm S.buses 0)
        let key := x.1.keyFlag Tm
        let cellsW := (List.range S.width).map fun j => cells.getD j none
        let multsW := (List.range S.width).map fun j =>
          ((List.range S.width).map (Sharded.multOf Tm table x.2)).getD j 0
        allFrom (fun i => rowMatchB sys T ci (pb + i * rc + x.2)
          (pre ++ rowMsgCols rm key ((id0 + i : ℕ) : Fp) ++ labelCols cellsW (lb0 + i * sc) ++
            multsW).toArray) 0 (sh.cap f)

/-- **Executable check for `TilingFixedMatch sys T ci rows (S.fixedAt L)`**, linear in
`rows × fixed width`. -/
def shardFixedMatchB (S : Sharded Fp) (L : Layout Fp) (rows : ℕ) : Bool :=
  let sh := L.shadow S.width
  let np := sh.blockBase sh.rowCount sh.templates.length
  fixedHeaderB sys ci rows &&
    (List.range L.templates.length).all (shardTemplateB sys T ci S L sh) &&
    allFrom (rowZeroB sys T ci) np (rows - np)

/-- Fixed column `k` of a compact row from its bus entry `e` and its cells. -/
def compactCol (e : ℕ × Bool) (cells : Array Fp) : ℕ → Fp
  | 0 => if e.2 then 1 else 0
  | 1 => if e.2 then 0 else 1
  | 2 => ((e.1 : ℕ) : Fp)
  | j + 3 => cells.getD j 0

/-- Row `p` of the key's fixed trace is row `c` of compact part `q`. -/
def compactRowB (buses : Buses Fp) (q : CPart Fp) (c p : ℕ) : Bool :=
  let e := (buses.lookup (q.rowKey c)).getD (0, false)
  let cells := (q.rowCells c).toArray
  allFrom (fun k => decide (keyFixedRow sys T ci p k = compactCol e cells k)) 0
    (keyFixedWidth sys ci)

/-- The key's fixed rows from `off` on are the rows of the parts `qs`, part by part. -/
def compactPartsB (buses : Buses Fp) : List (CPart Fp) → ℕ → Bool
  | [], _ => true
  | q :: qs, off =>
    allFrom (fun c => compactRowB sys T ci buses q c (off + c)) 0 q.nrows &&
      compactPartsB buses qs (off + q.nrows)

/-- **Executable check for `TilingFixedMatch sys T ci rows (Tb.fixedAt buses)`**, linear in
`rows × fixed width` up to one bus lookup per row. -/
def compactFixedMatchB (buses : Buses Fp) (Tb : Compact Fp) (rows : ℕ) : Bool :=
  fixedHeaderB sys ci rows && compactPartsB sys T ci buses Tb.parts 0 &&
    allFrom (rowZeroB sys T ci) Tb.rows (rows - Tb.rows)

end FastFixed

end Ix.Cert.ProgramBridge.Tiling2Check
