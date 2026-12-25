import Ix.Cert.ProgramBridge.CircuitRefinesCert
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import Ix.Cert.ProgramBridge.RootFacts
import Ix.Cert.ProgramBridge.MultiStarkPrograms
import Ix.Cert.IxVMBridge.RootFacts
import Ix.Address.Pure

set_option autoImplicit false

/-! # Closed Per-Circuit Key-to-Program Link Certificates (`W7` / Phase C2-B `G4`)

Compositional, `O(N log N)` kernel-checked assembly of closed `ProgramLink` and `IxVMLink`
certificates for the tree-constant Multi-STARK packages (`recursion`, `aggregation`,
`aggregation-c`, `ixvm-a`), eliminating monolithic `formalKeyOf` and native `ShippedLinkGate.ok`
key evaluation from the Lean kernel:

1. **Zero-`retune` / zero-`compileCircuit` per-circuit semantic checker (`checkCircuitSemInputFast`):**
   reuses `CircuitRefinesCert`'s `BinTrie`, `ExprHint`, `ConstraintCert`, `LookupCert`,
   `topoOkList`, `plainOkFast`, `checkConstraintListFast`, and explicit-position zero coverage (`zerosCoveredB`), and replaces
   ordered lookup matching against `(KeyGraph.lowerInput 2 3 inp).lookups` (which would force
   `compileCircuit` → `AirExpr.fold` + `List.dedup` in the kernel) with a `BinTrie`-backed
   bijective permutation check directly against `inp.lookups`, lifted via `retune_lookups_perm`
   and `KeyGraph.lowerInput_constraints_iff` to `CircuitSem kc (KeyGraph.lowerInput lb ext inp)`.
2. **Per-circuit `prepIndices` & `keyRomWidths` kernel shortcuts:**
   - `prepIndicesList` proves `key.preprocessedIndices = prepIndices key.circuits` in `O(N)`
     structural list recursion.
   - `noMemsegTagFast` proves `Pinned.keyCircuitMemsegWidth? kc = none` in `O(L log N)` without
     executing `AdmissionSpec.computeAffines` in the kernel: a fuel-bounded on-demand
     evaluation (`affNode`, proved against `computeAffines` by `affNode_sound`) shows every
     arity-3 lookup's channel argument is not the constant `MEMSEG_CHANNEL`. This lets
     `keyRomWidths_subset_of_perCircuit` shard `planKeyCheck`'s `keyRom` premise per circuit.
   - Every trie is built in Braun layout (`braunTrie`), so a kernel read unfolds only
     `O(log N)` lazily evaluated steps instead of an `|xs|`-deep chain of insertions.
3. **Closed key-link bundle (`ClosedKeyLinkCert`) & `ProgramLink` / `IxVMLink` assembly:**
   packages every key-side kernel theorem (`toPinnedSystem`, `prepIndices`, `KeyGraphSemLowering`,
   `romNodup`, `romWidthsLt`, `keyRom`, `romLanes`) and assembles exact unit-result `ProgramLink`
   (for `recursion`, `aggregation`, `aggregation-c`) and `IxVMLink` (for `ixvm-a`) from
   `planOnlyCheck`, `fixedMapsOf`, `fixedTablesCheck`, and `RootFactsOf` / `RootFacts`.
4. **C2-A plug-in hooks (`KeyDigestProof`, `KeyStructuralFacts`, `ClosedAuthenticatedKeyCert`):**
   exact Prop/structure hooks matching `NatBlake3Cert` (`Blake3.Pure.hash` / `Address.blake3Pure`)
   and `KeyStructuralCert` (`decodeKey`, `wireOk`, `check`, `pinnedSysOk`, `pinnedGateOk`,
   `keyOk`, `keyedBaseOk`, `keyedPlainOk`, `tensorKeyOk`, `programKeyBoundsOk`, `claimLenOk`,
   `verifyTimeKeyOnlyCheck`) so C2-A proofs compose directly into closed `ProgramLink` / `IxVMLink`.
5. **Offline `O(|circuit|)` emitter (`emitCircuitSemCert`):** produces a `CircuitSemCert` for any
   `(inp, kc)` using `CircuitCert.compileExprWithHint` and fails closed unless
   `checkCircuitSemInputFast kc inp cert = true`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.ClosedLinks

open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp checkCertiFriPlainOk)
open Ix.Cert.MultiStark.FormalKey (toFelt rowEval CircuitRefines KeyGraphRefinesLowering
  prepIndices planKeyCheck fixedTablesCheck fixedMapsOf romWidthsOfPlan callableIndexOf
  buildIdOf fixedSourceOf natView)
open Ix.Cert.ProgramBridge.CircuitCert (BinTrie BIN_TRIE_DEPTH ExprHint ConstraintCert LookupCert
  topoOk topoOk_sem isConstNode isConstNode_sem checkExpr checkExpr_sound checkConstraint
  checkConstraintList checkExprList topoOkList topoOk_of_topoOkList plainOkFast
  checkCertiFriPlainOk_of_plainOkFast
  isConstNodeFast checkExprFast checkConstraintFast checkConstraintListFast checkExprListFast)

/-! ## Section 1: Zero-`compileCircuit` Per-Circuit Semantic Certificate (`CircuitSem`) -/

/-- **Semantic refinement up to lookup permutation (`CircuitSem`):**
captures every property of a key circuit `kc` against a lowered circuit `c` required by
`KeyGraphSem`, `FixedTableSem`, `ProgramLink`, and `IxVMLink`, without forcing `retune` or
`compileCircuit` (`AirExpr.fold` / `List.dedup`) reduction in the Lean kernel. -/
structure CircuitSem (kc : KeyCircuit) (c : CompiledCircuit Fp) : Prop where
  mainWidth : kc.mainWidth = c.mainWidth
  preprocessedWidth : kc.preprocessedWidth = c.preprocessed.width
  preprocessedHeight : kc.preprocessedHeight = c.preprocessed.height
  plainOk : checkCertiFriPlainOk kc.toCircuit = true
  zeros : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      ((∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
        ∀ e ∈ c.constraints, rowEval embed v e = 0)
  lookupsPerm : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      (kc.graph.lookups.toList.map fun lk =>
          ((sweep ι kc.graph.nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι kc.graph.nodes v).getD a 0)).Perm
        (c.lookups.map fun l => (rowEval embed v l.multiplicity, l.args.map (rowEval embed v)))

/-- Lift `FormalKey.CircuitRefines` into `CircuitSem`. -/
theorem circuitSem_of_refines {kc : KeyCircuit} {c : CompiledCircuit Fp}
    (h : CircuitRefines kc c) : CircuitSem kc c where
  mainWidth := h.mainWidth
  preprocessedWidth := h.preprocessedWidth
  preprocessedHeight := h.preprocessedHeight
  plainOk := h.plainOk
  zeros := h.zeros
  lookupsPerm := fun ι embed hι v => List.Perm.of_eq (h.lookups ι embed hι v)

/-- Circuit-by-circuit semantic lowering relation (`KeyGraphSemLowering`). -/
def KeyGraphSemLowering (key : Key) (lowered : List (CompiledCircuit Fp)) : Prop :=
  List.Forall₂ CircuitSem key.circuits.toList lowered

theorem keyGraphSemLowering_of_refines {key : Key} {lowered : List (CompiledCircuit Fp)}
    (h : KeyGraphRefinesLowering key lowered) : KeyGraphSemLowering key lowered :=
  h.imp fun _ _ hr => circuitSem_of_refines hr

/-- Complete per-circuit semantic certificate tying `kc` directly to `inp : CircuitInput Fp`.
Each lookup entry `(inpIdx, lc)` matches key lookup `k` to `inp.lookups[inpIdx]` via `lc`,
and the indices `lookups.map Prod.fst` form a bijection on `0 .. inp.lookups.length - 1`. -/
structure CircuitSemCert where
  constraints : List ConstraintCert
  lookups : List (Nat × LookupCert)
  /-- `zeroPos[j]` is the position in `constraints` of the certificate `.zeroIdx j _`. -/
  zeroPos : List Nat
  /-- `lookupInv[i]` is the position `p` in `lookups` with `lookups[p].1 = i`. -/
  lookupInv : List Nat
  deriving Repr, DecidableEq, Inhabited

/-! ### Shallow-recursion `BinTrie` construction (Braun layout)

`CircuitCert.BinTrie.ofList` inserts the elements one at a time, so the kernel unfolds a chain
of `|xs|` nested `set` calls before it can read the root; on circuits with thousands of nodes
that chain exceeds the kernel's recursion limit. `braunTrie` builds the same layout directly
(index `0` at the root, index `2k + 1` at index `k` of the left subtree, `2k + 2` at index `k` of
the right subtree), recursing only on a structural depth budget, so every read unfolds
`O(log |xs|)` lazily evaluated `everyOther` steps. -/

/-- The elements at even positions. -/
def everyOther {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: everyOther rest

theorem length_everyOther {α : Type} :
    ∀ xs : List α, (everyOther xs).length = (xs.length + 1) / 2
  | [] => by simp [everyOther]
  | [_] => by simp [everyOther]
  | _ :: _ :: rest => by
    simp only [everyOther, List.length_cons, length_everyOther rest]
    omega

theorem everyOther_getElem? {α : Type} :
    ∀ (xs : List α) (k : Nat), (everyOther xs)[k]? = xs[2 * k]?
  | [], _ => by simp [everyOther]
  | [_], 0 => rfl
  | [_], k + 1 => by
    simp only [everyOther, List.getElem?_cons_succ, List.getElem?_nil]
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, List.getElem?_cons_succ, List.getElem?_nil]
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: rest, k + 1 => by
    simp only [everyOther, List.getElem?_cons_succ]
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact everyOther_getElem? rest k

/-- Braun-layout trie of `xs`, structurally recursive on the depth budget `fuel`. -/
def braunAux {α : Type} : Nat → List α → BinTrie α
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | fuel + 1, x :: xs => .node (some x) (braunAux fuel (everyOther xs)) (braunAux fuel (everyOther xs.tail))

theorem get_braunAux {α : Type} :
    ∀ (fuel : Nat) (xs : List α), xs.length < 2 ^ fuel → ∀ j, (braunAux fuel xs).get j = xs[j]?
  | 0, [], _, j => by simp [braunAux, BinTrie.get_leaf]
  | 0, _ :: _, h, _ => absurd h (by simp)
  | _ + 1, [], _, j => by simp [braunAux, BinTrie.get_leaf]
  | fuel + 1, x :: xs, h, j => by
    rw [Nat.pow_succ] at h
    simp only [List.length_cons] at h
    cases j with
    | zero => rfl
    | succ n =>
      have hl : (everyOther xs).length < 2 ^ fuel := by
        rw [length_everyOther]; generalize 2 ^ fuel = P at h ⊢; omega
      have hr : (everyOther xs.tail).length < 2 ^ fuel := by
        rw [length_everyOther, List.length_tail]; generalize 2 ^ fuel = P at h ⊢; omega
      simp only [braunAux, BinTrie.get, List.getElem?_cons_succ]
      by_cases hn : n % 2 == 0
      · simp only [hn, ↓reduceIte, get_braunAux fuel _ hl, everyOther_getElem?]
        have : 2 * (n / 2) = n := by simp only [beq_iff_eq] at hn; omega
        rw [this]
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, get_braunAux fuel _ hr, everyOther_getElem?]
        have : n = 2 * (n / 2) + 1 := by simp only [beq_iff_eq] at hn; omega
        cases xs with
        | nil => simp
        | cons y ys =>
          simp only [List.tail_cons]
          conv => rhs; rw [this, List.getElem?_cons_succ]

/-- Braun-layout trie of `xs` (capacity `2 ^ (BIN_TRIE_DEPTH + 1) - 1`). -/
def braunTrie {α : Type} (xs : List α) : BinTrie α :=
  braunAux (BIN_TRIE_DEPTH + 1) xs

theorem get_braunTrie {α : Type} (xs : List α) (hxs : xs.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (j : Nat) : (braunTrie xs).get j = xs[j]? :=
  get_braunAux _ xs (by
    have hpos : 0 < 2 ^ BIN_TRIE_DEPTH := Nat.two_pow_pos _
    rw [Nat.pow_succ]; generalize 2 ^ BIN_TRIE_DEPTH = P at hxs hpos ⊢; omega) j

/-- `ps[m]` is a position of `xs` whose element satisfies `pred (k + m)`, for every `m`. -/
def coversFrom {α : Type} (t : BinTrie α) (pred : Nat → α → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | k, p :: ps =>
    (match t.get p with
     | some a => pred k a
     | none => false) && coversFrom t pred (k + 1) ps

theorem coversFrom_spec {α : Type} (xs : List α) (hxs : xs.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (pred : Nat → α → Bool) :
    ∀ (k : Nat) (ps : List Nat), coversFrom (braunTrie xs) pred k ps = true →
      ∀ m < ps.length, ∃ a ∈ xs, pred (k + m) a = true
  | _, [], _, m, hm => absurd hm (by simp)
  | k, p :: ps, h, m, hm => by
    simp only [coversFrom, Bool.and_eq_true] at h
    cases m with
    | zero =>
      have h1 := h.1
      rw [get_braunTrie xs hxs] at h1
      cases hp : xs[p]? with
      | none => simp [hp] at h1
      | some a =>
        simp only [hp] at h1
        exact ⟨a, List.mem_of_getElem? hp, by simpa using h1⟩
    | succ m =>
      obtain ⟨a, ha, hpa⟩ := coversFrom_spec xs hxs pred (k + 1) ps h.2 m
        (by simp only [List.length_cons] at hm; omega)
      exact ⟨a, ha, by rw [show k + (m + 1) = k + 1 + m by omega]; exact hpa⟩

/-- Zero coverage via explicit positions: every zero index `j < nZeros` is certified by the
constraint certificate at position `zeroPos[j]`. -/
def zerosCoveredB (nZeros : Nat) (certs : List ConstraintCert) (zeroPos : List Nat) : Bool :=
  decide (certs.length ≤ 2 ^ BIN_TRIE_DEPTH) && (zeroPos.length == nZeros) &&
  coversFrom (braunTrie certs)
    (fun j cc => match cc with
      | .zeroIdx i _ => i == j
      | _ => false) 0 zeroPos

theorem zerosCoveredB_spec {nZeros : Nat} {certs : List ConstraintCert} {zeroPos : List Nat}
    (h : zerosCoveredB nZeros certs zeroPos = true) :
    ∀ j < nZeros, ∃ hint, ConstraintCert.zeroIdx j hint ∈ certs := by
  unfold zerosCoveredB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hcap, hlen⟩, hcov⟩ := h
  intro j hj
  obtain ⟨cc, hmem, hpred⟩ := coversFrom_spec certs hcap _ 0 zeroPos hcov j (by omega)
  cases cc with
  | zeroIdx i hint =>
    simp only [beq_iff_eq, Nat.zero_add] at hpred
    subst hpred
    exact ⟨hint, hmem⟩
  | constZero _ _ => simp at hpred
  | trivialZero => simp at hpred

/-! ### Local algebraic and `BinTrie` equivalence lemmas -/

private theorem rowEval_negOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a : AirExpr Fp) : rowEval embed v a.negOp = -(rowEval embed v a) := by
  cases a <;> simp [AirExpr.negOp, rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_addOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.addOp b) = rowEval embed v a + rowEval embed v b := by
  unfold AirExpr.addOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_subOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.subOp b) = rowEval embed v a - rowEval embed v b := by
  unfold AirExpr.subOp
  split <;> (try split_ifs)
  all_goals try (rw [rowEval_negOp]; simp_all [rowEval, AirExpr.map, AirExpr.eval])
  all_goals simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_mulOp {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.mulOp b) = rowEval embed v a * rowEval embed v b := by
  unfold AirExpr.mulOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_ofOps {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (e : AirExpr Fp) : rowEval embed v e.ofOps = rowEval embed v e := by
  induction e with
  | add a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_addOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | sub a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_subOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | mul a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_mulOp, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | neg a iha =>
    simp only [AirExpr.ofOps, rowEval_negOp, iha, rowEval, AirExpr.map, AirExpr.eval]
  | _ => rfl

private theorem isConstNodeFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) (z : Nat) (c : Fp) :
    isConstNodeFast (braunTrie nodes.toList) z c = isConstNode nodes z c := by
  unfold isConstNodeFast isConstNode
  rw [get_braunTrie _ hnodes, Array.getElem?_toList]

private theorem checkExprFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ (e : AirExpr Fp) (z : Nat) (h : ExprHint),
      checkExprFast (braunTrie nodes.toList) e z h = checkExpr nodes e z h := by
  intro e
  induction e with
  | const c =>
    intro z h; unfold checkExprFast checkExpr
    cases h <;> try rfl
    exact isConstNodeFast_eq nodes hnodes z c
  | main col | mainNext col | preprocessed col | isFirstRow | isLastRow | isTransition =>
    intro z h; unfold checkExprFast checkExpr
    cases h <;> try rfl
    all_goals rw [get_braunTrie _ hnodes, Array.getElem?_toList]
  | add a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | add hl hr comm =>
      rw [get_braunTrie _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | add za zb => cases comm <;> simp [iha, ihb]
        | _ => rfl
    | addConst za zb cx cy hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | addZeroL za hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | addZeroR zb hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | _ => rfl
  | sub a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | sub hl hr =>
      rw [get_braunTrie _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | sub za zb => simp [iha, ihb]
        | _ => rfl
    | subConst za zb cx cy hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subSame id hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subZeroR zb hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | subZeroL za hl hr =>
      rw [get_braunTrie _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg zb => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
        | _ => rfl
    | subZeroLCancel za ib hl hr =>
      simp only [isConstNodeFast_eq _ hnodes, get_braunTrie _ hnodes, Array.getElem?_toList, iha, ihb]
    | _ => rfl
  | mul a b iha ihb =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | mul hl hr comm =>
      rw [get_braunTrie _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | mul za zb => cases comm <;> simp [iha, ihb]
        | _ => rfl
    | mulConst za zb cx cy hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | mulZeroL za hl => simp only [isConstNodeFast_eq _ hnodes, iha]
    | mulZeroR zb hr => simp only [isConstNodeFast_eq _ hnodes, ihb]
    | mulOneL za hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | mulOneR zb hl hr => simp only [isConstNodeFast_eq _ hnodes, iha, ihb]
    | _ => rfl
  | neg a iha =>
    intro z h; unfold checkExprFast checkExpr
    cases h with
    | neg ha =>
      rw [get_braunTrie _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg za => simp [iha]
        | _ => rfl
    | negConst za cx ha => simp only [isConstNodeFast_eq _ hnodes, iha]
    | negCancel ia ha => simp only [get_braunTrie _ hnodes, Array.getElem?_toList, iha]
    | _ => rfl

private theorem checkConstraintFast_eq (nodes : Array (Node Goldilocks)) (zeros : Array Nat)
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (hzeros : zeros.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (e : AirExpr Fp) (cc : ConstraintCert) :
    checkConstraintFast (braunTrie nodes.toList) (braunTrie zeros.toList) e cc =
      checkConstraint nodes zeros e cc := by
  cases cc with
  | trivialZero => rfl
  | constZero z hint =>
    simp only [checkConstraintFast, checkConstraint, isConstNodeFast_eq _ hnodes,
      checkExprFast_eq _ hnodes]
  | zeroIdx idx hint =>
    simp only [checkConstraintFast, checkConstraint, get_braunTrie _ hzeros,
      Array.getElem?_toList]
    cases zeros[idx]? <;> simp [checkExprFast_eq _ hnodes]

private theorem checkConstraintListFast_eq (nodes : Array (Node Goldilocks)) (zeros : Array Nat)
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (hzeros : zeros.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ es ccs,
      checkConstraintListFast (braunTrie nodes.toList) (braunTrie zeros.toList) es ccs =
        checkConstraintList nodes zeros es ccs
  | [], [] => rfl
  | e :: es, cc :: ccs => by
    simp only [checkConstraintListFast, checkConstraintList,
      checkConstraintFast_eq _ _ hnodes hzeros, checkConstraintListFast_eq _ _ hnodes hzeros]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem checkExprListFast_eq (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ es zs hs,
      checkExprListFast (braunTrie nodes.toList) es zs hs = checkExprList nodes es zs hs
  | [], [], [] => rfl
  | e :: es, z :: zs, h :: hs => by
    simp only [checkExprListFast, checkExprList, checkExprFast_eq _ hnodes,
      checkExprListFast_eq _ hnodes]
  | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] | [], [], _ :: _ => rfl

private theorem checkExprList_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) :
    ∀ {es : List (AirExpr Fp)} {zs : List Nat} {hs : List ExprHint},
      checkExprList nodes es zs hs = true →
      zs.map (fun z => (sweep ι nodes v).getD z 0) = es.map (rowEval embed v)
  | [], [], [], _ => rfl
  | e :: es, z :: zs, h :: hs, hc => by
    simp only [checkExprList, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, checkExprList_sound hι ht hc.2⟩
    rw [checkExpr_sound hι ht _ _ _ hc.1, rowEval_ofOps]
  | [], _ :: _, _, hc | _ :: _, [], _, hc | _ :: _, _ :: _, [], hc | [], [], _ :: _, hc => by
    simp [checkExprList] at hc

private theorem checkConstraint_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (ht : topoOk nodes = true) {zeros : Array Nat}
    {e : AirExpr Fp} {cc : ConstraintCert} (hc : checkConstraint nodes zeros e cc = true) :
    match cc with
    | .trivialZero => rowEval embed v e = 0
    | .constZero _ _ => rowEval embed v e = 0
    | .zeroIdx idx _ =>
      ∃ z, zeros[idx]? = some z ∧ (sweep ι nodes v).getD z 0 = rowEval embed v e := by
  cases cc with
  | trivialZero =>
    simp only [checkConstraint, decide_eq_true_eq] at hc
    rw [← rowEval_ofOps embed v e, hc]
    simp [rowEval, AirExpr.map, AirExpr.eval]
  | constZero z hint =>
    simp only [checkConstraint, Bool.and_eq_true] at hc
    rw [← rowEval_ofOps embed v e, ← checkExpr_sound hι ht _ _ _ hc.2,
      isConstNode_sem hι ht hc.1, map_zero]
  | zeroIdx idx hint =>
    simp only [checkConstraint] at hc
    cases hz : zeros[idx]? with
    | none => simp [hz] at hc
    | some z =>
      simp only [hz] at hc
      exact ⟨z, hz, (checkExpr_sound hι ht _ _ _ hc).trans (rowEval_ofOps embed v e)⟩

private theorem checkConstraintList_mem_left {nodes : Array (Node Goldilocks)} {zeros : Array Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintList nodes zeros es ccs = true →
      ∀ e ∈ es, ∃ cc ∈ ccs, checkConstraint nodes zeros e cc = true
  | [], [], _, _, he => by cases he
  | e :: es, cc :: ccs, hc, e', he' => by
    simp only [checkConstraintList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp he' with rfl | htl
    · exact ⟨cc, List.mem_cons_self, hc.1⟩
    · obtain ⟨cc', hmem, hok⟩ := checkConstraintList_mem_left hc.2 e' htl
      exact ⟨cc', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintList] at hc

private theorem checkConstraintList_mem_right {nodes : Array (Node Goldilocks)} {zeros : Array Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintList nodes zeros es ccs = true →
      ∀ cc ∈ ccs, ∃ e ∈ es, checkConstraint nodes zeros e cc = true
  | [], [], _, _, hcc => by cases hcc
  | e :: es, cc :: ccs, hc, cc', hcc' => by
    simp only [checkConstraintList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hcc' with rfl | htl
    · exact ⟨e, List.mem_cons_self, hc.1⟩
    · obtain ⟨e', hmem, hok⟩ := checkConstraintList_mem_right hc.2 cc' htl
      exact ⟨e', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintList] at hc

/-! ### `O(L log L)` `BinTrie` lookup-permutation checker -/

/-- `O(L log L)` bijection check: `idxs` has length `n`, and for every `j < n` the position
`inv[j]` of `idxs` holds `j` (so every `j < n` occurs in `idxs`). -/
def permBijectionFast (n : Nat) (idxs inv : List Nat) : Bool :=
  decide (idxs.length ≤ 2 ^ BIN_TRIE_DEPTH) && (idxs.length == n) && (inv.length == n) &&
  coversFrom (braunTrie idxs) (fun j i => i == j) 0 inv

/-- Any list passing `permBijectionFast n idxs inv = true` is a genuine `List.Perm (List.range n)`. -/
theorem permBijectionFast_perm {n : Nat} {idxs inv : List Nat}
    (h : permBijectionFast n idxs inv = true) : idxs.Perm (List.range n) := by
  unfold permBijectionFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hcap, hlen⟩, hinv⟩, hall⟩ := h
  have hcov : ∀ j ∈ List.range n, j ∈ idxs := by
    intro j hj
    rw [List.mem_range] at hj
    obtain ⟨i, hi, hij⟩ := coversFrom_spec idxs hcap _ 0 inv hall j (by omega)
    simp only [beq_iff_eq, Nat.zero_add] at hij
    exact hij ▸ hi
  have hsub : (List.range n).Subperm idxs :=
    List.subperm_of_subset List.nodup_range hcov
  obtain ⟨l', hl'perm, hl'sub⟩ := hsub
  have hl'len : l'.length = idxs.length := by
    rw [hl'perm.length_eq, List.length_range, hlen]
  have hl'eq : l' = idxs := hl'sub.eq_of_length hl'len
  subst hl'eq
  exact hl'perm

/-- `O(L log N)` `BinTrie`-backed lookup permutation matcher against `lt = braunTrie inp.lookups`. -/
def checkLookupPermFast (nt : BinTrie (Node Goldilocks)) (lt : BinTrie (AirLookup Fp)) :
    List Cryptix.CertiFRI.Stark.Lookup → List (Nat × LookupCert) → Bool
  | [], [] => true
  | lk :: lks, (idx, lc) :: cs =>
    match lt.get idx with
    | some l =>
      checkExprFast nt l.multiplicity.ofOps lk.multiplicity lc.mult &&
      checkExprListFast nt l.args lk.args.toList lc.args &&
      checkLookupPermFast nt lt lks cs
    | none => false
  | _, _ => false

private theorem checkLookupPermFast_map_eq {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (ht : topoOk nodes = true)
    {inpLookups : List (AirLookup Fp)} (hlk : inpLookups.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ {lks : List Cryptix.CertiFRI.Stark.Lookup} {cs : List (Nat × LookupCert)},
      checkLookupPermFast (braunTrie nodes.toList) (braunTrie inpLookups) lks cs = true →
      lks.map (fun lk =>
          ((sweep ι nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι nodes v).getD a 0)) =
        (cs.map Prod.fst).map (fun idx =>
          let l := inpLookups.getD idx ⟨.const 0, []⟩
          (rowEval embed v l.multiplicity, l.args.map (rowEval embed v)))
  | [], [], _ => rfl
  | lk :: lks, (idx, lc) :: cs, hc => by
    unfold checkLookupPermFast at hc
    rw [get_braunTrie _ hlk] at hc
    cases hg : inpLookups[idx]? with
    | none => simp [hg] at hc
    | some l =>
      simp only [hg, Bool.and_eq_true] at hc
      rw [checkExprFast_eq _ hnodes, checkExprListFast_eq _ hnodes] at hc
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
      have hgetD : inpLookups.getD idx ⟨.const 0, []⟩ = l := by
        rw [List.getD_eq_getElem?_getD, hg, Option.getD_some]
      refine ⟨⟨?_, ?_⟩, checkLookupPermFast_map_eq hι hnodes ht hlk hc.2⟩
      · rw [hgetD, checkExpr_sound hι ht _ _ _ hc.1.1, rowEval_ofOps]
      · rw [hgetD]
        exact checkExprList_sound hι ht hc.1.2
  | [], _ :: _, hc | _ :: _, [], hc => by simp [checkLookupPermFast] at hc

private theorem checkLookupPermFast_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (hnodes : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH)
    (ht : topoOk nodes = true)
    {inpLookups : List (AirLookup Fp)} (hlk : inpLookups.length ≤ 2 ^ BIN_TRIE_DEPTH)
    {lks : List Cryptix.CertiFRI.Stark.Lookup} {cs : List (Nat × LookupCert)}
    {inv : List Nat} (hperm : permBijectionFast inpLookups.length (cs.map Prod.fst) inv = true)
    (hc : checkLookupPermFast (braunTrie nodes.toList) (braunTrie inpLookups) lks cs = true) :
    (lks.map fun lk =>
        ((sweep ι nodes v).getD lk.multiplicity 0,
          lk.args.toList.map fun a => (sweep ι nodes v).getD a 0)).Perm
      (inpLookups.map fun l =>
        (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))) := by
  rw [checkLookupPermFast_map_eq hι hnodes ht hlk hc]
  let f : Nat → R × List R := fun idx =>
    let l := inpLookups.getD idx ⟨.const 0, []⟩
    (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))
  have hp : ((cs.map Prod.fst).map f).Perm ((List.range inpLookups.length).map f) :=
    (permBijectionFast_perm hperm).map f
  have hrange : (List.range inpLookups.length).map f =
      inpLookups.map (fun l => (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))) := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [f, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, Option.getD_some]
  rwa [hrange] at hp

/-- **`O(N log N)` Kernel-Fast Per-Circuit Semantic Checker (ZERO `compileCircuit`/`retune`):**
verifies widths, preprocessed shape, `plainOkFast`, `topoOkList`, constraint-to-zero bi-implication,
and lookup permutation directly against `inp : CircuitInput Fp` using structural `BinTrie` lookups. -/
def checkCircuitSemInputFast (kc : KeyCircuit) (inp : CircuitInput Fp)
    (cert : CircuitSemCert) : Bool :=
  let nLen := kc.graph.nodes.toList.length
  let zLen := kc.graph.zeros.toList.length
  let lLen := inp.lookups.length
  if decide (nLen ≤ 2 ^ BIN_TRIE_DEPTH) && decide (zLen ≤ 2 ^ BIN_TRIE_DEPTH) &&
     decide (lLen ≤ 2 ^ BIN_TRIE_DEPTH) then
    let nt := braunTrie kc.graph.nodes.toList
    let zt := braunTrie kc.graph.zeros.toList
    let lt := braunTrie inp.lookups
    (kc.mainWidth == inp.mainWidth) &&
    (kc.preprocessedWidth == inp.preprocessed.width) &&
    (kc.preprocessedHeight == inp.preprocessed.height) &&
    plainOkFast kc &&
    topoOkList 0 kc.graph.nodes.toList &&
    checkConstraintListFast nt zt inp.constraints cert.constraints &&
    zerosCoveredB zLen cert.constraints cert.zeroPos &&
    permBijectionFast lLen (cert.lookups.map Prod.fst) cert.lookupInv &&
    checkLookupPermFast nt lt kc.graph.lookups.toList cert.lookups
  else
    false

/-- **Soundness of `checkCircuitSemInputFast` (ZERO `compileCircuit`/`retune` in kernel):**
establishes `CircuitSem kc (KeyGraph.lowerInput lb ext inp)` for any `(lb, ext)` purely from
`checkCircuitSemInputFast kc inp cert = true`. -/
theorem circuitSem_of_checkInputFast {kc : KeyCircuit} {inp : CircuitInput Fp}
    {lb ext : Nat} {cert : CircuitSemCert}
    (h : checkCircuitSemInputFast kc inp cert = true) :
    CircuitSem kc (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp) := by
  unfold checkCircuitSemInputFast at h
  dsimp only at h
  split_ifs at h with hcap
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    obtain ⟨⟨hnodes, hzeros⟩, hlookups⟩ := hcap
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmw, hpw⟩, hph⟩, hplain⟩, htopo⟩, hcons⟩, hcov⟩, hperm⟩, hlks⟩ := h
    rw [checkConstraintListFast_eq _ _ hnodes hzeros] at hcons
    have hplain' := checkCertiFriPlainOk_of_plainOkFast hplain
    have htopo' := topoOk_of_topoOkList htopo
    have hcov' : ∀ j < kc.graph.zeros.size, ∃ hint, ConstraintCert.zeroIdx j hint ∈ cert.constraints :=
      fun j hj => zerosCoveredB_spec hcov j (by simpa using hj)
    have hret := Aiur.MultiStarkSpec.retune_lookups_perm
      (Aiur.MultiStarkSpec.compileCircuit inp ext) (2 ^ lb) ext
    have hmw' : kc.mainWidth = (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).mainWidth := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hmw.trans hret.2.1.symm
    have hpw' : kc.preprocessedWidth =
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.width := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hpw.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.width hret.2.2.1.symm)
    have hph' : kc.preprocessedHeight =
        (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).preprocessed.height := by
      simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
        hph.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.height hret.2.2.1.symm)
    refine ⟨hmw', hpw', hph', hplain', ?_, ?_⟩
    · intro R _ ι embed hι v
      have hiff : (∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
          ∀ e ∈ inp.constraints, rowEval embed v e = 0 := by
        constructor
        · intro hz e he
          obtain ⟨cc, -, hcc⟩ := checkConstraintList_mem_left hcons e he
          have hcs := checkConstraint_sound (v := v) hι htopo' hcc
          cases cc with
          | trivialZero => exact hcs
          | constZero _ _ => exact hcs
          | zeroIdx idx _ =>
            obtain ⟨z, hget, heq⟩ := hcs
            have hmem : z ∈ kc.graph.zeros := by
              have hlt : idx < kc.graph.zeros.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hget
                cases hget
              rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
              subst hget
              exact Array.getElem_mem hlt
            rw [← heq]
            exact hz z hmem
        · intro he z hz
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hz
          obtain ⟨hint, hccMem⟩ := hcov' idx hidx
          obtain ⟨e, heMem, hcc⟩ := checkConstraintList_mem_right hcons _ hccMem
          obtain ⟨z', hget, hval⟩ := checkConstraint_sound (v := v) hι htopo' hcc
          rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
          subst hget
          rw [hval]
          exact he e heMem
      have hlow := Ix.Cert.MultiStark.KeyGraph.lowerInput_constraints_iff embed v lb ext inp
      unfold Ix.Cert.MultiStark.KeyGraph.evalA at hlow
      exact hiff.trans hlow.symm
    · intro R _ ι embed hι v
      have hpInp := checkLookupPermFast_sound (v := v) hι hnodes htopo' hlookups hperm hlks
      have hretPerm :
          ((Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups.map fun l =>
            (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))).Perm
          (inp.lookups.map fun l =>
            (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))) := by
        have hp1 : (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups.Perm inp.lookups := by
          simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
            hret.1
        exact hp1.map _
      exact hpInp.trans hretPerm.symm

/-- `List.Forall₂` is closed under appending (used to glue per-group shard proofs). -/
theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- Lift a `List.Forall₂` of per-circuit `CircuitSem` proofs into `KeyGraphSemLowering`. -/
theorem keyGraphSemLowering_of_forall₂ {key : Key} {inputs : List (CircuitInput Fp)}
    {lb ext : Nat}
    (h : List.Forall₂ (fun kc inp =>
      CircuitSem kc (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp))
      key.circuits.toList inputs) :
    KeyGraphSemLowering key (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext)) :=
  List.forall₂_map_right_iff.mpr h

/-- Derive `Ix.Cert.IxVMBridge.KeyGraphSem` directly from `KeyGraphSemLowering` and
`key.toPinnedSystem = some sys`. -/
theorem keyGraphSem_of_semLowering {key : Key} {lowered : List (CompiledCircuit Fp)}
    {sys : System Goldilocks Digest}
    (hsem : KeyGraphSemLowering key lowered) (hsys : key.toPinnedSystem = some sys) :
    Ix.Cert.IxVMBridge.KeyGraphSem sys lowered := by
  have hc := Ix.Cert.MultiStark.FormalKey.toPinnedSystem_circuits hsys
  have hlen : key.circuits.toList.length = lowered.length := hsem.length_eq
  refine ⟨by rw [hc, Array.size_map, ← Array.length_toList, hlen], ?_⟩
  intro ci hci R _ φ v
  have hciK : ci < key.circuits.size := by rw [← Array.length_toList, hlen]; exact hci
  have hR : CircuitSem key.circuits[ci] lowered[ci] := by
    have := (List.forall₂_iff_get.mp hsem).2 ci (by rw [Array.length_toList]; exact hciK) hci
    simpa using this
  have hget : sys.circuits.getD ci default = key.circuits[ci].toCircuit := by
    rw [hc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciK]
    rfl
  have hι : ∀ x : Fp, (fun x => φ (Goldilocks.toZMod x)) (toFelt x) = φ x := fun x => by
    simp only [Ix.Cert.MultiStark.FormalKey.toZMod_toFelt]
  rw [hget]
  refine ⟨fun hz => (hR.zeros (fun x => φ (Goldilocks.toZMod x)) φ hι v).mp hz, ?_⟩
  exact hR.lookupsPerm (fun x => φ (Goldilocks.toZMod x)) φ hι v

/-- Derive `FixedTableSem` directly from `KeyGraphSemLowering` + `prepIndices` + `shapeOk` +
`claimsCoveredB` (zero `formalKeyOf`, zero `FixedKeygen.fixedRoot`, zero `compileCircuit`). -/
theorem fixedTableSem_of_semLowering {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {plan : Aiur.Optimized.Grouping.Plan psrc id} {b : Aiur.Execution.Bytecode Nat}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (href : KeyGraphSemLowering key
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan
        (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b)
        romWidths lb segmented 3 romLayout))
    (hidx : key.preprocessedIndices = prepIndices key.circuits)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).shapeOk = true)
    (hclaims : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).claimsCoveredB
      b.functions.length source callableId = true) :
    Ix.Cert.MultiStark.FormalKey.FixedTableSem sys
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
        (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).fixedTables)
      source callableId (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp)
        (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b) lb) := by
  open Ix.Cert.MultiStark.FormalKey Ix.Cert.MultiStark.FixedTables in
  set s := Source.ofBytecode b with hs
  set tables := s.fixedTables with htables
  set fns := Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan with hfns
  set tbls := Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb with htbls
  set roms := Aiur.MultiStarkSpec.lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout with hroms
  have hks : key.circuits.toList.map (fun kc => (kc.preprocessedWidth, kc.preprocessedHeight)) =
      (fns ++ tbls ++ roms).map (fun inp => (inp.preprocessed.width, inp.preprocessed.height)) := by
    rw [lowerFullSystem_eq_map_lowerInput] at href
    have hinputs : lowerFullInputs callableId plan (fixedMapsOfBytecode b) romWidths lb segmented
        romLayout = fns ++ tbls ++ roms := rfl
    rw [hinputs] at href
    have hmap := List.forall₂_map_right_iff.mp href
    clear hinputs
    generalize (fns ++ tbls ++ roms) = xs at hmap ⊢
    generalize key.circuits.toList = ks at hmap ⊢
    induction hmap with
    | nil => rfl
    | @cons kc inp _ _ h _ ih =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
      have hprep : (Ix.Cert.MultiStark.KeyGraph.lowerInput lb 3 inp).preprocessed = inp.preprocessed :=
        (Aiur.MultiStarkSpec.retune_lookups_perm (Aiur.MultiStarkSpec.compileCircuit inp 3) (2 ^ lb) 3).2.2.1
      exact ⟨⟨h.preprocessedWidth.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.width hprep),
        h.preprocessedHeight.trans (congrArg Aiur.MultiStarkSpec.PreprocessedShape.height hprep)⟩, ih⟩
  intro i hi hpos
  have hgroupsT : tbls = s.groups.toList.map fun g =>
      lowerGroupCircuit lb (groupView b g) := by
    rw [htbls, lowerFixedTables_eq, groupFixedMaps_fixedMapsOfBytecode, List.map_map]
    rfl
  have hgi : i < s.groups.size := by
    have := hi; rw [hgroupsT] at this; simpa using this
  set g := s.groups[i] with hg
  have hgmem : g ∈ s.groups := Array.getElem_mem hgi
  have htbl_i : tbls[i] = lowerGroupCircuit lb (groupView b g) := by
    simp only [hgroupsT, List.getElem_map, Array.getElem_toList, hg]
  have hreal : s.rowCount g.1 ≠ 0 := by
    intro hreal
    rw [htbl_i] at hpos
    simp [lowerGroupCircuit, groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨hprepShape, hlookups⟩ := lowerGroupCircuit_lookups (F := Fp) b lb hgmem hreal
  have htabSize : tables.size = s.groups.size := by
    simp [htables, Source.fixedTables_eq]
  have hiT : i < tables.size := by omega
  have htab_i : tables[i] = s.groupTable g := by
    simp only [htables, Source.fixedTables_eq, Array.getElem_map, hg]
  obtain ⟨htw, hth⟩ := s.groupTable_shape g
  simp only [hreal, ↓reduceIte] at htw hth
  have hlenK : key.circuits.size = fns.length + tbls.length + roms.length := by
    have := congrArg List.length hks
    simp at this
    omega
  have hci : fns.length + i < key.circuits.size := by omega
  have hkc : (key.circuits[fns.length + i].preprocessedWidth,
      key.circuits[fns.length + i].preprocessedHeight) =
      ((s.columns g.2).2, (s.rowCount g.1).nextPowerOfTwo) := by
    have := congrArg (·[fns.length + i]?) hks
    simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hci,
      Option.map_some, List.append_assoc] at this
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, htbl_i] at this
    simp only [Option.map_some, Option.some.injEq, hprepShape] at this
    exact this
  simp only [Prod.mk.injEq] at hkc
  obtain ⟨hkw, hkh⟩ := hkc
  obtain ⟨hsc, hsi, -⟩ := toPinnedSystem_fields hsys
  have hsi' : sys.preprocessedIndices = prepIndices key.circuits := hsi.trans hidx
  have hsysc : sys.circuits.getD (fns.length + i) default =
      key.circuits[fns.length + i].toCircuit := by
    rw [hsc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hci]
    rfl
  have hpow : 0 < (s.rowCount g.1).nextPowerOfTwo := Nat.pos_of_ne_zero (by
    have := Nat.le_nextPowerOfTwo (s.rowCount g.1); omega)
  have hq : ∀ j (hj : j < key.circuits.size),
      (sys.preprocessedIndices.getD j none).isSome =
        ((key.circuits.toList.getD j default).preprocessedHeight != 0) := by
    intro j hj
    rw [hsi', prepIndices_getD_isSome _ hj, List.getD_eq_getElem?_getD,
      Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hsome : (sys.preprocessedIndices.getD (fns.length + i) none).isSome = true := by
    rw [hq _ hci, List.getD_eq_getElem?_getD, Array.getElem?_toList,
      Array.getElem?_eq_getElem hci, Option.getD_some, hkh]
    simpa using hpow.ne'
  have hcount : (List.range (fns.length + i)).countP
      (fun j => (sys.preprocessedIndices.getD j none).isSome) =
      (tables.toList.take i).countP (·.height != 0) := by
    rw [List.countP_congr (q := fun j =>
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (key.circuits.toList.getD j default))
      (fun j hj => by
        rw [List.mem_range] at hj
        rw [hq j (by omega)])]
    refine (countP_range_getD key.circuits.toList default
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (by simp; omega)).trans ?_
    have hh := congrArg (List.map Prod.snd) hks
    simp only [List.map_map] at hh
    have hcp : (key.circuits.toList.take (fns.length + i)).countP
        (fun c : KeyCircuit => c.preprocessedHeight != 0) =
        ((key.circuits.toList.map (Prod.snd ∘ fun kc : KeyCircuit =>
          (kc.preprocessedWidth, kc.preprocessedHeight))).take (fns.length + i)).countP
          (· != 0) := by
      rw [← List.map_take, List.countP_map]; rfl
    rw [hcp, hh, List.map_append, List.map_append, List.append_assoc,
      List.take_append (l₁ := fns.map _), List.length_map, List.countP_append,
      List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
    have hz : (fns.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))).countP (· != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simp [lowerPlanFunctionsOrdered_preprocessed callableId plan c hc]
    rw [hz, Nat.zero_add, List.take_append_of_le_length (by simp; omega)]
    have hshapeL := lowerFixedTables_shape (F := Fp) b lb
    have hT := congrArg (List.map Prod.snd) hshapeL
    simp only [List.map_map] at hT
    rw [show (tbls.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))) =
        tables.toList.map (Prod.snd ∘ fun t : Table => (t.width, t.height)) from hT,
      ← List.map_take, List.countP_map]
    rfl
  have hrows : Cryptix.CertiFRI.Exec.Stark.fixedRows (fixedTrace sys tables) (fns.length + i) =
      tables[i].rows := by
    have hci' : fns.length + i < sys.circuits.size := by rw [hsc, Array.size_map]; exact hci
    rw [fixedTrace_eq]
    unfold Cryptix.CertiFRI.Exec.Stark.fixedRows
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hci', Option.map_some, Option.getD_some]
    simp only [hsome, ↓reduceIte]
    rw [hcount, Array.getD_eq_getD_getElem?]
    have hpi : (tables.toList[i]'(by simpa using hiT)).height != 0 := by
      simp only [Array.getElem_toList, htab_i, hth]
      simpa using hpow.ne'
    have hf := getElem?_filter_countP (fun t : Table => t.height != 0) tables.toList i
      (by simpa using hiT) hpi
    rw [← Array.getElem?_toList, Array.toList_filter, hf, Option.getD_some,
      Array.getElem_toList]
  have hkh' : (sys.circuits.getD (fns.length + i) default).preprocessedHeight =
      (s.rowCount g.1).nextPowerOfTwo := by
    rw [hsysc]; exact hkh
  have hkw' : (sys.circuits.getD (fns.length + i) default).preprocessedWidth =
      (s.columns g.2).2 := by
    rw [hsysc]; exact hkw
  have hord : ((Goldilocks.order : Nat) : Fp) = 0 := ZMod.natCast_self Goldilocks.order
  refine ⟨hsome, hkh' ▸ hpow, ?_⟩
  intro tr htr hprep r hr l hl
  rw [hkh'] at htr
  have hr' : r < (s.rowCount g.1).nextPowerOfTwo := htr ▸ hr
  have hsize := Source.groupTable_row_size hshape hgmem hreal hr'
  have hcells : ∀ j, tr.prepRow r j = ((s.groupTable g).cell r j : Fp) := by
    intro j
    rw [hprep r hr]
    unfold fixedRowFp
    rw [hrows, htab_i, hkw', ← htw]
    exact row_read_eq_cell _ (by rw [hsize, htw]) j
  rw [htbl_i, hlookups] at hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  rw [fixedLookup_eval s _ hshape hord hgmem hreal tr hr' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hgmem hmi
  exact (Source.claimsCoveredB_spec hclaims) x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

/-! ## Section 2: `O(N)` `prepIndices` & Per-Circuit `BinTrie` `keyRomWidths` Shortcuts -/

/-- `O(N)` structural-recursion mirror of `FormalKey.prepIndices`. -/
def prepIndicesList : Nat → List KeyCircuit → List (Option Nat)
  | _, [] => []
  | k, c :: cs =>
    if c.preprocessedHeight != 0 then some k :: prepIndicesList (k + 1) cs
    else none :: prepIndicesList k cs

private theorem prepIndices_foldl_eq (cs : List KeyCircuit) :
    ∀ (out : Array (Option Nat)) (k : Nat),
      (cs.foldl (init := (out, k)) fun (acc, r) c =>
        if c.preprocessedHeight != 0 then (acc.push (some r), r + 1)
        else (acc.push none, r)).1.toList = out.toList ++ prepIndicesList k cs := by
  induction cs with
  | nil => intro out k; simp [prepIndicesList]
  | cons c cs ih =>
    intro out k
    simp only [List.foldl_cons, prepIndicesList]
    by_cases h : (c.preprocessedHeight != 0) = true
    · simp only [h, ↓reduceIte, ih, Array.toList_push, List.append_assoc, List.singleton_append]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, Array.toList_push, List.append_assoc,
        List.singleton_append]

/-- Prove `key.preprocessedIndices = prepIndices key.circuits` via `O(N)` structural list equality. -/
theorem prepIndices_eq_of_list {key : Key}
    (h : (key.preprocessedIndices.toList == prepIndicesList 0 key.circuits.toList) = true) :
    key.preprocessedIndices = prepIndices key.circuits := by
  have heq : key.preprocessedIndices.toList = prepIndicesList 0 key.circuits.toList :=
    eq_of_beq h
  apply Array.ext'
  unfold prepIndices
  rw [← Array.foldl_toList, prepIndices_foldl_eq, Array.toList_empty, List.nil_append]
  exact heq

/-! ### Per-circuit `BinTrie` `keyCircuitMemsegWidth? = none` shortcut -/

private theorem forIn_range0_eq_list_range {m : Type → Type} [Monad m] {β : Type}
    (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [0:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h : ([0:n]).start = 0 ∧ ([0:n]).size = n ∧ ([0:n]).step = 1 :=
    ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [h.1, h.2.1, h.2.2, ← List.range_eq_range']

private def computeAffinesStep (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (allowNext : Bool) (i : Nat) (out : Array (Option Ix.Cert.MultiStark.AdmissionSpec.Affine)) :
    Option Ix.Cert.MultiStark.AdmissionSpec.Affine :=
  match nodes[i]! with
  | .const c => some (Ix.Cert.MultiStark.AdmissionSpec.Affine.constant c)
  | .var col =>
    if col.source == .main then
      if !col.next then some (Ix.Cert.MultiStark.AdmissionSpec.Affine.mainCur col.index)
      else if allowNext then some (Ix.Cert.MultiStark.AdmissionSpec.Affine.mainNext col.index)
      else none
    else none
  | .neg x =>
    if x < i then (out[x]!).map Ix.Cert.MultiStark.AdmissionSpec.Affine.neg else none
  | .add x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r => some (l.add r)
      | _, _ => none
    else none
  | .sub x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r => some (l.sub r)
      | _, _ => none
    else none
  | .mul x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r =>
        match l.asConst?, r.asConst? with
        | some c, _ => some (r.scale c)
        | _, some c => some (l.scale c)
        | none, none => none
      | _, _ => none
    else none
  | _ => none

private theorem bang_eq_of_getElem? {α : Type} [Inhabited α] {o1 o2 : Array α} {x : Nat}
    (h1 : x < o1.size) (h2 : x < o2.size) (h : o1[x]? = o2[x]?) : o1[x]! = o2[x]! := by
  rw [getElem!_pos o1 x h1, getElem!_pos o2 x h2]
  rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Option.some.injEq] at h
  exact h

private theorem bang_eq_join {α : Type} {o : Array (Option α)} {x : Nat} (hx : x < o.size) :
    o[x]! = o[x]?.join := by
  rw [getElem!_pos o x hx, Array.getElem?_eq_getElem hx, Option.join_some]

/-- The step reads `out` only below `j`. -/
private theorem computeAffinesStep_congr (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (b : Bool) (j : Nat) {o1 o2 : Array (Option Ix.Cert.MultiStark.AdmissionSpec.Affine)}
    (h : ∀ x < j, o1[x]! = o2[x]!) :
    computeAffinesStep nodes b j o1 = computeAffinesStep nodes b j o2 := by
  unfold computeAffinesStep
  cases nodes[j]! with
  | neg x => by_cases hx : x < j <;> simp [hx, h x]
  | add x y => by_cases hx : x < j <;> by_cases hy : y < j <;> simp [hx, hy, h x, h y]
  | sub x y => by_cases hx : x < j <;> by_cases hy : y < j <;> simp [hx, hy, h x, h y]
  | mul x y => by_cases hx : x < j <;> by_cases hy : y < j <;> simp [hx, hy, h x, h y]
  | _ => rfl

private theorem computeAffines_range'_get (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (b : Bool) :
    ∀ (len i : Nat) (out : Array (Option Ix.Cert.MultiStark.AdmissionSpec.Affine)),
      out.size = i → i + len = nodes.size →
      let res := (forIn (List.range' i len 1) out fun k acc =>
        (pure (ForInStep.yield (acc.push (computeAffinesStep nodes b k acc))) :
          Id (ForInStep _))).run
      res.size = nodes.size ∧ (∀ x < i, res[x]? = out[x]?) ∧
        ∀ j, i ≤ j → j < nodes.size → res[j]? = some (computeAffinesStep nodes b j res) := by
  intro len
  induction len with
  | zero =>
    intro i out hsz hadd
    exact ⟨by simpa using by omega, fun _ _ => rfl, fun j hj hjn => by omega⟩
  | succ f ih =>
    intro i out hsz hadd
    simp only [List.range'_succ, List.forIn_cons, pure_bind]
    obtain ⟨hresSz, hprev, hcur⟩ := ih (i + 1) (out.push (computeAffinesStep nodes b i out))
      (by simp [hsz]) (by omega)
    refine ⟨hresSz, ?_, ?_⟩
    · intro x hx
      rw [hprev x (by omega), Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
    · intro j hj hjn
      by_cases hjeq : j = i
      · subst hjeq
        rw [hprev j (by omega), ← hsz, Array.getElem?_push_size, hsz]
        congr 1
        apply computeAffinesStep_congr
        intro x hx
        apply bang_eq_of_getElem? (by omega) (by omega)
        rw [hprev x (by omega), Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
      · exact hcur j (by omega) hjn

private theorem computeAffines_eq_forIn (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (b : Bool) :
    Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes b =
      (forIn (List.range' 0 nodes.size 1) (Array.mkEmpty nodes.size) fun k acc =>
        (pure (ForInStep.yield (acc.push (computeAffinesStep nodes b k acc))) :
          Id (ForInStep _))).run := by
  unfold Ix.Cert.MultiStark.AdmissionSpec.computeAffines
  change (forIn [0:nodes.size] (Array.mkEmpty nodes.size) fun k acc =>
    (pure (ForInStep.yield (acc.push (computeAffinesStep nodes b k acc))) :
      Id (ForInStep _))).run = _
  rw [forIn_range0_eq_list_range, List.range_eq_range']

/-- Every entry of `computeAffines` is the step at that node over the final array. -/
private theorem computeAffines_get (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (b : Bool) :
    (Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes b).size = nodes.size ∧
      ∀ j < nodes.size, (Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes b)[j]? =
        some (computeAffinesStep nodes b j (Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes b)) := by
  rw [computeAffines_eq_forIn]
  obtain ⟨hsz, -, hget⟩ := computeAffines_range'_get nodes b nodes.size 0
    (Array.mkEmpty nodes.size) (by simp) (by omega)
  exact ⟨hsz, fun j hj => hget j (Nat.zero_le _) hj⟩

/-! #### Kernel-fast on-demand affine evaluation

`affNode nt fuel j` recomputes `computeAffines … true` at node `j` by recursing into its operands
(up to `fuel` levels) instead of filling the whole array, so the kernel only evaluates the small
expression a lookup's channel argument depends on. -/

/-- `computeAffines … true` at node `j`, evaluated on demand. -/
def affNode (nt : BinTrie Ix.Cert.MultiStark.AdmissionSpec.NodeView) :
    Nat → Nat → Option (Option Ix.Cert.MultiStark.AdmissionSpec.Affine)
  | 0, _ => none
  | fuel + 1, j =>
    match nt.get j with
    | none => none
    | some nd =>
      match nd with
      | .const c => some (some (Ix.Cert.MultiStark.AdmissionSpec.Affine.constant c))
      | .var col =>
        some (if col.source == .main then
          if !col.next then some (Ix.Cert.MultiStark.AdmissionSpec.Affine.mainCur col.index)
          else some (Ix.Cert.MultiStark.AdmissionSpec.Affine.mainNext col.index)
        else none)
      | .publicInput _ | .isFirstRow | .isLastRow | .isTransition => some none
      | .neg x =>
        if x < j then (affNode nt fuel x).map (·.map Ix.Cert.MultiStark.AdmissionSpec.Affine.neg)
        else some none
      | .add x y =>
        if x < j && y < j then
          match affNode nt fuel x, affNode nt fuel y with
          | some ox, some oy =>
            some (match ox, oy with
              | some l, some r => some (l.add r)
              | _, _ => none)
          | _, _ => none
        else some none
      | .sub x y =>
        if x < j && y < j then
          match affNode nt fuel x, affNode nt fuel y with
          | some ox, some oy =>
            some (match ox, oy with
              | some l, some r => some (l.sub r)
              | _, _ => none)
          | _, _ => none
        else some none
      | .mul x y =>
        if x < j && y < j then
          match affNode nt fuel x, affNode nt fuel y with
          | some ox, some oy =>
            some (match ox, oy with
              | some l, some r =>
                match l.asConst?, r.asConst? with
                | some c, _ => some (r.scale c)
                | _, some c => some (l.scale c)
                | none, none => none
              | _, _ => none)
          | _, _ => none
        else some none

/-- **Soundness of `affNode`** against `computeAffines … true`. -/
theorem affNode_sound (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (hn : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) :
    ∀ fuel j o, affNode (braunTrie nodes.toList) fuel j = some o →
      j < nodes.size ∧ o = (Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes true)[j]?.join := by
  obtain ⟨hsz, hget⟩ := computeAffines_get nodes true
  intro fuel
  induction fuel with
  | zero => intro j o h; simp [affNode] at h
  | succ fuel ih =>
    intro j o h
    unfold affNode at h
    rw [get_braunTrie _ hn, Array.getElem?_toList] at h
    cases hnd : nodes[j]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      have hlt : j < nodes.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (by omega)] at hnd
        cases hnd
      have hnd' : nodes[j]! = nd := by
        rw [getElem!_pos nodes j hlt]
        rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hnd
        exact hnd
      refine ⟨hlt, ?_⟩
      rw [hget j hlt, Option.join_some]
      unfold computeAffinesStep
      rw [hnd']
      set res := Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes true
      have hchild : ∀ x ox, affNode (braunTrie nodes.toList) fuel x = some ox → ox = res[x]! := by
        intro x ox hx
        obtain ⟨hxl, hok⟩ := ih x ox hx
        rw [bang_eq_join (by rw [hsz]; exact hxl)]
        exact hok
      cases nd with
      | const c => simp only [Option.some.injEq] at h; exact h.symm
      | var col => simp only [Option.some.injEq] at h; subst h; simp
      | publicInput _ => simp only [Option.some.injEq] at h; exact h.symm
      | isFirstRow => simp only [Option.some.injEq] at h; exact h.symm
      | isLastRow => simp only [Option.some.injEq] at h; exact h.symm
      | isTransition => simp only [Option.some.injEq] at h; exact h.symm
      | neg x =>
        by_cases hx : x < j
        · simp only [hx, ↓reduceIte] at h ⊢
          cases hxa : affNode (braunTrie nodes.toList) fuel x with
          | none => simp [hxa] at h
          | some ox =>
            simp only [hxa, Option.map_some, Option.some.injEq] at h
            rw [← h, hchild x ox hxa]
        · simp only [hx, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
      | add x y =>
        by_cases hxy : x < j ∧ y < j
        · simp only [hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte] at h ⊢
          cases hxa : affNode (braunTrie nodes.toList) fuel x with
          | none => simp [hxa] at h
          | some ox =>
            cases hyb : affNode (braunTrie nodes.toList) fuel y with
            | none => simp [hxa, hyb] at h
            | some oy =>
              simp only [hxa, hyb, Option.some.injEq] at h
              rw [← h, hchild x ox hxa, hchild y oy hyb]
        · have hf : (decide (x < j) && decide (y < j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
      | sub x y =>
        by_cases hxy : x < j ∧ y < j
        · simp only [hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte] at h ⊢
          cases hxa : affNode (braunTrie nodes.toList) fuel x with
          | none => simp [hxa] at h
          | some ox =>
            cases hyb : affNode (braunTrie nodes.toList) fuel y with
            | none => simp [hxa, hyb] at h
            | some oy =>
              simp only [hxa, hyb, Option.some.injEq] at h
              rw [← h, hchild x ox hxa, hchild y oy hyb]
        · have hf : (decide (x < j) && decide (y < j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
      | mul x y =>
        by_cases hxy : x < j ∧ y < j
        · simp only [hxy.1, hxy.2, decide_true, Bool.and_self, ↓reduceIte] at h ⊢
          cases hxa : affNode (braunTrie nodes.toList) fuel x with
          | none => simp [hxa] at h
          | some ox =>
            cases hyb : affNode (braunTrie nodes.toList) fuel y with
            | none => simp [hxa, hyb] at h
            | some oy =>
              simp only [hxa, hyb, Option.some.injEq] at h
              rw [← h, hchild x ox hxa, hchild y oy hyb]
        · have hf : (decide (x < j) && decide (y < j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm

/-- Depth budget for `affNode` on a lookup's channel argument. -/
abbrev AFF_FUEL : Nat := 64

/-- On-demand evaluation shows node `j`'s affine form is not the constant `MEMSEG_CHANNEL`. -/
def chanNotMemseg (nt : BinTrie Ix.Cert.MultiStark.AdmissionSpec.NodeView) (j : Nat) : Bool :=
  match affNode nt AFF_FUEL j with
  | some o =>
    o.bind Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst? !=
      some Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL
  | none => false

theorem chanNotMemseg_sound (nodes : Array Ix.Cert.MultiStark.AdmissionSpec.NodeView)
    (hn : nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH) {j : Nat}
    (h : chanNotMemseg (braunTrie nodes.toList) j = true) :
    ((Ix.Cert.MultiStark.AdmissionSpec.computeAffines nodes true)[j]?.join).bind
      Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst? ≠
      some Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL := by
  unfold chanNotMemseg at h
  cases ho : affNode (braunTrie nodes.toList) AFF_FUEL j with
  | none => simp [ho] at h
  | some o =>
    obtain ⟨-, heq⟩ := affNode_sound nodes hn AFF_FUEL j o ho
    simp only [ho, bne_iff_ne, ne_eq] at h
    rw [← heq]
    exact h

/-- The per-node admission view (`Pinned.KeyCircuit.toAdmissionView`), as a plain function. -/
def nodeViewOf (n : Node Goldilocks) : Ix.Cert.MultiStark.AdmissionSpec.NodeView :=
  match n with
  | .const v => .const v.toNat
  | .var col =>
    let sv : Ix.Cert.MultiStark.AdmissionSpec.ColSourceView := match col.source with
      | .preprocessed => .preprocessed
      | .main => .main
      | .stage2 => .stage2
    .var ⟨sv, col.next, col.index⟩
  | .pub idx => .publicInput idx
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

/-- `List.map` form of the admission view's nodes (`Array.map` is well-founded recursion,
which the kernel unfolds poorly on large arrays). -/
theorem toAdmissionView_nodes_toList (kc : KeyCircuit) :
    (Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView kc).nodes.toList =
      kc.graph.nodes.toList.map nodeViewOf := by
  simp only [Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView, Array.toList_map]
  congr 1

/-- `O(L · log N)` kernel check certifying that `kc` has no arity-3 `MEMSEG` lookup, so
`Pinned.keyCircuitMemsegWidth? kc = none` without running `computeAffines` in the kernel. -/
def noMemsegTagFast (kc : KeyCircuit) : Bool :=
  if kc.preprocessedHeight != 0 || kc.graph.lookups.toList.length < 3 ||
     kc.graph.zeros.toList.isEmpty then
    true
  else
    let nodesV := kc.graph.nodes.toList.map nodeViewOf
    if decide (nodesV.length ≤ 2 ^ BIN_TRIE_DEPTH) then
      let nt := braunTrie nodesV
      kc.graph.lookups.toList.all fun lk =>
        if lk.args.toList.length != 3 then true
        else match lk.args.toList with
          | a0 :: _ => chanNotMemseg nt a0
          | [] => true
    else
      false

private theorem forIn_id_none_of_yield {α β : Type} (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (h : ∀ a ∈ l, f a init = pure (.yield init)) :
    forIn l init f = pure init := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, h a List.mem_cons_self, pure_bind]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Per-circuit `BinTrie` shortcut for `keyCircuitMemsegWidth? = none`:**
avoids running `computeAffines` (`O(N^2)` in the Lean kernel) on non-ROM circuits. -/
theorem keyCircuitMemsegWidth_none_of_fast {kc : KeyCircuit}
    (h : noMemsegTagFast kc = true) :
    Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none := by
  unfold Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth?
    Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth?
  unfold noMemsegTagFast at h
  rw [← toAdmissionView_nodes_toList kc] at h
  set cv := Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView kc with hcv
  by_cases hfast : (kc.preprocessedHeight != 0 || kc.graph.lookups.toList.length < 3 ||
      kc.graph.zeros.toList.isEmpty) = true
  · have hfast' : (cv.preprocessedHeight != 0 ||
        cv.lookups.size < 3 || cv.zeros.isEmpty) = true := by
      simpa [cv, Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView, Array.isEmpty_iff,
        List.isEmpty_iff] using hfast
    simp [hfast']
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hcap
    have hnodes : cv.nodes.toList.length ≤ 2 ^ BIN_TRIE_DEPTH := of_decide_eq_true hcap
    have hfast' : (cv.preprocessedHeight != 0 ||
        cv.lookups.size < 3 || cv.zeros.isEmpty) = false := by
      simpa [cv, Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView, Array.isEmpty_iff,
        List.isEmpty_iff] using Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte]
    have hall := List.all_eq_true.mp h
    have hloop : ∀ lk ∈ cv.lookups.toList, lk.args.size ≠ 3 ∨
        (((Ix.Cert.MultiStark.AdmissionSpec.computeAffines cv.nodes true)[lk.args[0]!]?.join).bind
          Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst?) ≠
          some Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL := by
      intro lk hlkMem
      simp only [cv, Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView, Array.toList_map,
        List.mem_map] at hlkMem
      obtain ⟨klk, hklkMem, rfl⟩ := hlkMem
      have hk := hall klk hklkMem
      by_cases h3 : klk.args.size = 3
      · right
        have h3l : klk.args.toList.length = 3 := by simpa using h3
        simp only [h3l, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hk
        cases hlist : klk.args.toList with
        | nil => simp [hlist] at h3l
        | cons a0 rest =>
          simp only [hlist] at hk
          have ha0_eq : klk.args[0]! = a0 := by
            have h0 : klk.args[0]? = some a0 := by
              rw [← Array.getElem?_toList, hlist]; rfl
            have hlt0 : 0 < klk.args.size := by omega
            rw [getElem!_pos klk.args 0 hlt0]
            rw [Array.getElem?_eq_getElem hlt0, Option.some.injEq] at h0
            exact h0
          have hch := chanNotMemseg_sound cv.nodes hnodes hk
          simpa [ha0_eq] using hch
      · left
        exact h3
    dsimp only [Id.run]
    rw [← Array.forIn_toList, forIn_id_none_of_yield]
    · simp only [pure_bind]; rfl
    · intro lk hlk
      have hcond := hloop lk hlk
      by_cases h3 : lk.args.size = 3
      · have hne : (((Ix.Cert.MultiStark.AdmissionSpec.computeAffines cv.nodes true)[lk.args[0]!]?.join).bind
            Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst?) ≠
            some Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL := by
          rcases hcond with hbad | hok
          · exact absurd h3 hbad
          · exact hok
        simp only [h3, beq_self_eq_true, ↓reduceIte]
        cases hch : ((Ix.Cert.MultiStark.AdmissionSpec.computeAffines cv.nodes true)[lk.args[0]!]?.join).bind
            Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst? with
        | none => rfl
        | some chv =>
          cases ((Ix.Cert.MultiStark.AdmissionSpec.computeAffines cv.nodes true)[lk.args[1]!]?.join).bind
              Ix.Cert.MultiStark.AdmissionSpec.Affine.asConst? with
          | none => rfl
          | some wv =>
            have hchNe : chv ≠ Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL := by
              intro heq; subst heq; exact hne hch
            have hbf : (chv == Ix.Cert.MultiStark.AdmissionSpec.MEMSEG_CHANNEL) = false :=
              beq_false_of_ne hchNe
            simp [hbf]
      · have h3f : (lk.args.size == 3) = false := beq_false_of_ne h3
        simp [h3f]

/-- Per-circuit `keyRomWidths` subset theorem: if every circuit of `key` either has
`keyCircuitMemsegWidth? kc = none` or `some w` with `w ∈ romWidths`, then every width in
`(keyRomWidths key).toList` lies in `romWidths`. -/
theorem keyRomWidths_subset_of_perCircuit {key : Key} {romWidths : List Nat}
    (hall : ∀ kc ∈ key.circuits.toList,
      Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none ∨
        ∃ w ∈ romWidths, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some w) :
    ∀ w ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths key).toList, w ∈ romWidths := by
  unfold Ix.Cert.MultiStark.Pinned.keyRomWidths
  rw [← Array.foldl_toList]
  suffices ∀ (cs : List KeyCircuit) (acc : Array Nat),
      (∀ w ∈ acc.toList, w ∈ romWidths) →
      (∀ kc ∈ cs,
        Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none ∨
          ∃ w ∈ romWidths, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some w) →
      ∀ w ∈ (cs.foldl (init := acc) fun out c =>
        match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
        | some w => if out.contains w then out else out.push w
        | none => out).toList, w ∈ romWidths from
    this key.circuits.toList #[] (fun _ h => by simp at h) hall
  intro cs
  induction cs with
  | nil => intro acc hacc _; exact hacc
  | cons c rest ih =>
    intro acc hacc hcs
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun kc hkc => hcs kc (List.mem_cons_of_mem _ hkc))
    rcases hcs c List.mem_cons_self with hnone | ⟨w0, hw0, hsome⟩
    · simp only [hnone]; exact hacc
    · simp only [hsome]
      split_ifs
      · exact hacc
      · intro w hw
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hacc w hw
        · exact hw0

/-! ## Section 3: Closed Key-Link Bundle & `ProgramLink` / `IxVMLink` Assembly -/

/-- Plan-only static checks decoupled from `key` (the plan half of `FormalKey.planKeyCheck`). -/
def planOnlyCheck {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan source id) : Bool :=
  decide (Aiur.Tiling.Grouped.circuitNames plan).Nodup &&
  (Aiur.Tiling.Grouped.allChips plan).all
    (fun c => c.memory.all fun m => decide (m.value.words.length < 2 ^ 63)) &&
  (Aiur.Tiling.Grouped.allChips plan).all Aiur.Tiling.Bridge.checkChipEnables

theorem planOnlyCheck_sound {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    {plan : Aiur.Optimized.Grouping.Plan source id}
    (h : planOnlyCheck plan = true) :
    (Aiur.Tiling.Grouped.circuitNames plan).Nodup ∧
    (∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63) ∧
    (∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true) := by
  simp only [planOnlyCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Extract `planOnlyCheck` directly from `FormalKey.planKeyCheck`. -/
theorem planOnlyCheck_of_planKeyCheck {source : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {key : Key}
    {plan : Aiur.Optimized.Grouping.Plan source id} {romWidths : List Nat} {romBase : Nat}
    (h : planKeyCheck key plan romWidths romBase = true) :
    planOnlyCheck plan = true := by
  simp only [planKeyCheck, planOnlyCheck, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩

/-- **Closed Key-Link Certificate (`ClosedKeyLinkCert`):**
packages every key-side theorem proved purely inside the Lean 4 kernel on the sharded package
circuits (`recursion`, `aggregation`, `aggregation-c`, `ixvm-a`) with ZERO hypotheses and ZERO
`formalKeyOf` / `FixedKeygen.fixedRoot` / `compileCircuit` / `retune` execution. -/
structure ClosedKeyLinkCert
    (key : Key) (sys : System Goldilocks Digest)
    (inputs : List (CircuitInput Fp))
    (romWidths : List Nat) (nFn nTbl : Nat) : Prop where
  toPinnedSystem : key.toPinnedSystem = some sys
  prepIndicesEq : key.preprocessedIndices = prepIndices key.circuits
  semLowering : KeyGraphSemLowering key (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3))
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  keyRom : ∀ w ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths key).toList, w ∈ romWidths
  romLanes : ∀ (j : Nat) (hj : j < romWidths.length),
    Aiur.MultiStarkBridge.romLayoutLanes .vectorized romWidths[j] ≤
      Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight (key.circuits.getD (nFn + nTbl + j) default)

/-- **Full `ProgramLink` Assembly from `ClosedKeyLinkCert` (`W7` / `G4`):**
constructs a complete `ProgramLink source entry key sys T entryIdx argsOf wordsOf` (with
`L.result = R.result` and exact certificate identity `(⟨L.id, L.cert⟩ = ⟨id, cert⟩)`) directly
from a kernel-checked `ClosedKeyLinkCert` + `planOnlyCheck` + `fixedMapsOf` + `fixedTablesCheck` +
`RootFactsOf`, completely retiring `formalKeyOf` and native `ShippedLinkGate.ok` key checking. -/
theorem programLink_of_closedKeyCert
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    {Pub : Type} {argsOf : Pub → List (Aiur.SourceValue Fp)} {wordsOf : Pub → List Fp}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (R : RootFactsOf cert (callableIndexOf (certBytecodeOf cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  have hlowEq : loweredOfCert cert (callableIndexOf (certBytecodeOf cert ex)) fixedMaps romWidths =
      inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3) := by
    unfold loweredOfCert
    rw [Ix.Cert.MultiStark.FormalKey.lowerFullSystem_eq_map_lowerInput, hinputs]
  have hsemLowering : KeyGraphSemLowering key
      (loweredOfCert cert (callableIndexOf (certBytecodeOf cert ex)) fixedMaps romWidths) := by
    rw [hlowEq]
    exact C.semLowering
  have hsem := keyGraphSem_of_semLowering hsemLowering C.toPinnedSystem
  obtain ⟨hnames, hmemWidth, henables⟩ := planOnlyCheck_sound hplan
  have hfmEq := Ix.Cert.MultiStark.FormalKey.fixedMapsOf_ok hfm
  unfold fixedTablesCheck at hft
  rw [Bool.and_eq_true] at hft
  have hfix : Ix.Cert.MultiStark.FormalKey.FixedTableSem sys T
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex))
      (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
        (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2) := by
    have hsrc : fixedSourceOf ZMod.val (certBytecodeOf cert ex) =
        Ix.Cert.MultiStark.FixedTables.Source.ofBytecode (natView ZMod.val (certBytecodeOf cert ex)) :=
      Ix.Cert.MultiStark.FormalKey.fixedSourceOf_eq_natView ZMod.val (certBytecodeOf cert ex)
    dsimp only [T]
    rw [hsrc, hfmEq, ← Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView ZMod.val]
    refine fixedTableSem_of_semLowering (b := natView ZMod.val (certBytecodeOf cert ex))
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (by
        rw [Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView, ← hfmEq]
        exact hsemLowering)
      C.prepIndicesEq C.toPinnedSystem (by rw [← hsrc]; exact hft.1)
      (by rw [Ix.Cert.MultiStark.FormalKey.natView_functions_length, ← hsrc]; exact hft.2)
  refine ⟨{
    id := id
    cert := cert
    callableId := callableIndexOf (certBytecodeOf cert ex)
    idOk := fun x n h => Ix.Cert.MultiStark.FormalKey.buildIdOf_ok (hid ▸ h)
    fixedMaps := fixedMaps
    romWidths := romWidths
    names := hnames
    romNodup := C.romNodup
    romWidthsLt := C.romWidthsLt
    memWidth := hmemWidth
    enables := henables
    keyRom := C.keyRom
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := fun j hj => by
      have := C.romLanes j hj
      rwa [← hnFn, ← hnTbl] at this
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩

/-- Unit-result tuple-ABI `ProgramLink` from `ClosedKeyLinkCert` + `rootChecksOfB`. -/
theorem programLink_unit_of_closedKeyCert
    {source : Aiur.Generic.Source Fp} {entry : String} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (hchk : rootChecksOfB cert widths (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source entry key sys T entryIdx
      (tupleArgs (widths := widths)) (tupleWords (widths := widths)),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hchk
  exact programLink_of_closedKeyCert C hid hfm hnFn hnTbl hinputs hplan hft
    (rootFactsOf_of_checks (rootChecksOfB_spec hchk))

/-- Specialization for **`recursion`** (`MultiStark::verify_multi_stark_proof`, `[8, 8]` tuple ABI). -/
theorem recursionLink_of_closedKeyCert
    {id : String → Except String Nat} {cert : CompiledCertOf recursionSource recursionEntry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (hchk : rootChecksOfB cert [8, 8]
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) recursionEntryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf recursionSource recursionEntry i) = ⟨id, cert⟩ :=
  programLink_unit_of_closedKeyCert C hid hfm hnFn hnTbl hinputs hplan hft hchk

/-- Specialization for **`aggregation`** (`MultiStark::ix_aggr`, `[8, 8]` tuple ABI). -/
theorem aggrLink_of_closedKeyCert
    {id : String → Except String Nat} {cert : CompiledCertOf aggrSource aggrEntry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (hchk : rootChecksOfB cert [8, 8]
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) aggrEntryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink aggrSource aggrEntry key sys T aggrEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf aggrSource aggrEntry i) = ⟨id, cert⟩ :=
  programLink_unit_of_closedKeyCert C hid hfm hnFn hnTbl hinputs hplan hft hchk

/-- Specialization for **`aggregation-c`** (any fixed-IxVM-key `source` at `aggrEntry`, `[8, 8]`
tuple ABI, constructing exact `DigestLink` with `L.result = .tuple []` and exact cert identity). -/
theorem fixedAggrLink_of_closedKeyCert
    {source : Aiur.Generic.Source Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source aggrEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (hchk : rootChecksOfB cert [8, 8]
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source aggrEntry key sys T entryIdx
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source aggrEntry i) = ⟨id, cert⟩ :=
  programLink_unit_of_closedKeyCert C hid hfm hnFn hnTbl hinputs hplan hft hchk

/-- **Full `IxVMLink` Assembly from `ClosedKeyLinkCert` (`W7` / `G4` for `ixvm-a`):**
constructs `Ix.Cert.IxVMBridge.IxVMLink key sys T entryIndex` directly from a kernel-checked
`ClosedKeyLinkCert` + `planOnlyCheck` + `fixedMapsOf` + `fixedTablesCheck` + `RootFacts`. -/
theorem ixvmLink_of_closedKeyCert
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM_A.F}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
    (hfm : fixedMapsOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan
      fixedMaps romWidths 2 true .vectorized = inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) = true)
    (R : Ix.Cert.IxVMBridge.RootFacts cert
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables
    Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex) := by
  intro T
  have hlowEq : Ix.Cert.IxVMBridge.loweredOf cert
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) fixedMaps romWidths =
      inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3) := by
    unfold Ix.Cert.IxVMBridge.loweredOf
    rw [Ix.Cert.MultiStark.FormalKey.lowerFullSystem_eq_map_lowerInput, hinputs]
  have hsemLowering : KeyGraphSemLowering key
      (Ix.Cert.IxVMBridge.loweredOf cert
        (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) fixedMaps romWidths) := by
    rw [hlowEq]
    exact C.semLowering
  have hsem := keyGraphSem_of_semLowering hsemLowering C.toPinnedSystem
  obtain ⟨hnames, hmemWidth, henables⟩ := planOnlyCheck_sound hplan
  have hfmEq := Ix.Cert.MultiStark.FormalKey.fixedMapsOf_ok hfm
  unfold fixedTablesCheck at hft
  rw [Bool.and_eq_true] at hft
  have hfix : Ix.Cert.MultiStark.FormalKey.FixedTableSem sys T
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
        (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2) := by
    have hsrc : fixedSourceOf ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex) =
        Ix.Cert.MultiStark.FixedTables.Source.ofBytecode
          (natView ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) :=
      Ix.Cert.MultiStark.FormalKey.fixedSourceOf_eq_natView ZMod.val
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)
    dsimp only [T]
    rw [hsrc, hfmEq, ← Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView ZMod.val]
    refine fixedTableSem_of_semLowering
      (b := natView ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (by
        rw [Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView, ← hfmEq]
        exact hsemLowering)
      C.prepIndicesEq C.toPinnedSystem (by rw [← hsrc]; exact hft.1)
      (by rw [Ix.Cert.MultiStark.FormalKey.natView_functions_length, ← hsrc]; exact hft.2)
  exact ⟨{
    id := id
    cert := cert
    callableId := callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)
    idOk := fun x n h => Ix.Cert.MultiStark.FormalKey.buildIdOf_ok (hid ▸ h)
    fixedMaps := fixedMaps
    romWidths := romWidths
    names := hnames
    romNodup := C.romNodup
    romWidthsLt := C.romWidthsLt
    memWidth := hmemWidth
    enables := henables
    keyRom := C.keyRom
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := fun j hj => by
      have := C.romLanes j hj
      rwa [← hnFn, ← hnTbl] at this
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }⟩

/-- **`ixvm-a` `IxVMLink` from `ClosedKeyLinkCert` + `Ix.Cert.IxVMBridge.rootChecksB`.** -/
theorem ixvmLink_of_closedKeyCert_and_rootChecks
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM_A.F}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl : Nat}
    (C : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl)
    (hid : id = buildIdOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
    (hfm : fixedMapsOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan
      fixedMaps romWidths 2 true .vectorized = inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) = true)
    (hchk : Ix.Cert.IxVMBridge.rootChecksB cert
      (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables
    Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex) := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hchk
  exact ixvmLink_of_closedKeyCert C hid hfm hnFn hnTbl hinputs hplan hft
    (Ix.Cert.IxVMBridge.rootFacts_of_checks (Ix.Cert.IxVMBridge.rootChecksB_spec hchk))

/-! ## Section 4: C2-A Plug-In Hooks (`NatBlake3Cert` + `KeyStructuralCert`) -/

/-- **C2-A `NatBlake3Cert` plug-in hook:** pure-Lean BLAKE3 digest equality for encoded key bytes.
Directly discharged by `NatBlake3Cert.blake3Pure_hash_of_root_node` / `blake3Pure_hash_of_single_chunk`. -/
def KeyDigestProof (vkBytes expectedDigest : ByteArray) : Prop :=
  (Blake3.Pure.hash vkBytes).val.data = expectedDigest.data

/-- Lift `KeyDigestProof` to `Address.blake3Pure` equality. -/
theorem address_blake3Pure_of_keyDigestProof {vkBytes expectedDigest : ByteArray}
    (h : KeyDigestProof vkBytes expectedDigest) :
    Address.blake3Pure vkBytes = ⟨expectedDigest⟩ := by
  exact congrArg Address.mk (ByteArray.ext h)

/-- **C2-A `KeyStructuralCert` plug-in hook:** exact structural validity bundle matching
`Ix.Cert.ProgramBridge.KeyStructuralCert.KeyStructuralFacts`. -/
structure KeyStructuralFacts (key : Key) (sys : System Goldilocks Digest)
    (claimLen : Nat) : Prop where
  decodeEq : decodeKey (encodeKey key) = some key
  toPinnedSystemEq : key.toPinnedSystem = some sys
  wireOk : key.wireOk = true
  keyCheck : key.check = true
  pinnedSysOk : Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk
    (Ix.Cert.MultiStark.Pinned.aiurProfile key) .binary sys false true = true
  pinnedGateOk : Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk
    (Ix.Cert.MultiStark.Pinned.aiurProfile key) sys = true
  keyOk : Ix.Cert.MultiStark.Pinned.keyOk key = true
  keyedBaseOk : Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true
  keyedPlainOk : Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true
  tensorKeyOk : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk sys 3 = true
  programKeyBoundsOk : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (encodeKey key) = true
  claimLenOk : Ix.Cert.MultiStark.KeyBounds.claimLenOk key claimLen = true
  verifyTimeKeyOnly : verifyTimeKeyOnlyCheck claimLen (encodeKey key) = true

/-- **Combined C2-A + C2-B Authenticated Closed Key Certificate:**
pairs a C2-B `ClosedKeyLinkCert` with C2-A's `NatBlake3Cert` digest proof and
`KeyStructuralCert` structural validity bundle. -/
structure ClosedAuthenticatedKeyCert
    (key : Key) (sys : System Goldilocks Digest)
    (inputs : List (CircuitInput Fp))
    (romWidths : List Nat) (nFn nTbl claimLen : Nat)
    (expectedVkDigest : ByteArray) : Prop where
  linkCert : ClosedKeyLinkCert key sys inputs romWidths nFn nTbl
  digestProof : KeyDigestProof (encodeKey key) expectedVkDigest
  structural : KeyStructuralFacts key sys claimLen

/-- Compose a `ClosedAuthenticatedKeyCert` into an authenticated unit-result `ProgramLink`:
delivers BOTH the closed `ProgramLink` (with `L.result = .tuple []` and exact cert equality) AND
raw-bytes BLAKE3 digest + `decodeKey` + `verifyTimeKeyOnlyCheck` + `Pinned.keyOk` facts. -/
theorem authenticated_programLink_of_closedCert
    {source : Aiur.Generic.Source Fp} {entry : String} {widths : List ℕ}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl claimLen : Nat} {expectedVkDigest : ByteArray}
    (A : ClosedAuthenticatedKeyCert key sys inputs romWidths nFn nTbl claimLen expectedVkDigest)
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hfm : fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (certBytecodeOf cert ex)) cert.plan fixedMaps romWidths 2 true .vectorized =
      inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (certBytecodeOf cert ex)) = true)
    (hchk : rootChecksOfB cert widths (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    Address.blake3Pure (encodeKey key) = ⟨expectedVkDigest⟩ ∧
    KeyStructuralFacts key sys claimLen ∧
    ∃ L : ProgramLink source entry key sys T entryIdx
      (tupleArgs (widths := widths)) (tupleWords (widths := widths)),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ :=
  ⟨address_blake3Pure_of_keyDigestProof A.digestProof, A.structural,
    programLink_unit_of_closedKeyCert A.linkCert hid hfm hnFn hnTbl hinputs hplan hft hchk⟩

/-- Compose a `ClosedAuthenticatedKeyCert` into an authenticated `IxVMLink` (`ixvm-a`). -/
theorem authenticated_ixvmLink_of_closedCert
    {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM_A.F}
    {key : Key} {sys : System Goldilocks Digest}
    {inputs : List (CircuitInput Fp)} {fixedMaps : List FixedMapMeta}
    {romWidths : List Nat} {nFn nTbl claimLen : Nat} {expectedVkDigest : ByteArray}
    (A : ClosedAuthenticatedKeyCert key sys inputs romWidths nFn nTbl claimLen expectedVkDigest)
    (hid : id = buildIdOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
    (hfm : fixedMapsOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex) = .ok fixedMaps)
    (hnFn : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan).length = nFn)
    (hnTbl : (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = nTbl)
    (hinputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) cert.plan
      fixedMaps romWidths 2 true .vectorized = inputs)
    (hplan : planOnlyCheck cert.plan = true)
    (hft : fixedTablesCheck (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)) = true)
    (hchk : Ix.Cert.IxVMBridge.rootChecksB cert
      (Ix.Cert.IxVMBridge.callableIndexFast (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables
    Address.blake3Pure (encodeKey key) = ⟨expectedVkDigest⟩ ∧
    KeyStructuralFacts key sys claimLen ∧
    Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex) :=
  ⟨address_blake3Pure_of_keyDigestProof A.digestProof, A.structural,
    ixvmLink_of_closedKeyCert_and_rootChecks A.linkCert hid hfm hnFn hnTbl hinputs hplan hft
      hchk⟩

/-! ## Section 5: Offline `O(|circuit|)` Semantic Certificate Emitter (Untrusted Producer) -/

section Emitter

open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.ProgramBridge.CircuitCert (compileExprWithHint)

private def compileExprsWithHintSem (mainWidth prepWidth : Nat) (ctx : Context) :
    List (AirExpr Fp) → Interner Fp → Except String (Interner Fp × List (Nat × ExprHint))
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, id, h) ← compileExprWithHint mainWidth prepWidth ctx e s
    let (s, rest) ← compileExprsWithHintSem mainWidth prepWidth ctx es s
    pure (s, (id, h) :: rest)

private def compileLookupsWithHintSem (mainWidth prepWidth : Nat) :
    List (AirLookup Fp) → Interner Fp → Except String (Interner Fp × List (Nat × List Nat × LookupCert))
  | [], s => .ok (s, [])
  | l :: ls, s => do
    let (s, m, hm) ← compileExprWithHint mainWidth prepWidth .lookup l.multiplicity.ofOps s
    let (s, as) ← compileExprsWithHintSem mainWidth prepWidth .lookup (l.args.map AirExpr.ofOps) s
    let (s, rest) ← compileLookupsWithHintSem mainWidth prepWidth ls s
    pure (s, (m, as.map Prod.fst, ⟨hm, as.map Prod.snd⟩) :: rest)

private def compileZerosWithHintSem (mainWidth prepWidth : Nat) :
    List (AirExpr Fp) → Interner Fp → Except String (Interner Fp × List (Option Nat × Nat × ExprHint))
  | [], s => .ok (s, [])
  | e :: es, s => do
    let (s, r, h) ← compileExprWithHint mainWidth prepWidth .base e.ofOps s
    let root ← rootOf s r
    let (s, rest) ← compileZerosWithHintSem mainWidth prepWidth es s
    pure (s, (root, r, h) :: rest)

/-- **Offline `O(|circuit|)` per-circuit semantic certificate emitter:**
given `(inp, kc)`, emits a `CircuitSemCert` pairing every constraint of `inp` with its `ExprHint`
and matching every key lookup in `kc.graph.lookups` bijectively to an unused index in `inp.lookups`
(handling duplicate lookups cleanly), and fails closed unless
`checkCircuitSemInputFast kc inp cert = true`. -/
def emitCircuitSemCert (inp : CircuitInput Fp) (kc : KeyCircuit) :
    Except String CircuitSemCert := do
  let (s, lks) ← compileLookupsWithHintSem inp.mainWidth inp.preprocessed.width inp.lookups Interner.empty
  let (_s, zinfo) ← compileZerosWithHintSem inp.mainWidth inp.preprocessed.width inp.constraints s
  let mut zeroPos : Std.HashMap Nat Nat := {}
  for h : j in [:kc.graph.zeros.size] do
    zeroPos := zeroPos.insert kc.graph.zeros[j] j
  let mut ccertsRev : List ConstraintCert := []
  for (root?, r, hint) in zinfo do
    match root? with
    | none => ccertsRev := .constZero r hint :: ccertsRev
    | some z =>
      match zeroPos[z]? with
      | some idx => ccertsRev := .zeroIdx idx hint :: ccertsRev
      | none => throw s!"zero node {z} not found in kc.graph.zeros"
  let ccerts := ccertsRev.reverse
  -- Group compiled input lookup indices by `(multNode, argNodes)` so duplicate lookups get
  -- distinct input indices (strict bijection on `0 .. inp.lookups.length - 1`).
  let mut buckets : Std.HashMap (Nat × List Nat) (List (Nat × LookupCert)) := {}
  for ((m, argIds, lc), inpIdx) in lks.zipIdx do
    let key := (m, argIds)
    buckets := buckets.insert key (buckets.getD key [] ++ [(inpIdx, lc)])
  let mut lcertsRev : List (Nat × LookupCert) := []
  for klk in kc.graph.lookups do
    let key := (klk.multiplicity, klk.args.toList)
    match buckets.getD key [] with
    | [] => throw s!"key lookup {key} not matched to any unused input lookup in {inp.name}"
    | entry :: rest =>
      buckets := buckets.insert key rest
      lcertsRev := entry :: lcertsRev
  let lcerts := lcertsRev.reverse
  -- Explicit positions for the kernel's coverage checks (`zerosCoveredB`, `permBijectionFast`).
  let mut zeroPosArr : Array (Option Nat) := Array.replicate kc.graph.zeros.size none
  for (cc, p) in ccerts.zipIdx do
    if let .zeroIdx idx _ := cc then
      if idx < zeroPosArr.size then zeroPosArr := zeroPosArr.set! idx (some p)
  let zeroPosList ← zeroPosArr.toList.mapM fun
    | some p => pure p
    | none => throw s!"zero index not covered by any constraint in {inp.name}"
  let mut invArr : Array (Option Nat) := Array.replicate inp.lookups.length none
  for ((idx, _), p) in lcerts.zipIdx do
    if idx < invArr.size then invArr := invArr.set! idx (some p)
  let lookupInvList ← invArr.toList.mapM fun
    | some p => pure p
    | none => throw s!"input lookup not matched by any key lookup in {inp.name}"
  let cert : CircuitSemCert := ⟨ccerts, lcerts, zeroPosList, lookupInvList⟩
  unless checkCircuitSemInputFast kc inp cert do
    throw s!"emitted CircuitSemCert failed checkCircuitSemInputFast on {inp.name}"
  pure cert

end Emitter

/-! ## Section 5b: Compact Transparent DSL for Sharded Certificate Modules -/

namespace DSL

abbrev nc (n : Nat) : Node Goldilocks := .const (Goldilocks.ofNat n)
abbrev vm (c : Nat) : Node Goldilocks := .var ⟨.main, false, c⟩
abbrev vn (c : Nat) : Node Goldilocks := .var ⟨.main, true, c⟩
abbrev vp (c : Nat) : Node Goldilocks := .var ⟨.preprocessed, false, c⟩
abbrev vpn (c : Nat) : Node Goldilocks := .var ⟨.preprocessed, true, c⟩
abbrev vs (c : Nat) : Node Goldilocks := .var ⟨.stage2, false, c⟩
abbrev vsn (c : Nat) : Node Goldilocks := .var ⟨.stage2, true, c⟩
abbrev np (i : Nat) : Node Goldilocks := .pub i
abbrev nfr : Node Goldilocks := .isFirstRow
abbrev nlr : Node Goldilocks := .isLastRow
abbrev ntr : Node Goldilocks := .isTransition
abbrev na (a b : Nat) : Node Goldilocks := .add a b
abbrev ns (a b : Nat) : Node Goldilocks := .sub a b
abbrev nm (a b : Nat) : Node Goldilocks := .mul a b
abbrev nn (a : Nat) : Node Goldilocks := .neg a

abbrev klk (m : Nat) (args : Array Nat) : Cryptix.CertiFRI.Stark.Lookup := ⟨m, args⟩

abbrev ec (n : Nat) : AirExpr Fp := .const (n : Fp)
abbrev em (c : Nat) : AirExpr Fp := .main c
abbrev en (c : Nat) : AirExpr Fp := .mainNext c
abbrev ep (c : Nat) : AirExpr Fp := .preprocessed c
abbrev efr : AirExpr Fp := .isFirstRow
abbrev elr : AirExpr Fp := .isLastRow
abbrev etr : AirExpr Fp := .isTransition
abbrev ea (a b : AirExpr Fp) : AirExpr Fp := .add a b
abbrev es (a b : AirExpr Fp) : AirExpr Fp := .sub a b
abbrev eu (a b : AirExpr Fp) : AirExpr Fp := .mul a b
abbrev eg (a : AirExpr Fp) : AirExpr Fp := .neg a

abbrev ilk (m : AirExpr Fp) (args : List (AirExpr Fp)) : AirLookup Fp := ⟨m, args⟩

abbrev hl : ExprHint := .leaf
abbrev ha (l r : ExprHint) (c : Bool) : ExprHint := .add l r c
abbrev hac (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .addConst za zb (cx : Fp) (cy : Fp) l r
abbrev hazl (za : Nat) (l r : ExprHint) : ExprHint := .addZeroL za l r
abbrev hazr (zb : Nat) (l r : ExprHint) : ExprHint := .addZeroR zb l r
abbrev hs (l r : ExprHint) : ExprHint := .sub l r
abbrev hsc (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .subConst za zb (cx : Fp) (cy : Fp) l r
abbrev hss (id : Nat) (l r : ExprHint) : ExprHint := .subSame id l r
abbrev hszr (zb : Nat) (l r : ExprHint) : ExprHint := .subZeroR zb l r
abbrev hszl (za : Nat) (l r : ExprHint) : ExprHint := .subZeroL za l r
abbrev hszc (za ib : Nat) (l r : ExprHint) : ExprHint := .subZeroLCancel za ib l r
abbrev hm (l r : ExprHint) (c : Bool) : ExprHint := .mul l r c
abbrev hmc (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .mulConst za zb (cx : Fp) (cy : Fp) l r
abbrev hmzl (za : Nat) (l : ExprHint) : ExprHint := .mulZeroL za l
abbrev hmzr (zb : Nat) (r : ExprHint) : ExprHint := .mulZeroR zb r
abbrev hmol (za : Nat) (l r : ExprHint) : ExprHint := .mulOneL za l r
abbrev hmor (zb : Nat) (l r : ExprHint) : ExprHint := .mulOneR zb l r
abbrev hn (a : ExprHint) : ExprHint := .neg a
abbrev hnc (za cx : Nat) (a : ExprHint) : ExprHint := .negConst za (cx : Fp) a
abbrev hnx (ia : Nat) (a : ExprHint) : ExprHint := .negCancel ia a

abbrev cz (z : Nat) (h : ExprHint) : ConstraintCert := .constZero z h
abbrev zi (i : Nat) (h : ExprHint) : ConstraintCert := .zeroIdx i h
abbrev tz : ConstraintCert := .trivialZero

abbrev lc (i : Nat) (m : ExprHint) (as : List ExprHint) : Nat × LookupCert := (i, ⟨m, as⟩)

end DSL

/-! ## Section 6: Axiom Fences -/

section AxiomFences

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.permBijectionFast_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms permBijectionFast_perm

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.get_braunTrie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms get_braunTrie

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.zerosCoveredB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zerosCoveredB_spec

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.affNode_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affNode_sound

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.chanNotMemseg_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chanNotMemseg_sound

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.circuitSem_of_checkInputFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitSem_of_checkInputFast

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.keyGraphSem_of_semLowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphSem_of_semLowering

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.fixedTableSem_of_semLowering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTableSem_of_semLowering

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.prepIndices_eq_of_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepIndices_eq_of_list

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.keyCircuitMemsegWidth_none_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitMemsegWidth_none_of_fast

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.keyRomWidths_subset_of_perCircuit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyRomWidths_subset_of_perCircuit

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.programLink_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms programLink_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.programLink_unit_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms programLink_unit_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.recursionLink_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionLink_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.aggrLink_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrLink_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.fixedAggrLink_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.ixvmLink_of_closedKeyCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmLink_of_closedKeyCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.ixvmLink_of_closedKeyCert_and_rootChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmLink_of_closedKeyCert_and_rootChecks

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.address_blake3Pure_of_keyDigestProof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_blake3Pure_of_keyDigestProof

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.authenticated_programLink_of_closedCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms authenticated_programLink_of_closedCert

/-- info: 'Ix.Cert.ProgramBridge.ClosedLinks.authenticated_ixvmLink_of_closedCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms authenticated_ixvmLink_of_closedCert

end AxiomFences

end Ix.Cert.ProgramBridge.ClosedLinks
