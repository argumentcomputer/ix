import Ix.Cert.ProgramBridge.Tiling2Check.KeyPoly
import Ix.Cert.ProgramBridge.Tiling2Check.Replay

set_option autoImplicit false

/-! # A Boolean check that a key circuit means a tiling circuit

`tilingCircuitSemB kc C : Bool` compares the constraint graph of one circuit of a verifying key
with one `Aiur.Tiling.Circuit Fp`, and `tilingCircuitSem_of_checkB` turns `true` into
`TilingCircuitSem kc C` (`OuterTiling2Link.lean`), the field that `OuterTiling2MixedLink` and
`OuterTiling2SingleLink` ask of every circuit of a `lean-tiling2-v1` hop. It is translation
validation on the key: nothing is assumed about how the key was built.

## What is compared, and how

* **Widths and bounds**: `kc.mainWidth = C.width`, `kc.preprocessedWidth = C.fixedWidth`,
  `SingleCircuit.Circuit.inBounds C`.
* **Constraints**: every constraint `e` of `C` must be implied by the key's zeros. First by
  position (`Replay.lean`): the key compiler replayed on `e` against the key's node vector lands
  on a node that is a zero of the key, or on the constant `0` (a constraint that folds to zero is
  not a root of the key). Only for the constraints this does not settle, by normal form
  (`KeyPoly.lean`): the polynomial of `e` is empty, or is the polynomial of some zero of the key.
* **Lookups**: the key's lookups must be a permutation of `C`'s. First by position: every
  multiplicity and argument of `C` resolves to a key node, and the lists of positions are equal
  or a permutation. Otherwise by normal form: the lists of polynomial tuples are equal or a
  permutation.

The first method costs time linear in the size of `C`'s expressions and never expands a product
of sums; it succeeds when the key was produced from `C` by the compiler `KeyGraph.lean` ports.
The second is independent of that and is only computed when the first leaves something open
(`keyPolys` is under the right operand of `||`, which Lean evaluates lazily).

## Soundness

Each method has its own soundness lemma against `keyNodeVal` and `tilingExprVal`
(`replayConstraint_sound`, `polyConstraint_sound`, `replayLookups_sound`,
`polyLookups_sound`), for every commutative ring `R`, every `φ : Fp →+* R` and every row. The
hash maps used (`seed`, `zeroIndex`) are caches: every hit is read back from the key's own
arrays, so no fact about a hash map is used. Completeness is not proved.
-/

namespace Ix.Cert.ProgramBridge

namespace Tiling2Check

open CertiFri CertiFri.P3 CertiFri.Stark
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.IxVMBridge (keyNodeVal)
open Aiur.Scalar.Circuit (ArithExpr)

/-! ## List helpers -/

/-- `f` on every element, in order; `none` at the first failure. -/
def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x with
    | none => none
    | some y =>
      match allSome f xs with
      | none => none
      | some ys => some (y :: ys)

theorem allSome_map {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (hf : ∀ x y, f x = some y → g y = h x) :
    ∀ {xs : List α} {ys : List β}, allSome f xs = some ys → ys.map g = xs.map h
  | [], ys, hs => by
    simp only [allSome, Option.some.injEq] at hs
    subst hs
    rfl
  | x :: xs, ys, hs => by
    simp only [allSome] at hs
    cases hx : f x with
    | none => simp [hx] at hs
    | some y =>
      cases hxs : allSome f xs with
      | none => simp [hx, hxs] at hs
      | some ys' =>
        simp only [hx, hxs, Option.some.injEq] at hs
        subst hs
        simp only [List.map_cons, hf x y hx, allSome_map hf hxs]

/-- `fast` holds of every element, or `slow ()` holds of those where `fast` fails; `slow ()` is
only computed when `fast` fails somewhere. -/
def allFastOrSlow {α : Type} (fast : α → Bool) (slow : Unit → α → Bool) (l : List α) : Bool :=
  let rest := l.filter fun x => !fast x
  rest.isEmpty || rest.all (slow ())

theorem allFastOrSlow_spec {α : Type} {fast : α → Bool} {slow : Unit → α → Bool} {l : List α}
    (h : allFastOrSlow fast slow l = true) : ∀ x ∈ l, fast x = true ∨ slow () x = true := by
  intro x hx
  by_cases hf : fast x = true
  · exact Or.inl hf
  · right
    have hnf : (!fast x) = true := by
      cases hfx : fast x with
      | false => rfl
      | true => exact absurd hfx hf
    have hmem : x ∈ l.filter fun x => !fast x := List.mem_filter.mpr ⟨hx, hnf⟩
    simp only [allFastOrSlow, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [List.isEmpty_iff.mp h] at hmem
      simp at hmem
    · exact List.all_eq_true.mp h x hmem

/-- Two lists are equal, or permutations of each other (`List.isPerm`, quadratic). -/
def permB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  decide (xs = ys) || xs.isPerm ys

theorem perm_of_permB {α : Type} [DecidableEq α] {xs ys : List α} (h : permB xs ys = true) :
    xs.Perm ys := by
  simp only [permB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [h]
  · exact List.isPerm_iff.mp h

/-! ## Constraints -/

/-- An index from each zero of the key to a position of it in the zeros array. -/
def zeroIndex (zeros : Array ℕ) : Std.HashMap ℕ ℕ :=
  (zeros.foldl (fun (acc : Std.HashMap ℕ ℕ × ℕ) z => (acc.1.insert z acc.2, acc.2 + 1))
    ({}, 0)).1

/-- Node `r` is a zero of the key: the index names a position that holds `r`. -/
def isZeroB (zeros : Array ℕ) (zidx : Std.HashMap ℕ ℕ) (r : ℕ) : Bool :=
  match zidx[r]? with
  | some j => decide (zeros[j]? = some r)
  | none => false

theorem mem_of_isZeroB {zeros : Array ℕ} {zidx : Std.HashMap ℕ ℕ} {r : ℕ}
    (h : isZeroB zeros zidx r = true) : r ∈ zeros := by
  unfold isZeroB at h
  split at h
  · exact Array.mem_of_getElem? (of_decide_eq_true h)
  · cases h

/-- **A constraint settled by position**: its node in the key is a zero of the key, or the
constant `0`. -/
def replayConstraintB (s : Interner Fp) (zeros : Array ℕ) (zidx : Std.HashMap ℕ ℕ) (W FW : ℕ)
    (e : ArithExpr Fp) : Bool :=
  match resolve s W FW e with
  | some r => isZeroB zeros zidx r || decide (s.asConst r = some 0)
  | none => false

/-- **A constraint settled by normal form**: its polynomial is empty, or is the polynomial of a
zero of the key. -/
def polyConstraintB (polys : Array (Option (Aiur.Tiling.Poly Fp))) (zeros : Array ℕ)
    (e : ArithExpr Fp) : Bool :=
  let p := exprPoly e
  p.isEmpty || zeros.toList.any fun z => decide (polys.getD z none = some p)

/-- Every constraint of `C` is settled by position or by normal form. -/
def constraintsB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp)
    (topo : Bool) (s : Interner Fp) : Bool :=
  let zidx := zeroIndex kc.graph.zeros
  allFastOrSlow
    (fun e => topo && replayConstraintB s kc.graph.zeros zidx C.width C.fixedWidth e)
    (fun _ => polyConstraintB (keyPolys C.width kc.graph.nodes) kc.graph.zeros)
    C.constraints

section ConstraintsSound

variable {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)

theorem replayConstraint_sound {kc : CertiFri.Stark.Circuit Goldilocks}
    {zidx : Std.HashMap ℕ ℕ} {W FW : ℕ} {e : ArithExpr Fp}
    (htopo : topoB (keyNodesFp kc) = true)
    (h : replayConstraintB (seed (keyNodesFp kc)) kc.graph.zeros zidx W FW e = true)
    (hz : ∀ z ∈ kc.graph.zeros, keyNodeVal φ kc v z = 0) :
    tilingExprVal φ W v e = 0 := by
  have hinv : Inv φ v (seed (keyNodesFp kc)).nodes := inv_of_topo φ v (topo_of_topoB htopo)
  unfold replayConstraintB at h
  cases hres : resolve (seed (keyNodesFp kc)) W FW e with
  | none =>
    rw [hres] at h
    cases h
  | some r =>
    rw [hres] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, hden⟩ := resolve_sound φ v hinv hres
    have hk : keyNodeVal φ kc v r = tilingExprVal φ W v e := by
      rw [← den_keyNodesFp]
      exact hden
    rw [← hk]
    rcases h with h | h
    · exact hz r (mem_of_isZeroB h)
    · have hc := (den_of_asConst φ v hinv h).2
      rw [← den_keyNodesFp]
      exact hc.trans (map_zero φ)

theorem polyConstraint_sound {kc : CertiFri.Stark.Circuit Goldilocks} {W : ℕ}
    {e : ArithExpr Fp}
    (h : polyConstraintB (keyPolys W kc.graph.nodes) kc.graph.zeros e = true)
    (hz : ∀ z ∈ kc.graph.zeros, keyNodeVal φ kc v z = 0) :
    tilingExprVal φ W v e = 0 := by
  rw [← evalH_exprPoly_tiling]
  simp only [polyConstraintB, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨z, hzmem, hzp⟩
  · rw [List.isEmpty_iff.mp h]
    rfl
  · rw [keyPolys_sound φ W kc v hzp]
    exact hz z (Array.mem_def.mpr hzmem)

/-- **Soundness of the constraint check.** -/
theorem constraints_sound {kc : CertiFri.Stark.Circuit Goldilocks}
    {C : Aiur.Tiling.Circuit Fp}
    (h : constraintsB kc C (topoB (keyNodesFp kc)) (seed (keyNodesFp kc)) = true)
    (hz : ∀ z ∈ kc.graph.zeros, keyNodeVal φ kc v z = 0) :
    ∀ e ∈ C.constraints, tilingExprVal φ C.width v e = 0 := by
  intro e he
  simp only [constraintsB] at h
  rcases allFastOrSlow_spec h e he with h1 | h2
  · simp only [Bool.and_eq_true] at h1
    exact replayConstraint_sound φ v h1.1 h1.2 hz
  · exact polyConstraint_sound φ v h2 hz

end ConstraintsSound

/-! ## Lookups -/

/-- The positions of a lookup's multiplicity and arguments in the state's node vector. -/
def resolveLookup (s : Interner Fp) (W FW : ℕ) (l : Aiur.Tiling.Lookup Fp) :
    Option (ℕ × List ℕ) :=
  match resolve s W FW l.multiplicity with
  | none => none
  | some m =>
    match allSome (resolve s W FW) l.args with
    | none => none
    | some as => some (m, as)

/-- The key's lookups as positions: multiplicity node and argument nodes. -/
def keyLookupIds (kc : CertiFri.Stark.Circuit Goldilocks) : List (ℕ × List ℕ) :=
  kc.graph.lookups.toList.map fun lk => (lk.multiplicity, lk.args.toList)

/-- **Lookups settled by position**: every lookup of `C` resolves, and the key's lookups are
those positions up to order. -/
def replayLookupsB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp)
    (s : Interner Fp) : Bool :=
  match allSome (resolveLookup s C.width C.fixedWidth) C.lookups with
  | some ids => permB (keyLookupIds kc) ids
  | none => false

/-- The polynomials of a key lookup's multiplicity and arguments. -/
def lookupPolys (polys : Array (Option (Aiur.Tiling.Poly Fp))) (lk : CertiFri.Stark.Lookup) :
    Option (Aiur.Tiling.Poly Fp × List (Aiur.Tiling.Poly Fp)) :=
  match polys.getD lk.multiplicity none with
  | none => none
  | some m =>
    match allSome (fun x => polys.getD x none) lk.args.toList with
    | none => none
    | some as => some (m, as)

/-- **Lookups settled by normal form**: every node of a key lookup has a polynomial, and the
key's polynomial tuples are those of `C` up to order. -/
def polyLookupsB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp) : Bool :=
  match allSome (lookupPolys (keyPolys C.width kc.graph.nodes)) kc.graph.lookups.toList with
  | some kp => permB kp (C.lookups.map fun l => (exprPoly l.multiplicity, l.args.map exprPoly))
  | none => false

/-- The key's lookups are `C`'s up to order, by position or by normal form. -/
def lookupsB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp)
    (topo : Bool) (s : Interner Fp) : Bool :=
  (topo && replayLookupsB kc C s) || polyLookupsB kc C

section LookupsSound

variable {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)

theorem resolveLookup_sound {s : Interner Fp} {W FW : ℕ} (hinv : Inv φ v s.nodes)
    (l : Aiur.Tiling.Lookup Fp) (p : ℕ × List ℕ) (h : resolveLookup s W FW l = some p) :
    denPair φ v s.nodes p =
      (tilingExprVal φ W v l.multiplicity, l.args.map (tilingExprVal φ W v)) := by
  unfold resolveLookup at h
  cases hm : resolve s W FW l.multiplicity with
  | none => simp [hm] at h
  | some m =>
    cases has : allSome (resolve s W FW) l.args with
    | none => simp [hm, has] at h
    | some as =>
      simp only [hm, has, Option.some.injEq] at h
      subst h
      show (den φ v s.nodes m, as.map (den φ v s.nodes)) = _
      rw [(resolve_sound φ v hinv hm).2,
        allSome_map (g := den φ v s.nodes) (h := tilingExprVal φ W v)
          (fun x y hxy => (resolve_sound φ v hinv hxy).2) has]

theorem keyLookupIds_den (kc : CertiFri.Stark.Circuit Goldilocks) :
    (keyLookupIds kc).map (denPair φ v (keyNodesFp kc)) =
      kc.graph.lookups.toList.map fun lk =>
        (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v)) := by
  have hf : den φ v (keyNodesFp kc) = keyNodeVal φ kc v := funext (den_keyNodesFp φ kc v)
  unfold keyLookupIds
  rw [List.map_map]
  apply List.map_congr_left
  intro lk _
  show (den φ v (keyNodesFp kc) lk.multiplicity,
    lk.args.toList.map (den φ v (keyNodesFp kc))) = _
  rw [hf]

theorem replayLookups_sound {kc : CertiFri.Stark.Circuit Goldilocks}
    {C : Aiur.Tiling.Circuit Fp} (htopo : topoB (keyNodesFp kc) = true)
    (h : replayLookupsB kc C (seed (keyNodesFp kc)) = true) :
    (kc.graph.lookups.toList.map fun lk =>
      (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v))).Perm
    (C.lookups.map fun l =>
      (tilingExprVal φ C.width v l.multiplicity, l.args.map (tilingExprVal φ C.width v))) := by
  have hinv : Inv φ v (seed (keyNodesFp kc)).nodes := inv_of_topo φ v (topo_of_topoB htopo)
  unfold replayLookupsB at h
  cases hids : allSome (resolveLookup (seed (keyNodesFp kc)) C.width C.fixedWidth)
      C.lookups with
  | none =>
    rw [hids] at h
    cases h
  | some ids =>
    rw [hids] at h
    have hperm : (keyLookupIds kc).Perm ids := perm_of_permB h
    have hmap := allSome_map (g := denPair φ v (keyNodesFp kc))
      (h := fun l : Aiur.Tiling.Lookup Fp =>
        (tilingExprVal φ C.width v l.multiplicity, l.args.map (tilingExprVal φ C.width v)))
      (fun l p hl => resolveLookup_sound φ v hinv l p hl) hids
    exact (List.Perm.of_eq (keyLookupIds_den φ v kc).symm).trans
      ((hperm.map _).trans (List.Perm.of_eq hmap))

/-- The value of a tuple of polynomials. -/
def evalPair (a : ℕ → R) (q : Aiur.Tiling.Poly Fp × List (Aiur.Tiling.Poly Fp)) : R × List R :=
  (evalH φ a q.1, q.2.map (evalH φ a))

theorem lookupPolys_sound (W : ℕ) (kc : CertiFri.Stark.Circuit Goldilocks)
    (lk : CertiFri.Stark.Lookup) (q : Aiur.Tiling.Poly Fp × List (Aiur.Tiling.Poly Fp))
    (h : lookupPolys (keyPolys W kc.graph.nodes) lk = some q) :
    evalPair φ (rowVar W v) q =
      (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v)) := by
  unfold lookupPolys at h
  cases hm : (keyPolys W kc.graph.nodes).getD lk.multiplicity none with
  | none => simp [hm] at h
  | some m =>
    cases has : allSome (fun x => (keyPolys W kc.graph.nodes).getD x none) lk.args.toList with
    | none =>
      rw [hm, has] at h
      cases h
    | some as =>
      rw [hm, has] at h
      simp only [Option.some.injEq] at h
      subst h
      show (evalH φ (rowVar W v) m, as.map (evalH φ (rowVar W v))) = _
      rw [keyPolys_sound φ W kc v hm,
        allSome_map (g := evalH φ (rowVar W v)) (h := keyNodeVal φ kc v)
          (fun x y hxy => keyPolys_sound φ W kc v hxy) has]

theorem polyLookups_sound {kc : CertiFri.Stark.Circuit Goldilocks}
    {C : Aiur.Tiling.Circuit Fp} (h : polyLookupsB kc C = true) :
    (kc.graph.lookups.toList.map fun lk =>
      (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v))).Perm
    (C.lookups.map fun l =>
      (tilingExprVal φ C.width v l.multiplicity, l.args.map (tilingExprVal φ C.width v))) := by
  unfold polyLookupsB at h
  cases hkp : allSome (lookupPolys (keyPolys C.width kc.graph.nodes))
      kc.graph.lookups.toList with
  | none =>
    rw [hkp] at h
    cases h
  | some kp =>
    rw [hkp] at h
    have hperm : kp.Perm
        (C.lookups.map fun l => (exprPoly l.multiplicity, l.args.map exprPoly)) :=
      perm_of_permB h
    have hk := allSome_map (g := evalPair φ (rowVar C.width v))
      (h := fun lk : CertiFri.Stark.Lookup =>
        (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v)))
      (fun lk q hq => lookupPolys_sound φ v C.width kc lk q hq) hkp
    have hc : (C.lookups.map fun l => (exprPoly l.multiplicity, l.args.map exprPoly)).map
          (evalPair φ (rowVar C.width v)) =
        C.lookups.map fun l =>
          (tilingExprVal φ C.width v l.multiplicity,
            l.args.map (tilingExprVal φ C.width v)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l _
      refine Prod.ext ?_ ?_
      · exact evalH_exprPoly_tiling φ C.width v l.multiplicity
      · show (l.args.map exprPoly).map (evalH φ (rowVar C.width v)) =
          l.args.map (tilingExprVal φ C.width v)
        rw [List.map_map]
        exact List.map_congr_left fun x _ => evalH_exprPoly_tiling φ C.width v x
    exact (List.Perm.of_eq hk.symm).trans ((hperm.map _).trans (List.Perm.of_eq hc))

/-- **Soundness of the lookup check.** -/
theorem lookups_sound {kc : CertiFri.Stark.Circuit Goldilocks} {C : Aiur.Tiling.Circuit Fp}
    (h : lookupsB kc C (topoB (keyNodesFp kc)) (seed (keyNodesFp kc)) = true) :
    (kc.graph.lookups.toList.map fun lk =>
      (keyNodeVal φ kc v lk.multiplicity, lk.args.toList.map (keyNodeVal φ kc v))).Perm
    (C.lookups.map fun l =>
      (tilingExprVal φ C.width v l.multiplicity, l.args.map (tilingExprVal φ C.width v))) := by
  simp only [lookupsB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨htopo, h⟩ | h
  · exact replayLookups_sound φ v htopo h
  · exact polyLookups_sound φ v h

end LookupsSound

end Tiling2Check

open CertiFri CertiFri.P3 CertiFri.Stark in
open Ix.Cert.MultiStark (Fp) in
/-- **The Boolean check that the key circuit `kc` means the tiling circuit `C`**: the widths
agree, `C` is in bounds, every constraint of `C` is implied by the zeros of the key, and the
lookups of the key are those of `C` up to order. -/
def tilingCircuitSemB (kc : CertiFri.Stark.Circuit Goldilocks) (C : Aiur.Tiling.Circuit Fp) :
    Bool :=
  decide (kc.mainWidth = C.width) && decide (kc.preprocessedWidth = C.fixedWidth) &&
    Aiur.Tiling.SingleCircuit.Circuit.inBounds C &&
    (let nodes := Tiling2Check.keyNodesFp kc
     let topo := Tiling2Check.topoB nodes
     let s := Tiling2Check.seed nodes
     Tiling2Check.constraintsB kc C topo s && Tiling2Check.lookupsB kc C topo s)

open CertiFri CertiFri.P3 CertiFri.Stark in
open Ix.Cert.MultiStark (Fp) in
/-- **Soundness of `tilingCircuitSemB`**: a key circuit that passes the check against `C`
satisfies `TilingCircuitSem kc C`, for every commutative ring, every homomorphism from `Fp` and
every row. -/
theorem tilingCircuitSem_of_checkB {kc : CertiFri.Stark.Circuit Goldilocks}
    {C : Aiur.Tiling.Circuit Fp} (h : tilingCircuitSemB kc C = true) : TilingCircuitSem kc C := by
  simp only [tilingCircuitSemB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hfw⟩, hin⟩, hcs, hlk⟩ := h
  exact
    { mainWidth_eq := hw
      fixedWidth_eq := hfw
      inBounds := hin
      constraints := fun φ v hz => Tiling2Check.constraints_sound φ v hcs hz
      lookups := fun φ v => Tiling2Check.lookups_sound φ v hlk }

/-- info: 'Ix.Cert.ProgramBridge.tilingCircuitSem_of_checkB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tilingCircuitSem_of_checkB

end Ix.Cert.ProgramBridge
