import Aiur.Mutable.EvalCorrectness
import Aiur.Library.U32.Goldilocks
import IxCC.Lam.Syntax

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Pure `no_memoize` `Nat` Primitive Helpers for Mutable Aiur (`IxCCAiur.Mutable.PrimSpec`)

Defines the range-check tables (`u8_range`, `u7_range`), the 31-bit byte-decomposition
range check (`p_range31`), and the 9 small-`Nat` arithmetic/comparison primitives
(`p_add`, `p_sub`, `p_mul`, `p_pred`, `p_beq`, `p_ble`, `p_blt`, `p_div`, `p_mod`)
as pure, unmemoized (`isMutable := false, noMemoize := true`) `Aiur.Mutable.MutFunction Nat`
declarations so that at proving time they use the append-only push log with zero
`QueryMap` hashmaps and zero timestamps.

Small `Nat` values are represented strictly below `natLimit := 2 ^ 31`, so every
intermediate arithmetic combination (`a + b < 2 ^ 32`, `a * b < 2 ^ 62`,
`b * q + r < 2 ^ 62 + 2 ^ 31 < 2 ^ 63`) fits below `castBound := 2 ^ 63 < Goldilocks.modulus`
with zero modular wraparound.

Main results:
- `primFunctions_allNoMemo`: every helper has `isMutable = false ∧ noMemoize = true`.
- `primTables_check` / `primTables_check_toField` / `primProgram_typecheck` /
  `primProgram_toField_typecheck`: symbolic table and typecheck soundness for both `Nat`
  and any `SmallCast F` field.
- `range31_sound`, `p_add_sound`, `p_sub_sound`, `p_mul_sound`, `p_pred_sound`,
  `p_beq_sound`, `p_ble_sound`, `p_blt_sound`, `p_div_sound`, `p_mod_sound`:
  exact backward soundness from `EvalFn` to `Nat` and `IxCC.Lam.Prim.sem`,
  preserving both immutable heap and mutable RAM, parameterized by `HasPrims prog`.
- `primHints` / `primHints_valid`: executable `MutHintProvider` and completeness
  proofs for `Aiur.Mutable.evalExprWith` and `Aiur.Mutable.run`.
-/

namespace IxCCAiur.Mutable.PrimSpec

open Aiur.Mutable

/-! ## Field Bounds and Small-`Nat` Representation -/

/-- Upper bound (exclusive) for small `Nat` values represented in a single field element. -/
def natLimit : Nat := 2 ^ 31

/-- Injectivity bound for `Nat.cast : Nat → F`, strictly above every intermediate
arithmetic quantity (`a * b + r < 2 ^ 62 + 2 ^ 31 < 2 ^ 63`). -/
def castBound : Nat := 2 ^ 63

/-- Goldilocks prime field (`p = 2 ^ 64 - 2 ^ 32 + 1`). -/
abbrev GF := Aiur.Library.U32.Goldilocks.F

/-- Natural casts into `F` are injective below `2 ^ 63`. -/
def SmallCast (F : Type) [NatCast F] : Prop :=
  Set.InjOn (Nat.cast : Nat → F) (Set.Iio castBound)

theorem SmallCast.of_charP (F : Type) [AddGroupWithOne F] (p : Nat) [CharP F p]
    (large : castBound ≤ p) : SmallCast F := by
  intro a ha b hb equal
  exact CharP.natCast_injOn_Iio F p (lt_of_lt_of_le ha large) (lt_of_lt_of_le hb large) equal

theorem SmallCast.of_charZero (F : Type) [AddMonoidWithOne F] [CharZero F] : SmallCast F := by
  intro a _ b _ equal
  exact Nat.cast_injective equal

theorem goldilocks_smallCast : SmallCast GF :=
  SmallCast.of_charP GF Aiur.Library.U32.Goldilocks.modulus (by decide)

theorem SmallCast.inj {F : Type} [NatCast F] (sc : SmallCast F) {a b : Nat}
    (ha : a < castBound) (hb : b < castBound) (h : (a : F) = (b : F)) : a = b :=
  sc ha hb h

/-- Canonical encoding of a `Bool` as `0` (`false`) or `1` (`true`). -/
def boolToNat (b : Bool) : Nat := if b then 1 else 0

theorem boolToNat_lt_natLimit (b : Bool) : boolToNat b < natLimit := by
  cases b <;> simp [boolToNat, natLimit]

/-! ## Precommitted Range Tables and Maps (`u8_range`, `u7_range`) -/

/-- Map constants inside a `MutTable`, matching `MutProgram.map`. -/
def mapTable {α β : Type} (f : α → β) (table : MutTable α) : MutTable β :=
  { table with rows := table.rows.map (MutConstant.map f) }

/-- Input rows `[0 .. n - 1]` for a 1-argument field lookup map. -/
def rangeInRows (n : Nat) : List (MutConstant Nat) :=
  (List.range n).map fun i => .tuple [.field i]

/-- Output rows (unit `()`) for a range-check lookup map of length `n`. -/
def rangeOutRows (n : Nat) : List (MutConstant Nat) :=
  List.replicate n (.tuple [])

def u8RangeInTable : MutTable Nat :=
  { name := "u8_range_in", rowType := .tuple [.field], rows := rangeInRows 256 }

def u8RangeOutTable : MutTable Nat :=
  { name := "u8_range_out", rowType := .tuple [], rows := rangeOutRows 256 }

def u7RangeInTable : MutTable Nat :=
  { name := "u7_range_in", rowType := .tuple [.field], rows := rangeInRows 128 }

def u7RangeOutTable : MutTable Nat :=
  { name := "u7_range_out", rowType := .tuple [], rows := rangeOutRows 128 }

def u8RangeMap : MutMapDecl :=
  { name := "u8_range"
    params := [("x", .field)]
    result := .tuple []
    input := "u8_range_in"
    output := "u8_range_out" }

def u7RangeMap : MutMapDecl :=
  { name := "u7_range"
    params := [("x", .field)]
    result := .tuple []
    input := "u7_range_in"
    output := "u7_range_out" }

/-- Precommitted tables supporting `u8_range` (`[0..255]`) and `u7_range` (`[0..127]`). -/
def primTables : List (MutTable Nat) :=
  [u8RangeInTable, u8RangeOutTable, u7RangeInTable, u7RangeOutTable]

/-- Precommitted lookup maps `u8_range(x : Field) -> ()` and `u7_range(x : Field) -> ()`. -/
def primMaps : List MutMapDecl :=
  [u8RangeMap, u7RangeMap]

/-! ## Pure `no_memoize` Primitive Functions -/

private abbrev eVar (s : String) : MutExpr Nat := .var s
private abbrev eLit (n : Nat) : MutExpr Nat := .literal n
private abbrev eAdd (l r : MutExpr Nat) : MutExpr Nat := .binary .add l r
private abbrev eSub (l r : MutExpr Nat) : MutExpr Nat := .binary .sub l r
private abbrev eMul (l r : MutExpr Nat) : MutExpr Nat := .binary .mul l r
private abbrev eSeq (e body : MutExpr Nat) : MutExpr Nat := .letValue .wildcard e body
private abbrev eAssertEq (msg : String) (l r : MutExpr Nat) : MutExpr Nat :=
  .assertEq { message := some msg, runtimeCheck := true } l r

/-- Pure `no_memoize` helper checking `x < 2 ^ 31` via `(u8, u8, u8, u7)` decomposition. -/
def range31 : MutFunction Nat :=
  { name := "p_range31"
    params := [("x", .field)]
    result := .tuple []
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.tuple [.bind "b0", .bind "b1", .bind "b2", .bind "b3"])
        (.hint (.tuple [.field, .field, .field, .field]) (eVar "x") "prim.range31")
        (eSeq (.call "u8_range" [eVar "b0"])
          (eSeq (.call "u8_range" [eVar "b1"])
            (eSeq (.call "u8_range" [eVar "b2"])
              (eSeq (.call "u7_range" [eVar "b3"])
                (eAssertEq "p_range31" (eVar "x")
                  (eAdd (eAdd (eAdd (eVar "b0") (eMul (eLit 256) (eVar "b1")))
                              (eMul (eLit 65536) (eVar "b2")))
                        (eMul (eLit 16777216) (eVar "b3")))))))) }

/-- Pure `no_memoize` addition checking `a + b < 2 ^ 31`. -/
def pAdd : MutFunction Nat :=
  { name := "p_add"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.bind "s") (eAdd (eVar "a") (eVar "b"))
        (eSeq (.call "p_range31" [eVar "s"]) (eVar "s")) }

/-- Pure `no_memoize` saturating subtraction `a - b` on `< 2 ^ 31`. -/
def pSub : MutFunction Nat :=
  { name := "p_sub"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.tuple [.bind "lt", .bind "diff"])
        (.hint (.tuple [.field, .field]) (.tuple [eVar "a", eVar "b"]) "prim.sub")
        (eSeq (.call "p_range31" [eVar "diff"])
          (.matchValue (eVar "lt")
            [ (.literal 0, eSeq (eAssertEq "p_sub_ge" (eVar "a") (eAdd (eVar "b") (eVar "diff")))
                (eVar "diff")),
              (.literal 1, eSeq (eAssertEq "p_sub_lt" (eVar "b")
                (eAdd (eAdd (eVar "a") (eLit 1)) (eVar "diff"))) (eLit 0)) ])) }

/-- Pure `no_memoize` multiplication checking `a * b < 2 ^ 31`. -/
def pMul : MutFunction Nat :=
  { name := "p_mul"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.bind "p") (eMul (eVar "a") (eVar "b"))
        (eSeq (.call "p_range31" [eVar "p"]) (eVar "p")) }

/-- Pure `no_memoize` saturating predecessor `a - 1` (zero hints, zero table lookups). -/
def pPred : MutFunction Nat :=
  { name := "p_pred"
    params := [("a", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .matchValue (eVar "a")
        [ (.literal 0, eLit 0),
          (.wildcard, eSub (eVar "a") (eLit 1)) ] }

/-- Pure `no_memoize` equality test returning `1` iff `a = b`, `0` otherwise. -/
def pBeq : MutFunction Nat :=
  { name := "p_beq"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .matchValue (eSub (eVar "a") (eVar "b"))
        [ (.literal 0, eLit 1),
          (.wildcard, eLit 0) ] }

/-- Pure `no_memoize` `≤` comparison returning `1` iff `a ≤ b`, `0` otherwise. -/
def pBle : MutFunction Nat :=
  { name := "p_ble"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.tuple [.bind "le", .bind "diff"])
        (.hint (.tuple [.field, .field]) (.tuple [eVar "a", eVar "b"]) "prim.ble")
        (eSeq (.call "p_range31" [eVar "diff"])
          (.matchValue (eVar "le")
            [ (.literal 0, eSeq (eAssertEq "p_ble_gt" (eVar "a")
                (eAdd (eAdd (eVar "b") (eLit 1)) (eVar "diff"))) (eLit 0)),
              (.literal 1, eSeq (eAssertEq "p_ble_le" (eVar "b") (eAdd (eVar "a") (eVar "diff")))
                (eLit 1)) ])) }

/-- Pure `no_memoize` `<` comparison returning `1` iff `a < b`, `0` otherwise. -/
def pBlt : MutFunction Nat :=
  { name := "p_blt"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .letValue (.tuple [.bind "lt", .bind "diff"])
        (.hint (.tuple [.field, .field]) (.tuple [eVar "a", eVar "b"]) "prim.blt")
        (eSeq (.call "p_range31" [eVar "diff"])
          (.matchValue (eVar "lt")
            [ (.literal 0, eSeq (eAssertEq "p_blt_ge" (eVar "a") (eAdd (eVar "b") (eVar "diff")))
                (eLit 0)),
              (.literal 1, eSeq (eAssertEq "p_blt_lt" (eVar "b")
                (eAdd (eAdd (eVar "a") (eLit 1)) (eVar "diff"))) (eLit 1)) ])) }

/-- Pure `no_memoize` Euclidean division (`a / 0 = 0`). -/
def pDiv : MutFunction Nat :=
  { name := "p_div"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .matchValue (eVar "b")
        [ (.literal 0, eLit 0),
          (.wildcard,
            .letValue (.tuple [.bind "q", .bind "r"])
              (.hint (.tuple [.field, .field]) (.tuple [eVar "a", eVar "b"]) "prim.divmod")
              (eSeq (.call "p_range31" [eVar "q"])
                (eSeq (.call "p_range31" [eVar "r"])
                  (eSeq (eAssertEq "p_div_eq" (eVar "a")
                      (eAdd (eMul (eVar "b") (eVar "q")) (eVar "r")))
                    (eSeq (.call "p_range31" [eSub (eSub (eVar "b") (eLit 1)) (eVar "r")])
                      (eVar "q")))))) ] }

/-- Pure `no_memoize` Euclidean remainder (`a % 0 = a`). -/
def pMod : MutFunction Nat :=
  { name := "p_mod"
    params := [("a", .field), ("b", .field)]
    result := .field
    isMutable := false
    noMemoize := true
    body :=
      .matchValue (eVar "b")
        [ (.literal 0, eVar "a"),
          (.wildcard,
            .letValue (.tuple [.bind "q", .bind "r"])
              (.hint (.tuple [.field, .field]) (.tuple [eVar "a", eVar "b"]) "prim.divmod")
              (eSeq (.call "p_range31" [eVar "q"])
                (eSeq (.call "p_range31" [eVar "r"])
                  (eSeq (eAssertEq "p_mod_eq" (eVar "a")
                      (eAdd (eMul (eVar "b") (eVar "q")) (eVar "r")))
                    (eSeq (.call "p_range31" [eSub (eSub (eVar "b") (eLit 1)) (eVar "r")])
                      (eVar "r")))))) ] }

/-- All 10 pure `no_memoize` primitive helper functions. -/
def primFunctions : List (MutFunction Nat) :=
  [range31, pAdd, pSub, pMul, pPred, pBeq, pBle, pBlt, pDiv, pMod]

/-- Standalone `MutProgram Nat` containing only the primitive tables, maps, and helpers. -/
def primProgram : MutProgram Nat :=
  { functions := primFunctions
    enums := []
    tables := primTables
    maps := primMaps }

theorem primFunctions_allNoMemo :
    ∀ f ∈ primFunctions, f.isMutable = false ∧ f.noMemoize = true := by
  intro f hf
  simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl⟩

/-! ## `HasPrims` World Predicate -/

/-- Predicate asserting that `prog` contains the `PrimSpec` range tables, range maps,
and all 10 pure `no_memoize` primitive helpers (without functions shadowing the maps). -/
structure HasPrims {F : Type} [NatCast F] (prog : MutProgram F) : Prop where
  u8InTable : prog.findTable? "u8_range_in" = some (mapTable Nat.cast u8RangeInTable)
  u8OutTable : prog.findTable? "u8_range_out" = some (mapTable Nat.cast u8RangeOutTable)
  u7InTable : prog.findTable? "u7_range_in" = some (mapTable Nat.cast u7RangeInTable)
  u7OutTable : prog.findTable? "u7_range_out" = some (mapTable Nat.cast u7RangeOutTable)
  u8Map : prog.findMap? "u8_range" = some u8RangeMap
  u7Map : prog.findMap? "u7_range" = some u7RangeMap
  u8NotFn : prog.findFunction? "u8_range" = none
  u7NotFn : prog.findFunction? "u7_range" = none
  hasFn : ∀ func ∈ primFunctions, prog.findFunction? func.name = some (func.map Nat.cast)

theorem HasPrims.of_primProgram (F : Type) [NatCast F] :
    HasPrims (primProgram.toField F) where
  u8InTable := rfl
  u8OutTable := rfl
  u7InTable := rfl
  u7OutTable := rfl
  u8Map := rfl
  u7Map := rfl
  u8NotFn := rfl
  u7NotFn := rfl
  hasFn := by
    intro func hfunc
    simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfunc
    rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem findDuplicate_none_nodup {names seen : List String}
    (h : findDuplicate names seen = none) :
    names.Nodup ∧ ∀ x ∈ names, x ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [findDuplicate] at h
    split at h
    · cases h
    · rename_i hnot
      obtain ⟨hnd, habs⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨fun hx => habs x hx (by simp), hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hnot
      · intro hseen
        exact habs y hy (by simp [hseen])

private theorem find?_eq_some_of_mem_nodup {α : Type} {key : α → String} {l : List α} {x : α}
    (hnd : (l.map key).Nodup) (hmem : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · have hne : key a ≠ key x := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨x, hmem, rfl⟩
      simp [List.find?, beq_false_of_ne hne, ih hnd.2 hmem]

private theorem find?_eq_none_of_not_mem_map {α : Type} {key : α → String} {l : List α}
    {name : String} (hnot : name ∉ l.map key) :
    l.find? (fun y => key y == name) = none := by
  rw [List.find?_eq_none]
  intro y hy
  simp only [beq_iff_eq]
  intro heq
  exact hnot (List.mem_map.mpr ⟨y, hy, heq⟩)

/-- Any typechecked `MutProgram F` that contains the mapped `primTables`, `primMaps`, and
`primFunctions` automatically satisfies `HasPrims`. -/
theorem HasPrims.of_typecheck {F : Type} [NatCast F] [DecidableEq F] {prog : MutProgram F}
    (htc : typecheck prog = .ok ())
    (htables : ∀ t ∈ primTables, mapTable Nat.cast t ∈ prog.tables)
    (hmaps : ∀ m ∈ primMaps, m ∈ prog.maps)
    (hfns : ∀ func ∈ primFunctions, func.map Nat.cast ∈ prog.functions) :
    HasPrims prog := by
  unfold typecheck at htc
  obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp htc
  cases hdup : findDuplicate (prog.functions.map (·.name) ++ prog.maps.map (·.name)) [] with
  | some _ => simp [hdup, bind, Except.bind] at rest
  | none =>
    simp only [hdup] at rest
    obtain ⟨_, htbls, _⟩ := Aiur.except_bind_ok.mp rest
    unfold checkTables at htbls
    cases htdup : findDuplicate (prog.tables.map (·.name)) [] with
    | some _ => simp [htdup, bind, Except.bind] at htbls
    | none =>
      have hfnMapNd : (prog.functions.map (·.name) ++ prog.maps.map (·.name)).Nodup :=
        (findDuplicate_none_nodup hdup).1
      rw [List.nodup_append] at hfnMapNd
      have htblNd : (prog.tables.map (·.name)).Nodup :=
        (findDuplicate_none_nodup htdup).1
      have hfnNotMap : ∀ name, name ∈ prog.maps.map (·.name) → prog.findFunction? name = none := by
        intro name hm
        unfold MutProgram.findFunction?
        apply find?_eq_none_of_not_mem_map (key := fun f : MutFunction F => f.name)
        intro hf
        exact hfnMapNd.2.2 name hf name hm rfl
      refine
        { u8InTable := by
            unfold MutProgram.findTable?
            exact find?_eq_some_of_mem_nodup (key := fun t : MutTable F => t.name) htblNd
              (htables u8RangeInTable (by simp [primTables]))
          u8OutTable := by
            unfold MutProgram.findTable?
            exact find?_eq_some_of_mem_nodup (key := fun t : MutTable F => t.name) htblNd
              (htables u8RangeOutTable (by simp [primTables]))
          u7InTable := by
            unfold MutProgram.findTable?
            exact find?_eq_some_of_mem_nodup (key := fun t : MutTable F => t.name) htblNd
              (htables u7RangeInTable (by simp [primTables]))
          u7OutTable := by
            unfold MutProgram.findTable?
            exact find?_eq_some_of_mem_nodup (key := fun t : MutTable F => t.name) htblNd
              (htables u7RangeOutTable (by simp [primTables]))
          u8Map := by
            unfold MutProgram.findMap?
            exact find?_eq_some_of_mem_nodup (key := fun m : MutMapDecl => m.name) hfnMapNd.2.1
              (hmaps u8RangeMap (by simp [primMaps]))
          u7Map := by
            unfold MutProgram.findMap?
            exact find?_eq_some_of_mem_nodup (key := fun m : MutMapDecl => m.name) hfnMapNd.2.1
              (hmaps u7RangeMap (by simp [primMaps]))
          u8NotFn := hfnNotMap "u8_range"
            (List.mem_map.mpr ⟨u8RangeMap, hmaps u8RangeMap (by simp [primMaps]), rfl⟩)
          u7NotFn := hfnNotMap "u7_range"
            (List.mem_map.mpr ⟨u7RangeMap, hmaps u7RangeMap (by simp [primMaps]), rfl⟩)
          hasFn := fun func hfunc => by
            unfold MutProgram.findFunction?
            have hmem := hfns func hfunc
            have h := find?_eq_some_of_mem_nodup (key := fun f : MutFunction F => f.name) hfnMapNd.1 hmem
            simpa [MutFunction.map] using h }

/-! ## Symbolic Table Checking & Typechecking of `primProgram` -/

private theorem forIn_unit_eq_ok {ε α : Type} (l : List α) (f : α → Except ε Unit)
    (hall : ∀ x ∈ l, f x = .ok ()) :
    (forIn l PUnit.unit (fun x _ => do let _ ← f x; pure (ForInStep.yield PUnit.unit)) :
      Except ε PUnit) = .ok PUnit.unit := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : f a = .ok () := hall a List.mem_cons_self
    simp only [List.forIn_cons, ha, bind, Except.bind, pure, Except.pure]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem mem_fst_of_mem_zipIdx_aux {α : Type} (l : List α) (n : Nat) (p : α × Nat)
    (h : p ∈ l.zipIdx n) : p.1 ∈ l := by
  induction l generalizing n with
  | nil => simp [List.zipIdx] at h
  | cons a rest ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih (n + 1) h)

private theorem rangeInRows_length (n : Nat) : (rangeInRows n).length = n := by
  simp [rangeInRows]

private theorem rangeOutRows_length (n : Nat) : (rangeOutRows n).length = n := by
  simp [rangeOutRows]

private theorem mutConstant_map_id {α : Type} (c : MutConstant α) : c.map id = c := by
  cases c with
  | field _ => simp [MutConstant.map]
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | tuple xs =>
    simp only [MutConstant.map, MutValue.tuple.injEq]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x _
    exact mutConstant_map_id x
  | construct _ _ xs =>
    simp only [MutConstant.map, MutValue.construct.injEq, true_and]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x _
    exact mutConstant_map_id x
termination_by sizeOf c

private theorem rangeInRows_map_nodup {F : Type} [NatCast F] (sc : SmallCast F)
    {n : Nat} (hn : n ≤ castBound) :
    ((rangeInRows n).map (MutConstant.map (Nat.cast : Nat → F))).Nodup := by
  unfold rangeInRows
  rw [List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  simp only [Function.comp_def, MutConstant.map, List.map_cons, List.map_nil,
    MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  exact sc.inj (lt_of_lt_of_le hi hn) (lt_of_lt_of_le hj hn) heq

private theorem rangeInRows_nat_nodup (n : Nat) : (rangeInRows n).Nodup := by
  unfold rangeInRows
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i _ j _ heq
  simp only [MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at heq
  exact heq

private theorem checkTable_rangeIn {α : Type} (prog : MutProgram α) (name : String) (n : Nat)
    (f : Nat → α) :
    checkTable prog
      { name := name
        rowType := .tuple [.field]
        rows := (rangeInRows n).map (MutConstant.map f) } = .ok () := by
  let tbl : MutTable α :=
    { name := name
      rowType := .tuple [.field]
      rows := (rangeInRows n).map (MutConstant.map f) }
  have hrows : ∀ entry ∈ tbl.rows.zipIdx, checkTableRow prog tbl entry = .ok () := by
    intro entry hentry
    rcases entry with ⟨row, idx⟩
    have hmem : row ∈ (rangeInRows n).map (MutConstant.map f) :=
      mem_fst_of_mem_zipIdx_aux _ 0 (row, idx) hentry
    simp only [rangeInRows, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨_, ⟨i, _, rfl⟩, rfl⟩
    simp [tbl, checkTableRow, MutConstant.map, MutValue.type, MutValue.wellFormed]
  have hfor := forIn_unit_eq_ok tbl.rows.zipIdx (checkTableRow prog tbl) hrows
  change checkTable prog tbl = .ok ()
  unfold checkTable
  have h1 : (tbl.rowType.checkNames prog.enums).mapError MutCheckError.invalidDeclarations = .ok () := by
    simp [tbl, MutTy.checkNames, bind, Except.bind, pure, Except.pure, Except.mapError]
  have h2 : requirePointerFree prog.enums s!"table '{tbl.name}'" tbl.rowType = .ok () := by
    simp [tbl, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  simp only [h1, h2]
  rw [hfor]
  rfl

private theorem checkTable_rangeOut {α : Type} (prog : MutProgram α) (name : String) (n : Nat)
    (f : Nat → α) :
    checkTable prog
      { name := name
        rowType := .tuple []
        rows := (rangeOutRows n).map (MutConstant.map f) } = .ok () := by
  let tbl : MutTable α :=
    { name := name
      rowType := .tuple []
      rows := (rangeOutRows n).map (MutConstant.map f) }
  have hrows : ∀ entry ∈ tbl.rows.zipIdx, checkTableRow prog tbl entry = .ok () := by
    intro entry hentry
    rcases entry with ⟨row, idx⟩
    have hmem : row ∈ (rangeOutRows n).map (MutConstant.map f) :=
      mem_fst_of_mem_zipIdx_aux _ 0 (row, idx) hentry
    simp only [rangeOutRows, List.mem_map, List.mem_replicate] at hmem
    rcases hmem with ⟨_, ⟨_, rfl⟩, rfl⟩
    simp [tbl, checkTableRow, MutConstant.map, MutValue.type, MutValue.wellFormed]
  have hfor := forIn_unit_eq_ok tbl.rows.zipIdx (checkTableRow prog tbl) hrows
  change checkTable prog tbl = .ok ()
  unfold checkTable
  have h1 : (tbl.rowType.checkNames prog.enums).mapError MutCheckError.invalidDeclarations = .ok () := by
    simp [tbl, MutTy.checkNames, bind, Except.bind, pure, Except.pure, Except.mapError]
  have h2 : requirePointerFree prog.enums s!"table '{tbl.name}'" tbl.rowType = .ok () := by
    simp [tbl, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
      MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
  simp only [h1, h2]
  rw [hfor]
  rfl

private theorem checkMap_range {α : Type} [DecidableEq α] (prog : MutProgram α)
    (m : MutMapDecl) (inTbl outTbl : MutTable α)
    (hparams : m.params = [("x", .field)])
    (hres : m.result = .tuple [])
    (hfindIn : prog.findTable? m.input = some inTbl)
    (hfindOut : prog.findTable? m.output = some outTbl)
    (hinTy : inTbl.rowType = .tuple [.field])
    (houtTy : outTbl.rowType = .tuple [])
    (hlen : inTbl.rows.length = outTbl.rows.length)
    (hnd : inTbl.rows.Nodup) :
    checkMap prog m = .ok () := by
  simp only [checkMap, hparams, hres, hfindIn, hfindOut, hinTy, houtTy,
    MutTy.checkNames, requirePointerFree, MutTy.pointerFree, MutDeclarations.layout,
    MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, findDuplicate,
    requireType, hlen, hnd, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
    List.mapM_cons, List.mapM_nil, List.all_cons, List.all_nil, List.not_mem_nil,
    id_eq, Bool.and_self, bne_self_eq_false, Bool.false_eq_true, decide_true, Bool.not_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- `checkTables` succeeds symbolically on `primProgram.toField F` for every `SmallCast F`. -/
theorem primTables_check_toField {F : Type} [NatCast F] [DecidableEq F] (sc : SmallCast F) :
    checkTables (primProgram.toField F) = .ok () := by
  have hdup : findDuplicate ((primProgram.toField F).tables.map (·.name)) [] = none := by
    simp [primProgram, MutProgram.toField, MutProgram.map, primTables, u8RangeInTable,
      u8RangeOutTable, u7RangeInTable, u7RangeOutTable, findDuplicate]
  have htbls : ∀ t ∈ (primProgram.toField F).tables,
      checkTable (primProgram.toField F) t = .ok () := by
    intro t ht
    simp only [primProgram, MutProgram.toField, MutProgram.map, primTables, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact checkTable_rangeIn _ "u8_range_in" 256 (Nat.cast : Nat → F)
    · exact checkTable_rangeOut _ "u8_range_out" 256 (Nat.cast : Nat → F)
    · exact checkTable_rangeIn _ "u7_range_in" 128 (Nat.cast : Nat → F)
    · exact checkTable_rangeOut _ "u7_range_out" 128 (Nat.cast : Nat → F)
  have hmaps : ∀ m ∈ (primProgram.toField F).maps,
      checkMap (primProgram.toField F) m = .ok () := by
    intro m hm
    simp only [primProgram, MutProgram.toField, MutProgram.map, primMaps, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact checkMap_range (primProgram.toField F) u8RangeMap
        (mapTable Nat.cast u8RangeInTable) (mapTable Nat.cast u8RangeOutTable)
        rfl rfl rfl rfl rfl rfl
        (by simp [mapTable, u8RangeInTable, u8RangeOutTable, rangeInRows_length, rangeOutRows_length])
        (rangeInRows_map_nodup sc (by unfold castBound; omega))
    · exact checkMap_range (primProgram.toField F) u7RangeMap
        (mapTable Nat.cast u7RangeInTable) (mapTable Nat.cast u7RangeOutTable)
        rfl rfl rfl rfl rfl rfl
        (by simp [mapTable, u7RangeInTable, u7RangeOutTable, rangeInRows_length, rangeOutRows_length])
        (rangeInRows_map_nodup sc (by unfold castBound; omega))
  unfold checkTables
  have h1 := forIn_unit_eq_ok _ _ htbls
  have h2 := forIn_unit_eq_ok _ _ hmaps
  simp only [hdup]
  rw [h1, h2]
  rfl

/-- `checkTables` succeeds symbolically on `primProgram : MutProgram Nat`. -/
theorem primTables_check : checkTables primProgram = .ok () := by
  have hdup : findDuplicate (primProgram.tables.map (·.name)) [] = none := by
    simp [primProgram, primTables, u8RangeInTable, u8RangeOutTable, u7RangeInTable,
      u7RangeOutTable, findDuplicate]
  have hrowsIn : ∀ n, (rangeInRows n).map (MutConstant.map id) = rangeInRows n := fun n => by
    conv_rhs => rw [← List.map_id (rangeInRows n)]
    exact List.map_congr_left (fun c _ => mutConstant_map_id c)
  have hrowsOut : ∀ n, (rangeOutRows n).map (MutConstant.map id) = rangeOutRows n := fun n => by
    conv_rhs => rw [← List.map_id (rangeOutRows n)]
    exact List.map_congr_left (fun c _ => mutConstant_map_id c)
  have htbls : ∀ t ∈ primProgram.tables, checkTable primProgram t = .ok () := by
    intro t ht
    simp only [primProgram, primTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have h := checkTable_rangeIn primProgram "u8_range_in" 256 id; rwa [hrowsIn] at h
    · have h := checkTable_rangeOut primProgram "u8_range_out" 256 id; rwa [hrowsOut] at h
    · have h := checkTable_rangeIn primProgram "u7_range_in" 128 id; rwa [hrowsIn] at h
    · have h := checkTable_rangeOut primProgram "u7_range_out" 128 id; rwa [hrowsOut] at h
  have hmaps : ∀ m ∈ primProgram.maps, checkMap primProgram m = .ok () := by
    intro m hm
    simp only [primProgram, primMaps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact checkMap_range primProgram u8RangeMap u8RangeInTable u8RangeOutTable
        rfl rfl rfl rfl rfl rfl
        (by simp [u8RangeInTable, u8RangeOutTable, rangeInRows_length, rangeOutRows_length])
        (rangeInRows_nat_nodup 256)
    · exact checkMap_range primProgram u7RangeMap u7RangeInTable u7RangeOutTable
        rfl rfl rfl rfl rfl rfl
        (by simp [u7RangeInTable, u7RangeOutTable, rangeInRows_length, rangeOutRows_length])
        (rangeInRows_nat_nodup 128)
  unfold checkTables
  have h1 := forIn_unit_eq_ok _ _ htbls
  have h2 := forIn_unit_eq_ok _ _ hmaps
  simp only [hdup]
  rw [h1, h2]
  rfl

/-- Helper proving `checkFunction` for every mapped primitive function on `primProgram.toField F`. -/
private theorem primFunctions_check_toField (F : Type) [NatCast F] :
    ∀ func ∈ (primProgram.toField F).functions,
      checkFunction (primProgram.toField F) func = .ok () := by
  intro func hfunc
  simp only [primProgram, MutProgram.toField, MutProgram.map, primFunctions, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [checkFunction, range31, pAdd, pSub, pMul, pPred, pBeq, pBle, pBlt, pDiv, pMod,
      MutFunction.map, MutExpr.map, MutPattern.map, MutTy.checkNames, findDuplicate,
      inferType, inferTypes, checkArms, checkPattern, patternTypes, patternTypesList,
      checkHintType, requirePointerFree, requireType, MutTy.pointerFree,
      MutDeclarations.layout, MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree,
      MutProgram.findSignature?, MutProgram.findFunction?, MutProgram.findMap?,
      primProgram, MutProgram.toField, MutProgram.map, primFunctions, primMaps,
      u8RangeMap, u7RangeMap, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- `typecheck` succeeds on `primProgram.toField F` for every `SmallCast F`. -/
theorem primProgram_toField_typecheck {F : Type} [NatCast F] [DecidableEq F] (sc : SmallCast F) :
    typecheck (primProgram.toField F) = .ok () := by
  unfold typecheck
  have hdecl : (checkMutDeclarations (primProgram.toField F).enums).mapError
      MutCheckError.invalidDeclarations = .ok () := rfl
  have hdup : findDuplicate
      ((primProgram.toField F).functions.map (·.name) ++
        (primProgram.toField F).maps.map (·.name)) [] = none := by
    simp [primProgram, MutProgram.toField, MutProgram.map, primFunctions, primMaps,
      range31, pAdd, pSub, pMul, pPred, pBeq, pBle, pBlt, pDiv, pMod, u8RangeMap, u7RangeMap,
      MutFunction.map, findDuplicate]
  have htbl := primTables_check_toField sc
  have hfns := forIn_unit_eq_ok _ _ (primFunctions_check_toField F)
  simp only [hdecl, hdup, htbl]
  rw [hfns]
  rfl

/-- `typecheck` succeeds on `primProgram : MutProgram Nat`. -/
theorem primProgram_typecheck : typecheck primProgram = .ok () := by
  unfold typecheck
  have hdecl : (checkMutDeclarations primProgram.enums).mapError
      MutCheckError.invalidDeclarations = .ok () := rfl
  have hdup : findDuplicate
      (primProgram.functions.map (·.name) ++ primProgram.maps.map (·.name)) [] = none := by
    simp [primProgram, primFunctions, primMaps, range31, pAdd, pSub, pMul, pPred, pBeq,
      pBle, pBlt, pDiv, pMod, u8RangeMap, u7RangeMap, findDuplicate]
  have htbl := primTables_check
  have hfns : ∀ func ∈ primProgram.functions, checkFunction primProgram func = .ok () := by
    intro func hfunc
    simp only [primProgram, primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfunc
    rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [checkFunction, range31, pAdd, pSub, pMul, pPred, pBeq, pBle, pBlt, pDiv, pMod,
        MutTy.checkNames, findDuplicate, inferType, inferTypes, checkArms, checkPattern,
        patternTypes, patternTypesList, checkHintType, requirePointerFree, requireType,
        MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand, MutTy.layoutWith,
        MutLayout.pointerFree, MutProgram.findSignature?, MutProgram.findFunction?,
        MutProgram.findMap?, primProgram, primFunctions, primMaps, u8RangeMap, u7RangeMap,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have hloop := forIn_unit_eq_ok _ _ hfns
  simp only [hdecl, hdup, htbl]
  rw [hloop]
  rfl

theorem primProgram_goldilocks_typecheck : typecheck (primProgram.toField GF) = .ok () :=
  primProgram_toField_typecheck goldilocks_smallCast

/-! ## Big-Step Inversion Helpers -/

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_literal_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {v : F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.literal v) s res s') :
    res = .field v ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

private theorem evalExpr_var_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s') :
    locals.find? (·.1 == name) = some (name, res) ∧ s' = s := by
  cases h with
  | var hfind => exact ⟨hfind, rfl⟩

private theorem evalExpr_var_eq {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s')
    (hlookup : locals.find? (·.1 == name) = some (name, v)) :
    res = v ∧ s' = s := by
  obtain ⟨hfind, rfl⟩ := evalExpr_var_inv h
  rw [hlookup] at hfind
  exact ⟨(Prod.mk.inj (Option.some.inj hfind)).2.symm, rfl⟩

private theorem evalExpr_seq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue .wildcard e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧ EvalExpr prog locals e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

private theorem evalExpr_call1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e]) s res s') :
    ∃ v mid, EvalExpr prog locals e s v mid ∧ EvalFn prog name [v] mid res s' := by
  cases h with
  | call hargs hfn =>
    cases hargs with
    | cons he hnil =>
      cases hnil
      exact ⟨_, _, he, hfn⟩

private theorem evalExpr_assertEq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {a : Aiur.Assertion} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.assertEq a l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      x = y ∧ res = .tuple [] := by
  cases h with
  | assertEq hl hr hop =>
    obtain ⟨_, hxy, hres⟩ := evalAssertEq_ok.mp hop
    exact ⟨_, _, _, hl, hr, hxy, hres⟩

private theorem evalExpr_binary_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {op : Aiur.BinOp} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.binary op l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      evalBinOp op x y = .ok res := by
  cases h with
  | binary hl hr hop => exact ⟨_, _, _, hl, hr, hop⟩

private theorem evalExpr_tuple_nil_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple []) s res s') :
    res = .tuple [] ∧ s' = s := by
  cases h with
  | tuple hargs =>
    cases hargs
    exact ⟨rfl, rfl⟩

private theorem evalFn_fn_inv {prog : MutProgram F} {name : String} {func : MutFunction F}
    (hfn : prog.findFunction? name = some func)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog name args s res s') :
    EvalExpr prog ((func.params.map Prod.fst).zip args) func.body s res s' := by
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [hfn] at hfn'
      cases hfn'
      exact hbody
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [hfn] at hnone
      cases hnone

omit [Field F] [DecidableEq F] in
private theorem toConstant?_singleton_eq_field {v : MutSourceValue F} {x : F}
    (h : (MutValue.tuple [v]).toConstant? = some (.tuple [.field x])) :
    v = .field x := by
  cases v with
  | field y =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure, Option.some.injEq,
      MutValue.tuple.injEq, List.cons.injEq, MutValue.field.injEq, and_true] at h
    rw [h]
  | ptr _ _ | mutPtr _ _ =>
    simp [MutValue.toConstant?, List.mapM_cons, Functor.map, Option.map, bind, Option.bind] at h
  | tuple items =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure] at h
    cases h' : items.mapM MutValue.toConstant? <;> simp [h'] at h
  | construct e c args =>
    simp only [MutValue.toConstant?, List.mapM_cons, List.mapM_nil, Functor.map,
      Option.map, bind, Option.bind, pure] at h
    cases h' : args.mapM MutValue.toConstant? <;> simp [h'] at h

/-- Generic soundness for a precommitted range-check map over `[0 .. bound - 1]`. -/
private theorem rangeMap_sound {prog : MutProgram F} {mapName inName outName : String}
    {bound : Nat} {m : MutMapDecl}
    (hm : m = { name := mapName, params := [("x", .field)], result := .tuple [],
                input := inName, output := outName })
    (hnoFn : prog.findFunction? mapName = none)
    (hmap : prog.findMap? mapName = some m)
    (hin : prog.findTable? inName = some
      { name := inName, rowType := .tuple [.field],
        rows := (rangeInRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    (hout : prog.findTable? outName = some
      { name := outName, rowType := .tuple [],
        rows := (rangeOutRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog mapName [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < bound ∧ v = .field (n : F) := by
  subst hm
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨_, hfn, _, _, _, _⟩ := fnCase
      rw [hnoFn] at hfn
      cases hfn
    · obtain ⟨c, _, hlookup, rfl, rfl⟩ := mapCase
      unfold lookupMap at hlookup
      simp only [hmap, List.length_singleton, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte] at hlookup
      obtain ⟨_, _, rest⟩ := Aiur.except_bind_ok.mp hlookup
      cases hkey : (MutValue.tuple [v]).toConstant? with
      | none => simp [hkey] at rest
      | some key =>
        simp only [hkey] at rest
        set rows := prog.mapRows
          { name := mapName, params := [("x", .field)], result := .tuple [],
            input := inName, output := outName } with hrowsDef
        cases hrow : rows.find? (fun row => decide (row.1 = key)) with
        | none => simp [hrow] at rest
        | some pair =>
          rcases pair with ⟨inRow, outRow⟩
          simp only [hrow] at rest
          split at rest
          · simp [bind, Except.bind] at rest
          · simp only [Aiur.except_pure_ok] at rest
            subst c
            have hmem := List.mem_of_find?_eq_some hrow
            have hpred := List.find?_some hrow
            simp only [decide_eq_true_eq] at hpred
            rw [hrowsDef] at hmem
            simp only [MutProgram.mapRows, hin, hout] at hmem
            have hinMem : inRow ∈ (rangeInRows bound).map (MutConstant.map (Nat.cast : Nat → F)) :=
              (List.of_mem_zip hmem).1
            have houtMem : outRow ∈ (rangeOutRows bound).map (MutConstant.map (Nat.cast : Nat → F)) :=
              (List.of_mem_zip hmem).2
            simp only [rangeOutRows, List.mem_map, List.mem_replicate] at houtMem
            rcases houtMem with ⟨_, ⟨_, rfl⟩, rfl⟩
            simp only [MutConstant.map, MutConstant.toExpr, List.map_nil] at hbody
            obtain ⟨rfl, rfl⟩ := evalExpr_tuple_nil_inv hbody
            simp only [rangeInRows, List.mem_map, List.mem_range] at hinMem
            rcases hinMem with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
            simp only [MutConstant.map, List.map_cons, List.map_nil] at hpred
            rw [← hpred] at hkey
            exact ⟨rfl, rfl, n, hn, toConstant?_singleton_eq_field hkey⟩

theorem u8_range_sound {prog : MutProgram F} (hp : HasPrims prog)
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u8_range" [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < 256 ∧ v = .field (n : F) :=
  rangeMap_sound rfl hp.u8NotFn hp.u8Map hp.u8InTable hp.u8OutTable hev

theorem u7_range_sound {prog : MutProgram F} (hp : HasPrims prog)
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "u7_range" [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < 128 ∧ v = .field (n : F) :=
  rangeMap_sound rfl hp.u7NotFn hp.u7Map hp.u7InTable hp.u7OutTable hev

/-! ## Backward Soundness of All 10 Pure `no_memoize` Helpers -/

/-- `p_range31` verifies `∃ n < natLimit, x = (n : F)` and leaves `(heap, ram)` unchanged. -/
theorem range31_sound {prog : MutProgram F} (hp : HasPrims prog)
    {x : F} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_range31" [.field x] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ res = .tuple [] ∧
      ∃ n : Nat, n < natLimit ∧ x = (n : F) := by
  have hfn := hp.hasFn range31 (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [range31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hkey _ =>
      obtain ⟨_, rfl⟩ := evalExpr_var_inv hkey
      cases hval : MutConstant.toValue _ with
      | field _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
        rw [hval] at hpat; simp [MutPattern.bindings] at hpat
      | tuple vs =>
        rw [hval] at hpat
        rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
        all_goals
          try (simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind] at hpat; done)
        simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
          pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        obtain ⟨_, _, hc0, hrest1⟩ := evalExpr_seq_inv hrest
        obtain ⟨_, _, hv0, hfn0⟩ := evalExpr_call1_inv hc0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv0 rfl
        obtain ⟨rfl, _, n0, hn0, rfl⟩ := u8_range_sound hp hfn0
        obtain ⟨_, _, hc1, hrest2⟩ := evalExpr_seq_inv hrest1
        obtain ⟨_, _, hv1, hfn1⟩ := evalExpr_call1_inv hc1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨rfl, _, n1, hn1, rfl⟩ := u8_range_sound hp hfn1
        obtain ⟨_, _, hc2, hrest3⟩ := evalExpr_seq_inv hrest2
        obtain ⟨_, _, hv2, hfn2⟩ := evalExpr_call1_inv hc2
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
        obtain ⟨rfl, _, n2, hn2, rfl⟩ := u8_range_sound hp hfn2
        obtain ⟨_, _, hc3, hrest4⟩ := evalExpr_seq_inv hrest3
        obtain ⟨_, _, hv3, hfn3⟩ := evalExpr_call1_inv hc3
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
        obtain ⟨rfl, _, n3, hn3, rfl⟩ := u7_range_sound hp hfn3
        obtain ⟨lx, rx, _, hlx, hrx, heqxy, rfl⟩ := evalExpr_assertEq_inv hrest4
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨r111, r112, _, hr111, hr112, hop111⟩ := evalExpr_binary_inv hr11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr111 rfl
        obtain ⟨m1l, m1r, _, hm1l, hm1r, hmop1⟩ := evalExpr_binary_inv hr112
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm1l
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1r rfl
        simp only [evalBinOp, Except.ok.injEq] at hmop1; subst hmop1
        simp only [evalBinOp, Except.ok.injEq] at hop111; subst hop111
        obtain ⟨m2l, m2r, _, hm2l, hm2r, hmop2⟩ := evalExpr_binary_inv hr12
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm2l
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2r rfl
        simp only [evalBinOp, Except.ok.injEq] at hmop2; subst hmop2
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨m3l, m3r, _, hm3l, hm3r, hmop3⟩ := evalExpr_binary_inv hr2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hm3l
        obtain ⟨rfl, hst⟩ := evalExpr_var_eq hm3r rfl
        cases hst
        simp only [evalBinOp, Except.ok.injEq] at hmop3; subst hmop3
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at heqxy
        refine ⟨rfl, rfl, rfl, n0 + 256 * n1 + 65536 * n2 + 16777216 * n3, ?_, ?_⟩
        · unfold natLimit; omega
        · rw [heqxy]
          push_cast
          ring

/-- Helper to invert `EvalFn prog "p_range31" [v] s res s'` when `v` is not yet known to be `.field`. -/
private theorem range31_sound_val {prog : MutProgram F} (hp : HasPrims prog)
    {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_range31" [v] s res s') :
    s' = s ∧ res = .tuple [] ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F) := by
  have hfn : prog.findFunction? "p_range31" = some (range31.map Nat.cast) :=
    hp.hasFn range31 (by simp [primFunctions])
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', hparamTys, _, _, _⟩ := fnCase
      rw [hfn] at hfn'
      cases hfn'
      cases v with
      | field x =>
        rcases s with ⟨h, r⟩
        rcases s' with ⟨h', r'⟩
        obtain ⟨rfl, rfl, rfl, n, hn, rfl⟩ := range31_sound hp (.intro hprep hbody)
        exact ⟨rfl, rfl, n, hn, rfl⟩
      | tuple _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
        simp [range31, MutFunction.map, MutValue.type] at hparamTys
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [hfn] at hnone
      cases hnone

/-- Helper inverting the shared `(v1, v2)` hint prefix of `p_sub`, `p_ble`, `p_blt`, `p_div`, `p_mod`. -/
private theorem evalExpr_pairHint_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch : String} {k1 k2 : MutExpr F} {n1 n2 : String} {body : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [k1, k2]) ch) body) s res s')
    (hk1 : ∀ v mid, EvalExpr prog locals k1 s v mid → mid = s)
    (hk2 : ∀ v mid, EvalExpr prog locals k2 s v mid → mid = s) :
    ∃ v1 v2, EvalExpr prog ((n1, v1) :: (n2, v2) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hkey _ =>
      cases hkey with
      | tuple hargs =>
        cases hargs with
        | cons he1 htail =>
          cases htail with
          | cons he2 hnil =>
            cases hnil
            have hm1 := hk1 _ _ he1
            subst hm1
            have hm2 := hk2 _ _ he2
            subst hm2
            cases hval : MutConstant.toValue _ with
            | field _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
              rw [hval] at hpat; simp [MutPattern.bindings] at hpat
            | tuple vs =>
              rw [hval] at hpat
              rcases vs with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
              all_goals
                try (simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind] at hpat; done)
              simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              exact ⟨v1, v2, hrest⟩

/-- Backward soundness of `p_add`. -/
theorem p_add_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_add" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a + b < natLimit ∧
      res = .field ((a + b : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natAdd [a, b] = some (.nat (a + b)) := by
  have hfn := hp.hasFn pAdd (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pAdd, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | letValue hval hpat hrest =>
    simp only [MutPattern.bindings, Option.some.injEq] at hpat; subst hpat
    obtain ⟨xa, xb, _, hxa, hxb, hop⟩ := evalExpr_binary_inv hval
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxa rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxb rfl
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_seq_inv hrest
    obtain ⟨_, _, hvs, hf31⟩ := evalExpr_call1_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvs rfl
    obtain ⟨rfl, _, n, hn, hcast⟩ := range31_sound_val hp hf31
    simp only [MutValue.field.injEq] at hcast
    have heq : a + b = n := sc.inj (by unfold natLimit castBound at *; omega)
      (by unfold natLimit castBound at *; omega) (by push_cast; exact hcast)
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
    cases hst
    exact ⟨rfl, rfl, by omega, by push_cast; rfl, rfl⟩

/-- Backward soundness of `p_sub` (saturating `Nat.sub`). -/
theorem p_sub_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_sub" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a - b < natLimit ∧
      res = .field ((a - b : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natSub [a, b] = some (.nat (a - b)) := by
  have hfn := hp.hasFn pSub (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pSub, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vlt, vdiff, hrest⟩ := evalExpr_pairHint_inv hbody
    (fun _ _ h => (evalExpr_var_inv h).2) (fun _ _ h => (evalExpr_var_inv h).2)
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, _, d, hd, rfl⟩ := range31_sound_val hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨hvlt, rfl⟩ := evalExpr_var_eq hscrut rfl
    rw [hvlt] at hsel
    cases vlt with
    | tuple _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
      simp [selectArm, MutPattern.bindings] at hsel
    | field lt =>
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases hlt0 : ((0 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        simp only [MutValue.field.injEq] at hxy
        have hnat : a = b + d := sc.inj (by unfold natLimit castBound at *; omega)
          (by unfold natLimit castBound at *; omega) (by push_cast; exact hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
        cases hst
        have hsub : a - b = d := by omega
        exact ⟨rfl, rfl, by omega, by rw [hsub], rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
        by_cases hlt1 : ((1 : Nat) : F) = lt
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
          obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
          obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
          obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
          simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
          simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
          simp only [MutValue.field.injEq] at hxy
          have hnat : b = a + 1 + d := sc.inj (by unfold natLimit castBound at *; omega)
            (by unfold natLimit castBound at *; omega) (by push_cast; simpa using hxy)
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
          cases hst
          have hsub : a - b = 0 := by omega
          exact ⟨rfl, rfl, by unfold natLimit; omega, by rw [hsub], rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
          cases hsel

/-- Backward soundness of `p_mul`. -/
theorem p_mul_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mul" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a * b < natLimit ∧
      res = .field ((a * b : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natMul [a, b] = some (.nat (a * b)) := by
  have hfn := hp.hasFn pMul (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pMul, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | letValue hval hpat hrest =>
    simp only [MutPattern.bindings, Option.some.injEq] at hpat; subst hpat
    obtain ⟨xa, xb, _, hxa, hxb, hop⟩ := evalExpr_binary_inv hval
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxa rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxb rfl
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_seq_inv hrest
    obtain ⟨_, _, hvp, hf31⟩ := evalExpr_call1_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvp rfl
    obtain ⟨rfl, _, n, hn, hcast⟩ := range31_sound_val hp hf31
    simp only [MutValue.field.injEq] at hcast
    have hmulBound : a * b < castBound := by
      have h1 : a * b < natLimit * natLimit := Nat.mul_lt_mul_of_lt_of_lt ha hb
      have h2 : natLimit * natLimit < castBound := by unfold natLimit castBound; omega
      exact lt_trans h1 h2
    have heq : a * b = n := sc.inj hmulBound
      (by unfold natLimit castBound at *; omega) (by push_cast; exact hcast)
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
    cases hst
    exact ⟨rfl, rfl, by omega, by push_cast; rfl, rfl⟩

/-- Backward soundness of `p_pred`. -/
theorem p_pred_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a : Nat} (ha : a < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_pred" [.field (a : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a - 1 < natLimit ∧
      res = .field ((a - 1 : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natPred [a] = some (.nat (a - 1)) := by
  have hfn := hp.hasFn pPred (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pPred, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases ha0 : ((0 : Nat) : F) = (a : F)
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have haZero : a = 0 := (sc.inj (by unfold castBound; omega)
        (by unfold natLimit castBound at *; omega) ha0).symm
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      subst haZero
      exact ⟨rfl, rfl, by unfold natLimit; omega, rfl, rfl⟩
    · simp only [ha0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have haPos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact absurd rfl ha0
        · exact hpos
      obtain ⟨xa, x1, _, hxa, hx1, hop⟩ := evalExpr_binary_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxa rfl
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hx1
      cases hst
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      refine ⟨rfl, rfl, by omega, ?_, rfl⟩
      congr 1
      have hcast : ((a - 1 : Nat) : F) + ((1 : Nat) : F) = (a : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel haPos]
      calc (a : F) - ((1 : Nat) : F)
          = ((a - 1 : Nat) : F) + ((1 : Nat) : F) - ((1 : Nat) : F) := by rw [hcast]
        _ = ((a - 1 : Nat) : F) := by ring

/-- Backward soundness of `p_beq`. -/
theorem p_beq_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_beq" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (a == b) < natLimit ∧
      res = .field ((boolToNat (a == b) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBeq [a, b] = some (.bool (a == b)) := by
  have hfn := hp.hasFn pBeq (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pBeq, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨xa, xb, _, hxa, hxb, hop⟩ := evalExpr_binary_inv hscrut
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxa rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxb rfl
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hdiff : ((0 : Nat) : F) = (a : F) - (b : F)
    · simp only [hdiff, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have habF : (a : F) = (b : F) := sub_eq_zero.mp (by simpa using hdiff.symm)
      have hab : a = b := sc.inj (by unfold natLimit castBound at *; omega)
        (by unfold natLimit castBound at *; omega) habF
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      subst hab
      exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [boolToNat], rfl⟩
    · simp only [hdiff, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hne : a ≠ b := by
        intro heq
        subst heq
        apply hdiff
        simp
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      have hbeq : (a == b) = false := beq_false_of_ne hne
      exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [hbeq, boolToNat], rfl⟩

/-- Backward soundness of `p_ble`. -/
theorem p_ble_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_ble" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (decide (a ≤ b)) < natLimit ∧
      res = .field ((boolToNat (decide (a ≤ b)) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBle [a, b] = some (.bool (decide (a ≤ b))) := by
  have hfn := hp.hasFn pBle (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pBle, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vle, vdiff, hrest⟩ := evalExpr_pairHint_inv hbody
    (fun _ _ h => (evalExpr_var_inv h).2) (fun _ _ h => (evalExpr_var_inv h).2)
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, _, d, hd, rfl⟩ := range31_sound_val hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨hvle, rfl⟩ := evalExpr_var_eq hscrut rfl
    rw [hvle] at hsel
    cases vle with
    | tuple _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
      simp [selectArm, MutPattern.bindings] at hsel
    | field le =>
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases hle0 : ((0 : Nat) : F) = le
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle0)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at hxy
        have hnat : a = b + 1 + d := sc.inj (by unfold natLimit castBound at *; omega)
          (by unfold natLimit castBound at *; omega) (by push_cast; simpa using hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        have hdec : decide (a ≤ b) = false := decide_eq_false (by omega)
        exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [hdec, boolToNat], rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle0)] at hsel
        by_cases hle1 : ((1 : Nat) : F) = le
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
          obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
          obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
          simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
          simp only [MutValue.field.injEq] at hxy
          have hnat : b = a + d := sc.inj (by unfold natLimit castBound at *; omega)
            (by unfold natLimit castBound at *; omega) (by push_cast; exact hxy)
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
          cases hst
          have hdec : decide (a ≤ b) = true := decide_eq_true (by omega)
          exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [hdec, boolToNat], rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle1)] at hsel
          cases hsel

/-- Backward soundness of `p_blt`. -/
theorem p_blt_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_blt" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ boolToNat (decide (a < b)) < natLimit ∧
      res = .field ((boolToNat (decide (a < b)) : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natBlt [a, b] = some (.bool (decide (a < b))) := by
  have hfn := hp.hasFn pBlt (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pBlt, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vlt, vdiff, hrest⟩ := evalExpr_pairHint_inv hbody
    (fun _ _ h => (evalExpr_var_inv h).2) (fun _ _ h => (evalExpr_var_inv h).2)
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, _, d, hd, rfl⟩ := range31_sound_val hp hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨hvlt, rfl⟩ := evalExpr_var_eq hscrut rfl
    rw [hvlt] at hsel
    cases vlt with
    | tuple _ | ptr _ _ | mutPtr _ _ | construct _ _ _ =>
      simp [selectArm, MutPattern.bindings] at hsel
    | field lt =>
      simp only [selectArm, MutPattern.bindings] at hsel
      by_cases hlt0 : ((0 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        simp only [MutValue.field.injEq] at hxy
        have hnat : a = b + d := sc.inj (by unfold natLimit castBound at *; omega)
          (by unfold natLimit castBound at *; omega) (by push_cast; exact hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        have hdec : decide (a < b) = false := decide_eq_false (by omega)
        exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [hdec, boolToNat], rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
        by_cases hlt1 : ((1 : Nat) : F) = lt
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
          obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
          obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
          obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
          simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
          simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
          simp only [MutValue.field.injEq] at hxy
          have hnat : b = a + 1 + d := sc.inj (by unfold natLimit castBound at *; omega)
            (by unfold natLimit castBound at *; omega) (by push_cast; simpa using hxy)
          obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
          cases hst
          have hdec : decide (a < b) = true := decide_eq_true (by omega)
          exact ⟨rfl, rfl, boolToNat_lt_natLimit _, by simp [hdec, boolToNat], rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
          cases hsel

/-- Shared inversion of the nonzero branch of `p_div` and `p_mod`. -/
private theorem divmod_nonzero_inv {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {msg : String} {retExpr : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (hbr : EvalExpr prog [("a", .field (a : F)), ("b", .field (b : F))]
      (.letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "a", .var "b"]) "prim.divmod")
        (.letValue .wildcard (.call "p_range31" [.var "q"])
          (.letValue .wildcard (.call "p_range31" [.var "r"])
            (.letValue .wildcard
              (.assertEq { message := some msg, runtimeCheck := true }
                (.var "a") (.binary .add (.binary .mul (.var "b") (.var "q")) (.var "r")))
              (.letValue .wildcard
                (.call "p_range31" [.binary .sub (.binary .sub (.var "b") (.literal ((1 : Nat) : F))) (.var "r")])
                retExpr))))) s res s') :
    EvalExpr prog
      [("q", .field ((a / b : Nat) : F)), ("r", .field ((a % b : Nat) : F)),
       ("a", .field (a : F)), ("b", .field (b : F))]
      retExpr s res s' ∧
      a / b < natLimit ∧ a % b < natLimit := by
  obtain ⟨vq, vr, hrest⟩ := evalExpr_pairHint_inv hbr
    (fun _ _ h => (evalExpr_var_inv h).2) (fun _ _ h => (evalExpr_var_inv h).2)
  obtain ⟨_, _, hcq, hrest1⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvq, hfq⟩ := evalExpr_call1_inv hcq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvq rfl
  obtain ⟨rfl, _, q, hq, rfl⟩ := range31_sound_val hp hfq
  obtain ⟨_, _, hcr, hrest2⟩ := evalExpr_seq_inv hrest1
  obtain ⟨_, _, hvr, hfr⟩ := evalExpr_call1_inv hcr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvr rfl
  obtain ⟨rfl, _, r, hr, rfl⟩ := range31_sound_val hp hfr
  obtain ⟨_, _, hass, hrest3⟩ := evalExpr_seq_inv hrest2
  obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
  obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
  obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr12 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  simp only [MutValue.field.injEq] at hxy
  obtain ⟨_, _, hcd, hret⟩ := evalExpr_seq_inv hrest3
  obtain ⟨_, _, hvd, hfd⟩ := evalExpr_call1_inv hcd
  obtain ⟨d1, d2, _, hd1, hd2, hdop⟩ := evalExpr_binary_inv hvd
  obtain ⟨d11, d12, _, hd11, hd12, hdop1⟩ := evalExpr_binary_inv hd1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd11 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hd12
  simp only [evalBinOp, Except.ok.injEq] at hdop1; subst hdop1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd2 rfl
  simp only [evalBinOp, Except.ok.injEq] at hdop; subst hdop
  obtain ⟨rfl, _, d, hd, hcastD⟩ := range31_sound_val hp hfd
  simp only [MutValue.field.injEq] at hcastD
  have hcastD' : (b : F) - (1 : F) - (r : F) = (d : F) := by simpa using hcastD
  have hbEq : (b : F) = ((1 + r + d : Nat) : F) := by
    push_cast
    calc (b : F)
        = (b : F) - (1 : F) - (r : F) + (1 : F) + (r : F) := by ring
      _ = (d : F) + (1 : F) + (r : F) := by rw [hcastD']
      _ = 1 + (r : F) + (d : F) := by ring
  have hbNat : b = 1 + r + d := sc.inj
    (by unfold natLimit castBound at *; omega)
    (by unfold natLimit castBound at *; omega) hbEq
  have hrb : r < b := by omega
  have haBound : b * q + r < castBound := by
    have h1 : b * q < natLimit * natLimit := Nat.mul_lt_mul_of_lt_of_lt hb hq
    have h2 : natLimit * natLimit + natLimit < castBound := by unfold natLimit castBound; omega
    omega
  have haNat : a = b * q + r := sc.inj
    (by unfold natLimit castBound at *; omega) haBound (by push_cast; exact hxy)
  have hdiv : a / b = q := by
    rw [haNat, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < b),
      Nat.div_eq_of_lt hrb, Nat.zero_add]
  have hmod : a % b = r := by
    rw [haNat, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb]
  rw [← hdiv] at hret hq
  rw [← hmod] at hret hr
  exact ⟨hret, hq, hr⟩

/-- Backward soundness of `p_div` (`a / 0 = 0`). -/
theorem p_div_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_div" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a / b < natLimit ∧
      res = .field ((a / b : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natDiv [a, b] = some (.nat (a / b)) := by
  have hsem : IxCC.Lam.Prim.sem .natDiv [a, b] = some (.nat (a / b)) := by
    change some (IxCC.Src.PrimResult.nat (if b == 0 then 0 else a / b)) =
      some (IxCC.Src.PrimResult.nat (a / b))
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [beq_false_of_ne hb0]
  have hfn := hp.hasFn pDiv (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pDiv, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hb0 : ((0 : Nat) : F) = (b : F)
    · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hbZero : b = 0 := (sc.inj (by unfold castBound; omega)
        (by unfold natLimit castBound at *; omega) hb0).symm
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hbr
      cases hst
      subst hbZero
      exact ⟨rfl, rfl, by unfold natLimit; omega, by simp, hsem⟩
    · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨hret, hdivLt, _⟩ := divmod_nonzero_inv hp sc ha hb hbr
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
      cases hst
      exact ⟨rfl, rfl, hdivLt, rfl, hsem⟩

/-- Backward soundness of `p_mod` (`a % 0 = a`). -/
theorem p_mod_sound {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_mod" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a % b < natLimit ∧
      res = .field ((a % b : Nat) : F) ∧
      IxCC.Lam.Prim.sem .natMod [a, b] = some (.nat (a % b)) := by
  have hsem : IxCC.Lam.Prim.sem .natMod [a, b] = some (.nat (a % b)) := by
    change some (IxCC.Src.PrimResult.nat (if b == 0 then a else a % b)) =
      some (IxCC.Src.PrimResult.nat (a % b))
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [beq_false_of_ne hb0]
  have hfn := hp.hasFn pMod (by simp [primFunctions])
  have hbody := evalFn_fn_inv hfn hev
  simp only [pMod, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_right] at hbody
  cases hbody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hb0 : ((0 : Nat) : F) = (b : F)
    · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hbZero : b = 0 := (sc.inj (by unfold castBound; omega)
        (by unfold natLimit castBound at *; omega) hb0).symm
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr rfl
      cases hst
      subst hbZero
      exact ⟨rfl, rfl, by simpa using ha, by simp, hsem⟩
    · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨hret, _, hmodLt⟩ := divmod_nonzero_inv hp sc ha hb hbr
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
      cases hst
      exact ⟨rfl, rfl, hmodLt, rfl, hsem⟩

end Soundness

/-! ## Executable `MutHintProvider` & Completeness (`primHints_valid`) -/

/-- Host hint dispatcher for all `PrimSpec` hint channels, parameterized by a canonical
field-to-`Nat` decoder `toNat`. -/
def primDispatcherWith {F : Type} [NatCast F] (toNat : F → Nat) : MutHintDispatcher F
  | "prim.range31", .field x =>
      let n := toNat x
      .ok (.tuple [
        .field ((n % 256 : Nat) : F),
        .field (((n / 256) % 256 : Nat) : F),
        .field (((n / 65536) % 256 : Nat) : F),
        .field (((n / 16777216) % 128 : Nat) : F)
      ])
  | "prim.sub", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if an < bn then .ok (.tuple [.field ((1 : Nat) : F), .field ((bn - an - 1 : Nat) : F)])
      else .ok (.tuple [.field ((0 : Nat) : F), .field ((an - bn : Nat) : F)])
  | "prim.blt", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if an < bn then .ok (.tuple [.field ((1 : Nat) : F), .field ((bn - an - 1 : Nat) : F)])
      else .ok (.tuple [.field ((0 : Nat) : F), .field ((an - bn : Nat) : F)])
  | "prim.ble", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if an ≤ bn then .ok (.tuple [.field ((1 : Nat) : F), .field ((bn - an : Nat) : F)])
      else .ok (.tuple [.field ((0 : Nat) : F), .field ((an - bn - 1 : Nat) : F)])
  | "prim.divmod", .tuple [.field a, .field b] =>
      let an := toNat a
      let bn := toNat b
      if bn == 0 then .ok (.tuple [.field ((0 : Nat) : F), .field a])
      else .ok (.tuple [.field ((an / bn : Nat) : F), .field ((an % bn : Nat) : F)])
  | _, _ => .error .unavailable

/-- Checked `MutHintProvider` for any field `F` and enum declarations `decls`. -/
def primHintsWith {F : Type} [NatCast F] (toNat : F → Nat) (decls : MutDeclarations := []) :
    MutHintProvider F decls :=
  MutHintProvider.checked decls (primDispatcherWith toNat)

/-- Checked Goldilocks `MutHintProvider` for `Aiur.Mutable.eval` / `Aiur.Mutable.run`. -/
def primHints (decls : MutDeclarations := []) : MutHintProvider GF decls :=
  primHintsWith ZMod.val decls

theorem goldilocks_val_natCast_lt {n : Nat} (hn : n < natLimit) :
    ZMod.val (n : GF) = n :=
  ZMod.val_natCast_of_lt (lt_trans hn (by decide : natLimit < Aiur.Library.U32.Goldilocks.modulus))

section Completeness

variable {F : Type} [Field F] [DecidableEq F]

private theorem find?_zip_range_replicate {α β : Type} [DecidableEq α]
    (f : Nat → α) (v : β) (n k : Nat) (hk : k < n) :
    (((List.range n).map f).zip (List.replicate n v)).find? (fun row => decide (row.1 = f k)) =
      some (f k, v) := by
  have hmem : (f k, v) ∈ ((List.range n).map f).zip (List.replicate n v) := by
    rw [List.mem_iff_getElem]
    refine ⟨k, by simp [hk], ?_⟩
    simp
  cases h : (((List.range n).map f).zip (List.replicate n v)).find?
      (fun row => decide (row.1 = f k)) with
  | none =>
    have hfalse := (List.find?_eq_none.mp h) (f k, v) hmem
    simp at hfalse
  | some pair =>
    rcases pair with ⟨r1, r2⟩
    have hr1 : r1 = f k := by simpa using List.find?_some h
    have hr2 : r2 = v := by
      have hm := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
      exact (List.mem_replicate.mp hm).2
    rw [hr1, hr2]

private theorem lookupMap_range_ok {prog : MutProgram F} {mapName inName outName : String}
    {bound : Nat} {m : MutMapDecl}
    (hm : m = { name := mapName, params := [("x", .field)], result := .tuple [],
                input := inName, output := outName })
    (hmap : prog.findMap? mapName = some m)
    (hin : prog.findTable? inName = some
      { name := inName, rowType := .tuple [.field],
        rows := (rangeInRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    (hout : prog.findTable? outName = some
      { name := outName, rowType := .tuple [],
        rows := (rangeOutRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    {k : Nat} (hk : k < bound) :
    lookupMap prog mapName ([.field (k : F)] : List (MutSourceValue F)) = .ok (.tuple []) := by
  subst hm
  have hfind : (prog.mapRows
      { name := mapName, params := [("x", .field)], result := .tuple [],
        input := inName, output := outName }).find?
      (fun row => decide (row.1 = (.tuple [.field (k : F)] : MutConstant F))) =
      some ((.tuple [.field (k : F)] : MutConstant F), (.tuple [] : MutConstant F)) := by
    simp only [MutProgram.mapRows, hin, hout, rangeInRows, rangeOutRows, List.map_map,
      List.map_replicate, Function.comp_def, MutConstant.map, List.map_cons, List.map_nil]
    exact find?_zip_range_replicate
      (fun i => (.tuple [.field (i : F)] : MutConstant F))
      (.tuple [] : MutConstant F) bound k hk
  unfold lookupMap
  simp [hmap, MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
    hfind, bind, Except.bind, pure, Except.pure]

private theorem evalExprWith_rangeMap {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat}
    {mapName inName outName : String} {bound : Nat} {m : MutMapDecl}
    (hm : m = { name := mapName, params := [("x", .field)], result := .tuple [],
                input := inName, output := outName })
    (hnoFn : prog.findFunction? mapName = none)
    (hmap : prog.findMap? mapName = some m)
    (hin : prog.findTable? inName = some
      { name := inName, rowType := .tuple [.field],
        rows := (rangeInRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    (hout : prog.findTable? outName = some
      { name := outName, rowType := .tuple [],
        rows := (rangeOutRows bound).map (MutConstant.map (Nat.cast : Nat → F)) })
    {varName : String} {k : Nat} (hk : k < bound)
    (hvar : locals.find? (·.1 == varName) = some (varName, .field (k : F)))
    (fuel : Nat) (store : MutStore F) :
    evalExprWith prog hints locals (fuel + 2) (.call mapName [.var varName]) store =
      .ok (.tuple [], store) := by
  have hlu := lookupMap_range_ok hm hmap hin hout hk
  have hprep : prepareCall prog mapName ([.field (k : F)] : List (MutSourceValue F)) =
      .ok ([], .tuple []) := by
    simp [prepareCall, hnoFn, hlu, bind, Except.bind, pure, Except.pure, MutConstant.toExpr]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, evalExprWith]
  simp [evalExprWith, hvar, hprep, bind, StateT.bind, pure, StateT.pure, Except.bind,
    Except.pure, Except.map]

private theorem evalExprWith_range31_body {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {x : Nat} (hx : x < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [("x", .field (x : F))] (fuel + 11)
      (range31.body.map Nat.cast) store = .ok (.tuple [], store) := by
  let b0 := x % 256
  let b1 := (x / 256) % 256
  let b2 := (x / 65536) % 256
  let b3 := (x / 16777216) % 128
  have hb0 : b0 < 256 := Nat.mod_lt _ (by omega)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by omega)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by omega)
  have hb3 : b3 < 128 := Nat.mod_lt _ (by omega)
  have hsumNat : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by
    change x % 256 + 256 * ((x / 256) % 256) + 65536 * ((x / 65536) % 256) +
      16777216 * ((x / 16777216) % 128) = x
    unfold natLimit at hx
    omega
  have hsumF : (x : F) = (b0 : F) + ((256 : Nat) : F) * (b1 : F) +
      ((65536 : Nat) : F) * (b2 : F) + ((16777216 : Nat) : F) * (b3 : F) := by
    rw [← hsumNat]; push_cast; ring
  have hhint :
      primHintsWith toNat prog.enums "prim.range31" (.field (x : F))
        (.tuple [.field, .field, .field, .field]) =
      .ok ⟨.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed, hto x hx,
      b0, b1, b2, b3, bind, Except.bind, pure, Except.pure]
  let loc : MutEnvironment F Nat :=
    [("b0", .field (b0 : F)), ("b1", .field (b1 : F)),
     ("b2", .field (b2 : F)), ("b3", .field (b3 : F)), ("x", .field (x : F))]
  have hc0 : evalExprWith prog (primHintsWith toNat prog.enums) loc (fuel + 9)
      (.call "u8_range" [.var "b0"]) store = .ok (.tuple [], store) :=
    evalExprWith_rangeMap rfl hp.u8NotFn hp.u8Map hp.u8InTable hp.u8OutTable hb0
      (by simp [loc]) (fuel + 7) store
  have hc1 : evalExprWith prog (primHintsWith toNat prog.enums) loc (fuel + 8)
      (.call "u8_range" [.var "b1"]) store = .ok (.tuple [], store) :=
    evalExprWith_rangeMap rfl hp.u8NotFn hp.u8Map hp.u8InTable hp.u8OutTable hb1
      (by simp [loc]) (fuel + 6) store
  have hc2 : evalExprWith prog (primHintsWith toNat prog.enums) loc (fuel + 7)
      (.call "u8_range" [.var "b2"]) store = .ok (.tuple [], store) :=
    evalExprWith_rangeMap rfl hp.u8NotFn hp.u8Map hp.u8InTable hp.u8OutTable hb2
      (by simp [loc]) (fuel + 5) store
  have hc3 : evalExprWith prog (primHintsWith toNat prog.enums) loc (fuel + 6)
      (.call "u7_range" [.var "b3"]) store = .ok (.tuple [], store) :=
    evalExprWith_rangeMap rfl hp.u7NotFn hp.u7Map hp.u7InTable hp.u7OutTable hb3
      (by simp [loc]) (fuel + 4) store
  simp only [range31, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, evalExprWith]
  have hstep1 : evalExprWith prog (primHintsWith toNat prog.enums) [("x", .field (x : F))]
      (fuel + 10) (.hint (.tuple [.field, .field, .field, .field]) (.var "x") "prim.range31")
      store = .ok (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)],
        store) := by
    rw [show fuel + 10 = (fuel + 9) + 1 by omega, evalExprWith]
    simp [evalExprWith, hhint, MutConstant.toValue, MutValue.mapAddress, bind, StateT.bind,
      pure, StateT.pure, Except.bind, Except.pure, Except.map, Except.mapError]
  simp only [bind, StateT.bind, Except.bind, hstep1, MutPattern.bindings, MutPattern.bindingsList,
    Option.bind, Option.pure_def, List.cons_append, List.nil_append]
  change evalExprWith prog (primHintsWith toNat prog.enums) loc (fuel + 10) _ store = _
  rw [show fuel + 10 = (fuel + 9) + 1 by omega, evalExprWith]
  simp only [bind, StateT.bind, Except.bind, hc0, MutPattern.bindings, List.nil_append]
  rw [show fuel + 9 = (fuel + 8) + 1 by omega, evalExprWith]
  simp only [bind, StateT.bind, Except.bind, hc1, MutPattern.bindings, List.nil_append]
  rw [show fuel + 8 = (fuel + 7) + 1 by omega, evalExprWith]
  simp only [bind, StateT.bind, Except.bind, hc2, MutPattern.bindings, List.nil_append]
  rw [show fuel + 7 = (fuel + 6) + 1 by omega, evalExprWith]
  simp only [bind, StateT.bind, Except.bind, hc3, MutPattern.bindings, List.nil_append]
  rw [show fuel + 6 = (fuel + 5) + 1 by omega, evalExprWith]
  simp [loc, evalExprWith, evalBinOp, evalAssertEq, MutValue.pointerFree, hsumF,
    bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, Except.map]

private theorem prepareCall_primFn1 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 : String} (hparams : func.params = [(p1, .field)]) (v1 : F) :
    prepareCall prog func.name ([.field v1] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1)], func.body.map Nat.cast) := by
  have hfound := hp.hasFn func hfunc
  simp [prepareCall, hfound, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem prepareCall_primFn2 {prog : MutProgram F} (hp : HasPrims prog)
    (func : MutFunction Nat) (hfunc : func ∈ primFunctions)
    {p1 p2 : String} (hparams : func.params = [(p1, .field), (p2, .field)]) (v1 v2 : F) :
    prepareCall prog func.name ([.field v1, .field v2] : List (MutSourceValue F)) =
      .ok ([(p1, .field v1), (p2, .field v2)], func.body.map Nat.cast) := by
  have hfound := hp.hasFn func hfunc
  simp [prepareCall, hfound, MutFunction.map, hparams, MutValue.type,
    bind, Except.bind, pure, Except.pure]

private theorem evalExprWith_lit {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} (fuel : Nat) (v : F) (s : MutStore F) :
    evalExprWith prog hints locals (fuel + 1) (.literal v) s = .ok (.field v, s) := rfl

private theorem evalExprWith_var {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} (fuel : Nat) {x : String} {v : MutSourceValue F}
    (h : locals.find? (·.1 == x) = some (x, v)) (s : MutStore F) :
    evalExprWith prog hints locals (fuel + 1) (.var x) s = .ok (v, s) := by
  simp [evalExprWith, h, pure, StateT.pure, Except.pure]

private theorem evalExprWith_tuple2 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {e1 e2 : MutExpr F}
    {v1 v2 : MutSourceValue F} {s s1 s2 : MutStore F}
    (h1 : evalExprWith prog hints locals fuel e1 s = .ok (v1, s1))
    (h2 : evalExprWith prog hints locals fuel e2 s1 = .ok (v2, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.tuple [e1, e2]) s = .ok (.tuple [v1, v2], s2) := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, h1, h2]

private theorem evalExprWith_bin {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {op : Aiur.BinOp} {l r : MutExpr F}
    {x y res : MutSourceValue F} {s s1 s2 : MutStore F}
    (hl : evalExprWith prog hints locals fuel l s = .ok (x, s1))
    (hr : evalExprWith prog hints locals fuel r s1 = .ok (y, s2))
    (hop : evalBinOp op x y = .ok res) :
    evalExprWith prog hints locals (fuel + 1) (.binary op l r) s = .ok (res, s2) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hl, hr,
    MutEvaluation.lift_apply, hop, Except.map]

private theorem evalExprWith_add {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {l r : MutExpr F} {x y : F} {s s1 s2 : MutStore F}
    (hl : evalExprWith prog hints locals fuel l s = .ok (.field x, s1))
    (hr : evalExprWith prog hints locals fuel r s1 = .ok (.field y, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.binary .add l r) s = .ok (.field (x + y), s2) :=
  evalExprWith_bin hl hr rfl

private theorem evalExprWith_sub {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {l r : MutExpr F} {x y : F} {s s1 s2 : MutStore F}
    (hl : evalExprWith prog hints locals fuel l s = .ok (.field x, s1))
    (hr : evalExprWith prog hints locals fuel r s1 = .ok (.field y, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.binary .sub l r) s = .ok (.field (x - y), s2) :=
  evalExprWith_bin hl hr rfl

private theorem evalExprWith_mul {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {l r : MutExpr F} {x y : F} {s s1 s2 : MutStore F}
    (hl : evalExprWith prog hints locals fuel l s = .ok (.field x, s1))
    (hr : evalExprWith prog hints locals fuel r s1 = .ok (.field y, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.binary .mul l r) s = .ok (.field (x * y), s2) :=
  evalExprWith_bin hl hr rfl

private theorem evalExprWith_assertEq_field {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat}
    {fuel : Nat} {a : Aiur.Assertion} {l r : MutExpr F} {x y : F} {s s1 s2 : MutStore F}
    (hl : evalExprWith prog hints locals fuel l s = .ok (.field x, s1))
    (hr : evalExprWith prog hints locals fuel r s1 = .ok (.field y, s2))
    (hxy : x = y) :
    evalExprWith prog hints locals (fuel + 1) (.assertEq a l r) s = .ok (.tuple [], s2) := by
  subst hxy
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hl, hr,
    MutEvaluation.lift_apply, evalAssertEq, MutValue.pointerFree, Bool.and_self,
    ↓reduceIte, Except.map]

private theorem evalExprWith_let {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {pat : MutPattern F} {e body : MutExpr F}
    {val res : MutSourceValue F} {bs : MutEnvironment F Nat} {s s1 s2 : MutStore F}
    (he : evalExprWith prog hints locals fuel e s = .ok (val, s1))
    (hpat : pat.bindings val = some bs)
    (hb : evalExprWith prog hints (bs ++ locals) fuel body s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.letValue pat e body) s = .ok (res, s2) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, he, hpat, hb]

private theorem evalExprWith_seq {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {e1 e2 : MutExpr F}
    {v1 res : MutSourceValue F} {s s1 s2 : MutStore F}
    (h1 : evalExprWith prog hints locals fuel e1 s = .ok (v1, s1))
    (h2 : evalExprWith prog hints locals fuel e2 s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.letValue .wildcard e1 e2) s = .ok (res, s2) :=
  evalExprWith_let (bs := []) h1 (by simp [MutPattern.bindings]) (by simpa using h2)

private theorem evalExprWith_letBind {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {name : String} {e body : MutExpr F}
    {val res : MutSourceValue F} {s s1 s2 : MutStore F}
    (he : evalExprWith prog hints locals fuel e s = .ok (val, s1))
    (hb : evalExprWith prog hints ((name, val) :: locals) fuel body s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.letValue (.bind name) e body) s = .ok (res, s2) :=
  evalExprWith_let (bs := [(name, val)]) he (by simp [MutPattern.bindings]) hb

private theorem evalExprWith_letPair {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {n1 n2 : String} {e body : MutExpr F}
    {v1 v2 res : MutSourceValue F} {s s1 s2 : MutStore F}
    (he : evalExprWith prog hints locals fuel e s = .ok (.tuple [v1, v2], s1))
    (hb : evalExprWith prog hints ((n1, v1) :: (n2, v2) :: locals) fuel body s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1)
      (.letValue (.tuple [.bind n1, .bind n2]) e body) s = .ok (res, s2) :=
  evalExprWith_let (bs := [(n1, v1), (n2, v2)]) he
    (by simp [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure]) hb

private theorem evalExprWith_hint {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {ty : MutTy} {key : MutExpr F} {ch : String}
    {kval : MutSourceValue F} {c : MutConstant F} {hwt : c.WellTyped prog.enums ty}
    {s s1 : MutStore F}
    (hk : evalExprWith prog hints locals fuel key s = .ok (kval, s1))
    (hh : hints ch kval ty = .ok ⟨c, hwt⟩) :
    evalExprWith prog hints locals (fuel + 1) (.hint ty key ch) s = .ok (c.toValue, s1) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
    hk, MutEvaluation.lift_apply, hh, Except.mapError, Except.map]

private theorem evalExprWith_hintPair {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat}
    {fuel : Nat} {key : MutExpr F} {ch : String} {kval : MutSourceValue F}
    {v1 v2 : F}
    {hwt : (MutValue.tuple [.field v1, .field v2] : MutConstant F).WellTyped prog.enums
      (.tuple [.field, .field])}
    {s s1 : MutStore F}
    (hk : evalExprWith prog hints locals fuel key s = .ok (kval, s1))
    (hh : hints ch kval (.tuple [.field, .field]) = .ok ⟨.tuple [.field v1, .field v2], hwt⟩) :
    evalExprWith prog hints locals (fuel + 1) (.hint (.tuple [.field, .field]) key ch) s =
      .ok (.tuple [.field v1, .field v2], s1) := by
  simpa [MutConstant.toValue, MutValue.mapAddress] using evalExprWith_hint hk hh

private theorem evalExprWith_match {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {scrut : MutExpr F}
    {arms : List (MutPattern F × MutExpr F)} {v res : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F} {s s1 s2 : MutStore F}
    (hs : evalExprWith prog hints locals fuel scrut s = .ok (v, s1))
    (hsel : selectArm v arms = some (bs, body))
    (hb : evalExprWith prog hints (bs ++ locals) fuel body s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.matchValue scrut arms) s = .ok (res, s2) := by
  simp only [evalExprWith, bind, StateT.bind, Except.bind, hs, hsel, hb]

private theorem evalExprWith_match_arm0 {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat} {fuel : Nat}
    {scrut body0 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 x : F} {res : MutSourceValue F} {s s1 s2 : MutStore F}
    (hs : evalExprWith prog hints locals fuel scrut s = .ok (.field x, s1))
    (heq : c0 = x)
    (hb : evalExprWith prog hints locals fuel body0 s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.matchValue scrut ((.literal c0, body0) :: rest)) s =
      .ok (res, s2) :=
  evalExprWith_match (bs := []) (body := body0) hs
    (by subst heq; simp [selectArm, MutPattern.bindings]) (by simpa using hb)

private theorem evalExprWith_match_arm1_lit {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat} {fuel : Nat}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 c1 x : F} {res : MutSourceValue F} {s s1 s2 : MutStore F}
    (hs : evalExprWith prog hints locals fuel scrut s = .ok (.field x, s1))
    (hne : c0 ≠ x) (heq : c1 = x)
    (hb : evalExprWith prog hints locals fuel body1 s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1)
      (.matchValue scrut ((.literal c0, body0) :: (.literal c1, body1) :: rest)) s =
      .ok (res, s2) :=
  evalExprWith_match (bs := []) (body := body1) hs
    (by subst heq; simp [selectArm, MutPattern.bindings, hne]) (by simpa using hb)

private theorem evalExprWith_match_arm1_wild {prog : MutProgram F}
    {hints : MutHintProvider F prog.enums} {locals : MutEnvironment F Nat} {fuel : Nat}
    {scrut body0 body1 : MutExpr F} {rest : List (MutPattern F × MutExpr F)}
    {c0 x : F} {res : MutSourceValue F} {s s1 s2 : MutStore F}
    (hs : evalExprWith prog hints locals fuel scrut s = .ok (.field x, s1))
    (hne : c0 ≠ x)
    (hb : evalExprWith prog hints locals fuel body1 s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1)
      (.matchValue scrut ((.literal c0, body0) :: (.wildcard, body1) :: rest)) s =
      .ok (res, s2) :=
  evalExprWith_match (bs := []) (body := body1) hs
    (by simp [selectArm, MutPattern.bindings, hne]) (by simpa using hb)

private theorem evalExprWith_call1 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {name : String} {e1 : MutExpr F}
    {v1 res : MutSourceValue F} {bs : MutEnvironment F Nat} {body : MutExpr F}
    {s s1 s2 : MutStore F}
    (h1 : evalExprWith prog hints locals fuel e1 s = .ok (v1, s1))
    (hprep : prepareCall prog name [v1] = .ok (bs, body))
    (hb : evalExprWith prog hints bs fuel body s1 = .ok (res, s2)) :
    evalExprWith prog hints locals (fuel + 1) (.call name [e1]) s = .ok (res, s2) := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, h1, MutEvaluation.lift_apply, hprep, Except.map, hb]

private theorem evalExprWith_call2 {prog : MutProgram F} {hints : MutHintProvider F prog.enums}
    {locals : MutEnvironment F Nat} {fuel : Nat} {name : String} {e1 e2 : MutExpr F}
    {v1 v2 res : MutSourceValue F} {bs : MutEnvironment F Nat} {body : MutExpr F}
    {s s1 s2 s3 : MutStore F}
    (h1 : evalExprWith prog hints locals fuel e1 s = .ok (v1, s1))
    (h2 : evalExprWith prog hints locals fuel e2 s1 = .ok (v2, s2))
    (hprep : prepareCall prog name [v1, v2] = .ok (bs, body))
    (hb : evalExprWith prog hints bs fuel body s2 = .ok (res, s3)) :
    evalExprWith prog hints locals (fuel + 1) (.call name [e1, e2]) s = .ok (res, s3) := by
  simp only [evalExprWith, List.mapM_cons, List.mapM_nil, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure, h1, h2, MutEvaluation.lift_apply, hprep, Except.map, hb]

private theorem evalExprWith_range31_call {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {locals : MutEnvironment F Nat} {fuel : Nat} {arg : MutExpr F}
    {x : Nat} (hx : x < natLimit) {s : MutStore F}
    (harg : evalExprWith prog (primHintsWith toNat prog.enums) locals (fuel + 11) arg s =
      .ok (.field (x : F), s)) :
    evalExprWith prog (primHintsWith toNat prog.enums) locals (fuel + 12)
      (.call "p_range31" [arg]) s = .ok (.tuple [], s) :=
  evalExprWith_call1 harg
    (prepareCall_primFn1 hp range31 (by simp [primFunctions]) rfl (x : F))
    (evalExprWith_range31_body hp hto hx fuel s)

theorem p_range31_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {x : Nat} (hx : x < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 12)
      (.call "p_range31" [.literal (x : F)]) store = .ok (.tuple [], store) :=
  evalExprWith_range31_call hp hto hx (evalExprWith_lit (fuel + 10) (x : F) store)

theorem p_add_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (hsum : a + b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 15)
      (.call "p_add" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((a + b : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 13) _ store)
    (evalExprWith_lit (fuel + 13) _ store)
    (prepareCall_primFn2 hp pAdd (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pAdd, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hbin : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 13)
      (.binary .add (.var "a") (.var "b")) store = .ok (.field ((a + b : Nat) : F), store) := by
    simpa [Nat.cast_add] using
      evalExprWith_add (evalExprWith_var (fuel + 11) rfl store)
        (evalExprWith_var (fuel + 11) rfl store)
  refine evalExprWith_letBind hbin ?_
  exact evalExprWith_seq
    (evalExprWith_range31_call hp hto hsum (evalExprWith_var (fuel + 10) rfl store))
    (evalExprWith_var (fuel + 11) rfl store)

theorem p_sub_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 16)
      (.call "p_sub" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((a - b : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 14) _ store)
    (evalExprWith_lit (fuel + 14) _ store)
    (prepareCall_primFn2 hp pSub (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pSub, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hkey : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 13)
      (.tuple [.var "a", .var "b"]) store =
      .ok (.tuple [.field (a : F), .field (b : F)], store) :=
    evalExprWith_tuple2 (evalExprWith_var (fuel + 11) rfl store)
      (evalExprWith_var (fuel + 11) rfl store)
  by_cases hlt : a < b
  · have hd : b - a - 1 < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.sub"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((b - a - 1 : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hlt, bind, Except.bind, pure, Except.pure]
    have hne : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
    have hsum : (b : F) = (a : F) + ((1 : Nat) : F) + ((b - a - 1 : Nat) : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show a + 1 + (b - a - 1) = b by omega]
    have hsub0 : a - b = 0 := by omega
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm1_lit (evalExprWith_var (fuel + 11) rfl store) hne rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add
          (evalExprWith_add (evalExprWith_var (fuel + 7) rfl store)
            (evalExprWith_lit (fuel + 7) _ store))
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    rw [hsub0]
    exact evalExprWith_lit (fuel + 10) _ store
  · have hd : a - b < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.sub"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((a - b : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hlt, bind, Except.bind, pure, Except.pure]
    have hsum : (a : F) = (b : F) + ((a - b : Nat) : F) := by
      rw [← Nat.cast_add, show b + (a - b) = a by omega]
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm0 (evalExprWith_var (fuel + 11) rfl store) rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add (evalExprWith_var (fuel + 8) rfl store)
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    exact evalExprWith_var (fuel + 10) rfl store

theorem p_mul_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (hprod : a * b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 15)
      (.call "p_mul" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((a * b : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 13) _ store)
    (evalExprWith_lit (fuel + 13) _ store)
    (prepareCall_primFn2 hp pMul (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pMul, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hbin : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 13)
      (.binary .mul (.var "a") (.var "b")) store = .ok (.field ((a * b : Nat) : F), store) := by
    simpa [Nat.cast_mul] using
      evalExprWith_mul (evalExprWith_var (fuel + 11) rfl store)
        (evalExprWith_var (fuel + 11) rfl store)
  refine evalExprWith_letBind hbin ?_
  exact evalExprWith_seq
    (evalExprWith_range31_call hp hto hprod (evalExprWith_var (fuel + 10) rfl store))
    (evalExprWith_var (fuel + 11) rfl store)

theorem p_pred_eval {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} {a : Nat} (ha : a < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 4)
      (.call "p_pred" [.literal (a : F)]) store =
      .ok (.field ((a - 1 : Nat) : F), store) := by
  refine evalExprWith_call1 (evalExprWith_lit (fuel + 2) _ store)
    (prepareCall_primFn1 hp pPred (by simp [primFunctions]) rfl (a : F)) ?_
  simp only [pPred, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases ha0 : a = 0
  · subst ha0
    exact evalExprWith_match_arm0 (evalExprWith_var (fuel + 1) rfl store) rfl
      (evalExprWith_lit (fuel + 1) _ store)
  · have hne : ((0 : Nat) : F) ≠ (a : F) := by
      intro heq
      exact ha0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) heq).symm
    have hcast : (a : F) - ((1 : Nat) : F) = ((a - 1 : Nat) : F) := by
      have hpos : 1 ≤ a := Nat.pos_of_ne_zero ha0
      have h1 : ((a - 1 : Nat) : F) + ((1 : Nat) : F) = (a : F) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hpos]
      calc (a : F) - ((1 : Nat) : F)
          = ((a - 1 : Nat) : F) + ((1 : Nat) : F) - ((1 : Nat) : F) := by rw [h1]
        _ = ((a - 1 : Nat) : F) := by ring
    refine evalExprWith_match_arm1_wild (evalExprWith_var (fuel + 1) rfl store) hne ?_
    rw [← hcast]
    exact evalExprWith_sub (evalExprWith_var fuel rfl store) (evalExprWith_lit fuel _ store)

theorem p_beq_eval {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} {a b : Nat} (ha : a < natLimit) (hb : b < natLimit)
    (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 4)
      (.call "p_beq" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((boolToNat (a == b) : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 2) _ store)
    (evalExprWith_lit (fuel + 2) _ store)
    (prepareCall_primFn2 hp pBeq (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pBeq, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hscrut : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 2)
      (.binary .sub (.var "a") (.var "b")) store = .ok (.field ((a : F) - (b : F)), store) :=
    evalExprWith_sub (evalExprWith_var fuel rfl store) (evalExprWith_var fuel rfl store)
  by_cases hab : a = b
  · subst hab
    refine evalExprWith_match_arm0 hscrut (by simp) ?_
    simpa [boolToNat] using evalExprWith_lit (fuel + 1) ((1 : Nat) : F) store
  · have hne : ((0 : Nat) : F) ≠ (a : F) - (b : F) := by
      intro heq
      have hF : (a : F) = (b : F) := sub_eq_zero.mp (by simpa using heq.symm)
      exact hab (sc.inj (by unfold natLimit castBound at *; omega)
        (by unfold natLimit castBound at *; omega) hF)
    have hbeq : (a == b) = false := beq_false_of_ne hab
    refine evalExprWith_match_arm1_wild hscrut hne ?_
    simpa [hbeq, boolToNat] using evalExprWith_lit (fuel + 1) ((0 : Nat) : F) store

theorem p_ble_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 16)
      (.call "p_ble" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((boolToNat (decide (a ≤ b)) : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 14) _ store)
    (evalExprWith_lit (fuel + 14) _ store)
    (prepareCall_primFn2 hp pBle (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pBle, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hkey : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 13)
      (.tuple [.var "a", .var "b"]) store =
      .ok (.tuple [.field (a : F), .field (b : F)], store) :=
    evalExprWith_tuple2 (evalExprWith_var (fuel + 11) rfl store)
      (evalExprWith_var (fuel + 11) rfl store)
  by_cases hle : a ≤ b
  · have hd : b - a < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.ble"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((b - a : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hle, bind, Except.bind, pure, Except.pure]
    have hne : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
    have hsum : (b : F) = (a : F) + ((b - a : Nat) : F) := by
      rw [← Nat.cast_add, show a + (b - a) = b by omega]
    have hdec : decide (a ≤ b) = true := decide_eq_true hle
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm1_lit (evalExprWith_var (fuel + 11) rfl store) hne rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add (evalExprWith_var (fuel + 8) rfl store)
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    simpa [hdec, boolToNat] using evalExprWith_lit (fuel + 10) ((1 : Nat) : F) store
  · have hd : a - b - 1 < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.ble"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((a - b - 1 : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hle, bind, Except.bind, pure, Except.pure]
    have hsum : (a : F) = (b : F) + ((1 : Nat) : F) + ((a - b - 1 : Nat) : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show b + 1 + (a - b - 1) = a by omega]
    have hdec : decide (a ≤ b) = false := decide_eq_false hle
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm0 (evalExprWith_var (fuel + 11) rfl store) rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add
          (evalExprWith_add (evalExprWith_var (fuel + 7) rfl store)
            (evalExprWith_lit (fuel + 7) _ store))
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    simpa [hdec, boolToNat] using evalExprWith_lit (fuel + 10) ((0 : Nat) : F) store

theorem p_blt_eval {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 16)
      (.call "p_blt" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((boolToNat (decide (a < b)) : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 14) _ store)
    (evalExprWith_lit (fuel + 14) _ store)
    (prepareCall_primFn2 hp pBlt (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pBlt, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  have hkey : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 13)
      (.tuple [.var "a", .var "b"]) store =
      .ok (.tuple [.field (a : F), .field (b : F)], store) :=
    evalExprWith_tuple2 (evalExprWith_var (fuel + 11) rfl store)
      (evalExprWith_var (fuel + 11) rfl store)
  by_cases hlt : a < b
  · have hd : b - a - 1 < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.blt"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((1 : Nat) : F), .field ((b - a - 1 : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hlt, bind, Except.bind, pure, Except.pure]
    have hne : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
    have hsum : (b : F) = (a : F) + ((1 : Nat) : F) + ((b - a - 1 : Nat) : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show a + 1 + (b - a - 1) = b by omega]
    have hdec : decide (a < b) = true := decide_eq_true hlt
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm1_lit (evalExprWith_var (fuel + 11) rfl store) hne rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add
          (evalExprWith_add (evalExprWith_var (fuel + 7) rfl store)
            (evalExprWith_lit (fuel + 7) _ store))
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    simpa [hdec, boolToNat] using evalExprWith_lit (fuel + 10) ((1 : Nat) : F) store
  · have hd : a - b < natLimit := by omega
    have hhint : primHintsWith toNat prog.enums "prim.blt"
        (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
        .ok ⟨.tuple [.field ((0 : Nat) : F), .field ((a - b : Nat) : F)],
          by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
      simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
        MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
        hto a ha, hto b hb, hlt, bind, Except.bind, pure, Except.pure]
    have hsum : (a : F) = (b : F) + ((a - b : Nat) : F) := by
      rw [← Nat.cast_add, show b + (a - b) = a by omega]
    have hdec : decide (a < b) = false := decide_eq_false hlt
    refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
    refine evalExprWith_seq
      (evalExprWith_range31_call hp hto hd (evalExprWith_var (fuel + 11) rfl store)) ?_
    refine evalExprWith_match_arm0 (evalExprWith_var (fuel + 11) rfl store) rfl ?_
    refine evalExprWith_seq
      (evalExprWith_assertEq_field (evalExprWith_var (fuel + 9) rfl store)
        (evalExprWith_add (evalExprWith_var (fuel + 8) rfl store)
          (evalExprWith_var (fuel + 8) rfl store))
        hsum) ?_
    simpa [hdec, boolToNat] using evalExprWith_lit (fuel + 10) ((0 : Nat) : F) store

private theorem evalExprWith_divmod_nonzero {prog : MutProgram F} (hp : HasPrims prog)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (hbpos : 0 < b)
    (msg : String) (retExpr : MutExpr F) (fuel : Nat) (store : MutStore F)
    {res : MutSourceValue F}
    (hret : evalExprWith prog (primHintsWith toNat prog.enums)
      [("q", .field ((a / b : Nat) : F)), ("r", .field ((a % b : Nat) : F)),
       ("a", .field (a : F)), ("b", .field (b : F))] (fuel + 12) retExpr store =
      .ok (res, store)) :
    evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 17)
      (.letValue (.tuple [.bind "q", .bind "r"])
        (.hint (.tuple [.field, .field]) (.tuple [.var "a", .var "b"]) "prim.divmod")
        (.letValue .wildcard (.call "p_range31" [.var "q"])
          (.letValue .wildcard (.call "p_range31" [.var "r"])
            (.letValue .wildcard
              (.assertEq { message := some msg, runtimeCheck := true }
                (.var "a") (.binary .add (.binary .mul (.var "b") (.var "q")) (.var "r")))
              (.letValue .wildcard
                (.call "p_range31" [.binary .sub (.binary .sub (.var "b") (.literal ((1 : Nat) : F))) (.var "r")])
                retExpr))))) store =
      .ok (res, store) := by
  have hq : a / b < natLimit := lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hr : a % b < natLimit := lt_trans (Nat.mod_lt a hbpos) hb
  have hrb : a % b < b := Nat.mod_lt a hbpos
  have hd : b - 1 - a % b < natLimit := by omega
  have hbne : (b == 0) = false := beq_false_of_ne (by omega)
  have hhint : primHintsWith toNat prog.enums "prim.divmod"
      (.tuple [.field (a : F), .field (b : F)]) (.tuple [.field, .field]) =
      .ok ⟨.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)],
        by simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed]⟩ := by
    simp [primHintsWith, MutHintProvider.checked, MutHintDispatcher.provide, primDispatcherWith,
      MutValue.toConstant?, MutValue.hasType, MutValue.type, MutValue.wellFormed,
      hto a ha, hto b hb, hbne, bind, Except.bind, pure, Except.pure]
  have hdiffF : (b : F) - ((1 : Nat) : F) - ((a % b : Nat) : F) =
      ((b - 1 - a % b : Nat) : F) := by
    have h1 : ((b - 1 - a % b : Nat) : F) + ((1 : Nat) : F) + ((a % b : Nat) : F) = (b : F) := by
      rw [← Nat.cast_add, ← Nat.cast_add, show b - 1 - a % b + 1 + a % b = b by omega]
    calc (b : F) - ((1 : Nat) : F) - ((a % b : Nat) : F)
        = ((b - 1 - a % b : Nat) : F) + ((1 : Nat) : F) + ((a % b : Nat) : F) -
            ((1 : Nat) : F) - ((a % b : Nat) : F) := by rw [h1]
      _ = ((b - 1 - a % b : Nat) : F) := by ring
  have heqA : (a : F) = (b : F) * ((a / b : Nat) : F) + ((a % b : Nat) : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have hkey : evalExprWith prog (primHintsWith toNat prog.enums)
      [("a", .field (a : F)), ("b", .field (b : F))] (fuel + 15)
      (.tuple [.var "a", .var "b"]) store =
      .ok (.tuple [.field (a : F), .field (b : F)], store) :=
    evalExprWith_tuple2 (evalExprWith_var (fuel + 13) rfl store)
      (evalExprWith_var (fuel + 13) rfl store)
  refine evalExprWith_letPair (evalExprWith_hintPair hkey hhint) ?_
  refine evalExprWith_seq
    (evalExprWith_range31_call hp hto hq (evalExprWith_var (fuel + 13) rfl store)) ?_
  refine evalExprWith_seq
    (evalExprWith_range31_call hp hto hr (evalExprWith_var (fuel + 12) rfl store)) ?_
  refine evalExprWith_seq
    (evalExprWith_assertEq_field (evalExprWith_var (fuel + 11) rfl store)
      (evalExprWith_add
        (evalExprWith_mul (evalExprWith_var (fuel + 9) rfl store)
          (evalExprWith_var (fuel + 9) rfl store))
        (evalExprWith_var (fuel + 10) rfl store))
      heqA) ?_
  have hdiffArg : evalExprWith prog (primHintsWith toNat prog.enums)
      [("q", .field ((a / b : Nat) : F)), ("r", .field ((a % b : Nat) : F)),
       ("a", .field (a : F)), ("b", .field (b : F))] (fuel + 11)
      (.binary .sub (.binary .sub (.var "b") (.literal ((1 : Nat) : F))) (.var "r")) store =
      .ok (.field ((b - 1 - a % b : Nat) : F), store) := by
    rw [← hdiffF]
    exact evalExprWith_sub
      (evalExprWith_sub (evalExprWith_var (fuel + 8) rfl store)
        (evalExprWith_lit (fuel + 8) _ store))
      (evalExprWith_var (fuel + 9) rfl store)
  refine evalExprWith_seq (evalExprWith_range31_call hp hto hd hdiffArg) ?_
  exact hret

theorem p_div_eval {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 19)
      (.call "p_div" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((a / b : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 17) _ store)
    (evalExprWith_lit (fuel + 17) _ store)
    (prepareCall_primFn2 hp pDiv (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pDiv, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hb0 : b = 0
  · subst hb0
    refine evalExprWith_match_arm0 (evalExprWith_var (fuel + 16) rfl store) rfl ?_
    simpa using evalExprWith_lit (fuel + 16) ((0 : Nat) : F) store
  · have hne : ((0 : Nat) : F) ≠ (b : F) := by
      intro heq
      exact hb0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) heq).symm
    refine evalExprWith_match_arm1_wild (evalExprWith_var (fuel + 16) rfl store) hne ?_
    exact evalExprWith_divmod_nonzero hp hto ha hb (Nat.pos_of_ne_zero hb0) "p_div_eq"
      (.var "q") fuel store (evalExprWith_var (fuel + 11) rfl store)

theorem p_mod_eval {prog : MutProgram F} (hp : HasPrims prog) (sc : SmallCast F)
    {toNat : F → Nat} (hto : ∀ n < natLimit, toNat (n : F) = n)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (fuel : Nat) (store : MutStore F) :
    evalExprWith prog (primHintsWith toNat prog.enums) [] (fuel + 19)
      (.call "p_mod" [.literal (a : F), .literal (b : F)]) store =
      .ok (.field ((a % b : Nat) : F), store) := by
  refine evalExprWith_call2 (evalExprWith_lit (fuel + 17) _ store)
    (evalExprWith_lit (fuel + 17) _ store)
    (prepareCall_primFn2 hp pMod (by simp [primFunctions]) rfl (a : F) (b : F)) ?_
  simp only [pMod, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
  by_cases hb0 : b = 0
  · subst hb0
    refine evalExprWith_match_arm0 (evalExprWith_var (fuel + 16) rfl store) rfl ?_
    simpa using evalExprWith_var (fuel + 16) (v := .field (a : F)) rfl store
  · have hne : ((0 : Nat) : F) ≠ (b : F) := by
      intro heq
      exact hb0 (sc.inj (by unfold castBound; omega) (by unfold natLimit castBound at *; omega) heq).symm
    refine evalExprWith_match_arm1_wild (evalExprWith_var (fuel + 16) rfl store) hne ?_
    exact evalExprWith_divmod_nonzero hp hto ha hb (Nat.pos_of_ne_zero hb0) "p_mod_eq"
      (.var "r") fuel store (evalExprWith_var (fuel + 11) rfl store)

end Completeness

private theorem checkEntry_primProgram {F : Type} [NatCast F]
    {func : MutFunction Nat} (hfunc : func ∈ primFunctions) :
    checkEntry (primProgram.toField F) func.name = .ok () := by
  simp only [primFunctions, List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [checkEntry, MutProgram.findSignature?, MutProgram.findFunction?, primProgram,
      MutProgram.toField, MutProgram.map, primFunctions, range31, pAdd, pSub, pMul, pPred,
      pBeq, pBle, pBlt, pDiv, pMod, MutFunction.map, checkEntryTypes, MutTy.pointerFree,
      MutDeclarations.layout, MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree,
      MutTy.checkNames, bind, Except.bind, pure, Except.pure]

/-- Combined completeness / executable witness certificate for `primHints` on
`primProgram.toField GF` via `Aiur.Mutable.run`: for any `a, b < natLimit` and sufficient
fuel (`≥ 20`), all 10 primitive functions evaluate cleanly with `primHints` to the exact
expected result and empty store `([], [])`. -/
theorem primHints_valid (fuel : Nat) (hfuel : 20 ≤ fuel) :
    (∀ a < natLimit,
      run (primProgram.toField GF) "p_range31" [.field (a : GF)] fuel (primHints []) =
        .ok (.tuple [], ([], []))) ∧
    (∀ a b, a + b < natLimit →
      run (primProgram.toField GF) "p_add" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a + b : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_sub" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a - b : Nat) : GF), ([], []))) ∧
    (∀ a b, a * b < natLimit →
      run (primProgram.toField GF) "p_mul" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a * b : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit,
      run (primProgram.toField GF) "p_pred" [.field (a : GF)] fuel (primHints []) =
        .ok (.field ((a - 1 : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_beq" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((boolToNat (a == b) : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_ble" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a ≤ b)) : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_blt" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((boolToNat (decide (a < b)) : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_div" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a / b : Nat) : GF), ([], []))) ∧
    (∀ a < natLimit, ∀ b < natLimit,
      run (primProgram.toField GF) "p_mod" [.field (a : GF), .field (b : GF)] fuel (primHints []) =
        .ok (.field ((a % b : Nat) : GF), ([], []))) := by
  have hp : HasPrims (primProgram.toField GF) := HasPrims.of_primProgram GF
  have htc : typecheck (primProgram.toField GF) = .ok () := primProgram_goldilocks_typecheck
  have hsc : SmallCast GF := goldilocks_smallCast
  have hto : ∀ n < natLimit, ZMod.val (n : GF) = n := fun _ hn => goldilocks_val_natCast_lt hn
  have hrun_of_call : ∀ (name : String) (args : List (MutSourceValue GF))
      (exprArgs : List (MutExpr GF)) (res : MutSourceValue GF),
      checkEntry (primProgram.toField GF) name = .ok () →
      exprArgs.mapM (evalExprWith (primProgram.toField GF) (primHints []) [] fuel) ([], []) =
        .ok (args, ([], [])) →
      evalExprWith (primProgram.toField GF) (primHints []) [] (fuel + 1) (.call name exprArgs) ([], []) =
        .ok (res, ([], [])) →
      run (primProgram.toField GF) name args fuel (primHints []) = .ok (res, ([], [])) := by
    intro name args exprArgs res hentry hargs hcall
    simp only [evalExprWith] at hcall
    obtain ⟨vals, mid, hvals, hrest⟩ := MutEvaluation.bind_ok.mp hcall
    rw [hargs] at hvals
    simp only [Except.ok.injEq, Prod.mk.injEq] at hvals
    obtain ⟨rfl, rfl⟩ := hvals
    obtain ⟨⟨bs, body⟩, mid2, hprepLift, hbody⟩ := MutEvaluation.bind_ok.mp hrest
    obtain ⟨hprep, rfl⟩ := MutEvaluation.lift_ok.mp hprepLift
    unfold run
    simp [htc, hentry, hprep, hbody, bind, Except.bind]
  have hlit1 : ∀ (x : GF),
      ([.literal x] : List (MutExpr GF)).mapM
        (evalExprWith (primProgram.toField GF) (primHints []) [] fuel) ([], []) =
        .ok ([.field x], ([], [])) := by
    intro x
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [evalExprWith, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  have hlit2 : ∀ (x y : GF),
      ([.literal x, .literal y] : List (MutExpr GF)).mapM
        (evalExprWith (primProgram.toField GF) (primHints []) [] fuel) ([], []) =
        .ok ([.field x, .field y], ([], [])) := by
    intro x y
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp [evalExprWith, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine hrun_of_call "p_range31" _ _ _
      (checkEntry_primProgram (func := range31) (by simp [primFunctions])) (hlit1 _) ?_
    rw [show fuel + 1 = (fuel - 11) + 12 by omega]
    exact p_range31_eval hp hto ha (fuel - 11) ([], [])
  · intro a b hsum
    refine hrun_of_call "p_add" _ _ _
      (checkEntry_primProgram (func := pAdd) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 14) + 15 by omega]
    exact p_add_eval hp hto hsum (fuel - 14) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_sub" _ _ _
      (checkEntry_primProgram (func := pSub) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 15) + 16 by omega]
    exact p_sub_eval hp hto ha hb (fuel - 15) ([], [])
  · intro a b hprod
    refine hrun_of_call "p_mul" _ _ _
      (checkEntry_primProgram (func := pMul) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 14) + 15 by omega]
    exact p_mul_eval hp hto hprod (fuel - 14) ([], [])
  · intro a ha
    refine hrun_of_call "p_pred" _ _ _
      (checkEntry_primProgram (func := pPred) (by simp [primFunctions])) (hlit1 _) ?_
    rw [show fuel + 1 = (fuel - 3) + 4 by omega]
    exact p_pred_eval hp hsc ha (fuel - 3) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_beq" _ _ _
      (checkEntry_primProgram (func := pBeq) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 3) + 4 by omega]
    exact p_beq_eval hp hsc ha hb (fuel - 3) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_ble" _ _ _
      (checkEntry_primProgram (func := pBle) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 15) + 16 by omega]
    exact p_ble_eval hp hto ha hb (fuel - 15) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_blt" _ _ _
      (checkEntry_primProgram (func := pBlt) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 15) + 16 by omega]
    exact p_blt_eval hp hto ha hb (fuel - 15) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_div" _ _ _
      (checkEntry_primProgram (func := pDiv) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 18) + 19 by omega]
    exact p_div_eval hp hsc hto ha hb (fuel - 18) ([], [])
  · intro a ha b hb
    refine hrun_of_call "p_mod" _ _ _
      (checkEntry_primProgram (func := pMod) (by simp [primFunctions])) (hlit2 _ _) ?_
    rw [show fuel + 1 = (fuel - 18) + 19 by omega]
    exact p_mod_eval hp hsc hto ha hb (fuel - 18) ([], [])

end IxCCAiur.Mutable.PrimSpec
