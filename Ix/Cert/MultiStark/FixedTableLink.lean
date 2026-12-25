import Ix.Cert.MultiStark.KeyGraphLink
import Ix.Cert.MultiStark.FixedTablesLowering
import Ix.Cert.MultiStark.KeyInputs

/-! # The fixed traces of a Lean-computed key against the lowered fixed tables

`formalKeyOf params inputs tables` commits to the root `fixedRoot sys T` of the fixed traces
`T = FixedTables.fixedTrace sys tables`. For the circuit inputs `lowerFullInputs callableId plan
fixedMaps …` of a bytecode program `b`, with `fixedMaps = fixedMapsOfBytecode b` and
`tables = (Source.ofBytecode b).fixedTables`, this file shows that `T` is what the lowered fixed
tables read (`FixedTableSem`):

* the function circuits of `lowerPlanFunctionsOrdered` have no fixed trace, so the lowered fixed
  table `i` is key circuit `nFn + i`, `nFn` the number of function circuits;
* the preprocessed indices of the key rank the circuits with a fixed trace (`prepIndices`), and
  `fixedTrace` gives the `k`-th of them the `k`-th table with rows, so circuit `nFn + i` carries
  table `i` whenever that table has rows;
* every row of such a table has the table's width, the fixed width of the key circuit, so
  `fixedRowFp` reads the table's cells exactly (`Table.cell`).

The lookups of the lowered fixed tables then evaluate to the call tuples of the maps
(`fixedLookup_eval`), and the decidable check `Source.claimsCoveredB` makes them encoded map
claims of the consumer's system.

## The checks

* `Source.shapeOk`: every table a map names has rows of its first row's width, up to the row count
  of the map's input table.
* `Source.claimsCoveredB`: every call tuple of every map is an encoded map claim of the consumer's
  system; membership is decided in a hash set of the encoded claims
  (`Source.claimsCoveredB_spec`).

## Bytecode over a field

`natView enc bc` reads a bytecode program over any field as one over the naturals, its table values
through `enc`. It has the same fixed-map metadata and function count (`fixedMapsOfBytecode_natView`,
`natView_functions_length`), and its source is the fixed data of `bc` read through `enc`
(`Source.ofBytecode_natView`).
-/

namespace Ix.Cert.MultiStark.FormalKey

section Sem

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Aiur Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (encode)

/-- Row `r` of the fixed trace of circuit `ci` in `T`, read in `Fp`: column `j` is entry `j` of
row `r` of `fixedRows T ci` below the fixed width of the key circuit, and zero beyond it. -/
def fixedRowFp (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci r : ℕ) :
    ℕ → Fp :=
  fun j => if j < (sys.circuits.getD ci default).preprocessedWidth then
    Ix.Cert.MultiStark.baseToFp (((fixedRows T ci).getD r #[]).getD j 0) else 0

/-- **The fixed tables of the key are the lowered fixed tables of the source.** For the lowered
fixed tables `tbls`, laid out in the key after `nFn` function circuits, every table `i` with a
non-empty fixed shape has, at circuit index `ci = nFn + i` of the key:

* a fixed trace (`sys.preprocessedIndices[ci]` is set) of positive height
  `kc.preprocessedHeight`;
* for every trace `tr` of that height whose fixed row `r` is row `r` of `T` (`fixedRowFp`), on
  every row and for every lookup of table `i`, the evaluated arguments are the encoding of a map
  claim of `source`.

The statement is about `T`, the key and the lowering only: the main columns of `tr` are
arbitrary. -/
def FixedTableSem (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (source : Aiur.Circuit.System Fp) (callableId : String → Nat) (nFn : ℕ)
    (tbls : List (CircuitInput Fp)) : Prop :=
  ∀ (i : ℕ) (hi : i < tbls.length), 0 < (tbls[i]'hi).preprocessed.height →
    (sys.preprocessedIndices.getD (nFn + i) none).isSome ∧
    0 < (sys.circuits.getD (nFn + i) default).preprocessedHeight ∧
    ∀ tr : CircuitTrace Fp, tr.height = (sys.circuits.getD (nFn + i) default).preprocessedHeight →
      (∀ r < tr.height, tr.prepRow r = fixedRowFp sys T (nFn + i) r) →
      ∀ r < tr.height, ∀ l ∈ (tbls[i]'hi).lookups,
        l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId)

end Sem

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System)
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open KeyGraph
open FixedTables (Source fixedMapsOfBytecode)

/-! ## The claims check -/

theorem _root_.Ix.Cert.MultiStark.FixedTables.Source.claimsCoveredB_spec {s : Source}
    {fnCount : Nat}
    {source : Aiur.Circuit.System Fp}
    {callableId : String → Nat} (h : s.claimsCoveredB fnCount source callableId = true) :
    s.ClaimsCovered fnCount source callableId := by
  intro mi hmi src hsrc
  unfold Source.claimsCoveredB at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hc := h mi hmi src hsrc
  rw [Std.HashSet.contains_ofList] at hc
  simpa [Source.claimTuple] using hc

/-! ## Bytecode over a field -/

theorem natView_functions_length {F : Type} (enc : F → Nat) (bc : Aiur.Execution.Bytecode F) :
    (natView enc bc).functions.length = bc.functions.length := by
  simp [natView]

theorem fixedMapsOfBytecode_natView {F : Type} (enc : F → Nat) (bc : Aiur.Execution.Bytecode F) :
    fixedMapsOfBytecode (natView enc bc) = fixedMapsOfBytecode bc := by
  unfold fixedMapsOfBytecode
  apply List.map_congr_left
  rintro ⟨m, mi⟩ _
  have hrows : ∀ t : Option (Aiur.Execution.Table F),
      ((t.map fun t : Aiur.Execution.Table F =>
          ({ name := t.name, type := t.type, rows := t.rows.map (·.map enc) } :
            Aiur.Execution.Table Nat)).getD ⟨"", .tuple [], []⟩).name =
        (t.getD ⟨"", .tuple [], []⟩).name ∧
      ((t.map fun t : Aiur.Execution.Table F =>
          ({ name := t.name, type := t.type, rows := t.rows.map (·.map enc) } :
            Aiur.Execution.Table Nat)).getD ⟨"", .tuple [], []⟩).rows.length =
        (t.getD ⟨"", .tuple [], []⟩).rows.length ∧
      (((t.map fun t : Aiur.Execution.Table F =>
          ({ name := t.name, type := t.type, rows := t.rows.map (·.map enc) } :
            Aiur.Execution.Table Nat)).getD ⟨"", .tuple [], []⟩).rows.head?.map
          List.length).getD 0 =
        (((t.getD ⟨"", .tuple [], []⟩).rows.head?.map List.length).getD 0) := by
    intro t
    cases t with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some t =>
      refine ⟨rfl, by simp, ?_⟩
      cases t.rows <;> simp [Function.comp_def]
  obtain ⟨hn, hl, -⟩ := hrows bc.tables[m.input]?
  obtain ⟨-, -, hwi⟩ := hrows bc.tables[m.input]?
  obtain ⟨-, -, hwo⟩ := hrows bc.tables[m.output]?
  simp only [FixedTables.fixedMapMeta, natView, List.getElem?_map, List.length_map]
  rw [hn, hl, hwi, hwo]

theorem _root_.Ix.Cert.MultiStark.FixedTables.Source.ofBytecode_natView {F : Type} (enc : F → Nat)
    (bc : Aiur.Execution.Bytecode F) :
    Source.ofBytecode (natView enc bc) =
      { tables := bc.tables.toArray.map fun t => t.rows.toArray.map fun r => (r.map enc).toArray
        maps := bc.maps.toArray.map fun m => (m.input, m.output) } := by
  simp [Source.ofBytecode, natView]

/-- The fixed data `fixedSourceOf enc bc` is the source of `natView enc bc`. -/
theorem fixedSourceOf_eq_natView {F : Type} (enc : F → Nat) (bc : Aiur.Execution.Bytecode F) :
    fixedSourceOf enc bc = Source.ofBytecode (natView enc bc) := by
  rw [Source.ofBytecode_natView]
  rfl

theorem forall₂_eq_map {α β : Type} {R : α → β → Prop} {g : α → β}
    (hR : ∀ a b, R a b → b = g a) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ys = xs.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [List.map_cons, hR _ _ h, forall₂_eq_map hR t]

/-- The fixed-map metadata `fixedMapsOf bc` computes, when it succeeds, is
`fixedMapsOfBytecode bc`. -/
theorem fixedMapsOf_ok {F : Type} {bc : Aiur.Execution.Bytecode F} {ms : List FixedMapMeta}
    (h : fixedMapsOf bc = .ok ms) : ms = fixedMapsOfBytecode bc := by
  unfold fixedMapsOf at h
  unfold fixedMapsOfBytecode
  refine forall₂_eq_map ?_ (mapM_except_forall₂ _ h)
  rintro ⟨m, mi⟩ y hy
  dsimp only at hy
  repeat (split at hy <;> (try (cases hy; done)))
  cases hy
  simp_all [FixedTables.fixedMapMeta]

/-! ## Lists -/

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → l1.map f = l2.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [List.map_cons, List.map_cons, hfg _ _ h, forall₂_map_eq hfg t]

theorem countP_range_getD {α : Type} (l : List α) (d : α) (p : α → Bool) {m : Nat}
    (hm : m ≤ l.length) :
    (List.range m).countP (fun j => p (l.getD j d)) = (l.take m).countP p := by
  have hmap : (List.range m).map (fun j => l.getD j d) = l.take m := by
    apply List.ext_getElem (by simp; omega)
    intro n h1 _
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by omega)]
  rw [← hmap, List.countP_map]
  rfl

theorem getElem?_filter_countP {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), p l[i] = true →
      (l.filter p)[(l.take i).countP p]? = some l[i]
  | [], _, hi, _ => absurd hi (by simp)
  | a :: l, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp [h]
  | a :: l, i + 1, hi, h => by
    have ih := getElem?_filter_countP p l i (by simpa using hi) (by simpa using h)
    by_cases ha : p a = true
    · simp only [List.take_succ_cons, List.countP_cons, ha, ↓reduceIte, List.filter_cons,
        List.getElem_cons_succ, List.getElem?_cons_succ]
      exact ih
    · simp only [List.take_succ_cons, List.countP_cons, ha, List.filter_cons,
        List.getElem_cons_succ, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc x, P acc → P (f acc x)) : ∀ (xs : List α) (acc : β), P acc → P (xs.foldl f acc)
  | [], _, h => h
  | x :: xs, acc, h => foldl_inv P f hf xs (f acc x) (hf acc x h)

/-! ## The preprocessed indices and the fixed traces -/

theorem foldl_isSome {α : Type} (p : α → Bool)
    (f : Array (Option Nat) × Nat → α → Array (Option Nat) × Nat)
    (hf : ∀ acc c, (f acc c).1.toList.map Option.isSome =
      acc.1.toList.map Option.isSome ++ [p c]) :
    ∀ (xs : List α) (acc : Array (Option Nat) × Nat),
      (xs.foldl f acc).1.toList.map Option.isSome = acc.1.toList.map Option.isSome ++ xs.map p
  | [], _ => by simp
  | c :: rest, acc => by
    rw [List.foldl_cons, foldl_isSome p f hf rest, hf]
    simp

/-- A circuit has a preprocessed index exactly when it has a fixed trace. -/
theorem prepIndices_isSome (cs : Array KeyCircuit) :
    (prepIndices cs).toList.map Option.isSome =
      cs.toList.map (fun c => c.preprocessedHeight != 0) := by
  unfold prepIndices
  rw [← Array.foldl_toList, foldl_isSome (fun c => c.preprocessedHeight != 0)]
  · simp
  · rintro ⟨out, k⟩ c
    by_cases hc : c.preprocessedHeight = 0 <;> simp [hc]

theorem prepIndices_getD_isSome (cs : Array KeyCircuit) {j : Nat} (hj : j < cs.size) :
    ((prepIndices cs).getD j none).isSome = (cs[j].preprocessedHeight != 0) := by
  have h := congrArg (·[j]?) (prepIndices_isSome cs)
  simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hj,
    Option.map_some] at h
  rw [Array.getD_eq_getD_getElem?]
  cases hp : (prepIndices cs)[j]? with
  | none => simp [hp] at h
  | some x => simp only [hp, Option.map_some, Option.some.injEq] at h; simpa using h

theorem foldl_range_push {β : Type} (q : Nat → Bool) (v : Nat → Nat → β) (w : β)
    (f : Array β × Nat → Nat → Array β × Nat)
    (hf : ∀ T k ci, f (T, k) ci = if q ci then (T.push (v ci k), k + 1) else (T.push w, k)) :
    ∀ m, (List.range m).foldl f (#[], 0) =
      (((List.range m).map fun ci => if q ci then v ci ((List.range ci).countP q) else w).toArray,
        (List.range m).countP q)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_push q v w f hf m, List.foldl_cons,
      List.foldl_nil, hf]
    cases hq : q m <;> simp [hq, List.countP_append]

/-- The fixed traces of `fixedTrace`, circuit by circuit: the `k`-th circuit with a preprocessed
index has the rows of the `k`-th table with rows. -/
theorem fixedTrace_eq {D : Type} (sys : System Goldilocks D) (tables : Array FixedTables.Table) :
    FixedTables.fixedTrace sys tables =
      ((List.range sys.circuits.size).map fun ci =>
        if (sys.preprocessedIndices.getD ci none).isSome then
          ((tables.filter (·.height != 0)).getD
            ((List.range ci).countP fun j => (sys.preprocessedIndices.getD j none).isSome)
            { height := 0, width := 0, rows := #[] }).rows
        else #[]).toArray := by
  unfold FixedTables.fixedTrace
  dsimp only
  rw [foldl_range_push (fun ci => (sys.preprocessedIndices.getD ci none).isSome)
    (fun _ k => ((tables.filter (·.height != 0)).getD k
      { height := 0, width := 0, rows := #[] }).rows) #[]]
  intro T k ci
  rfl

theorem fixedTrace_congr {D D' : Type} {s1 : System Goldilocks D} {s2 : System Goldilocks D'}
    (hc : s1.circuits = s2.circuits) (hi : s1.preprocessedIndices = s2.preprocessedIndices)
    (tables : Array FixedTables.Table) :
    FixedTables.fixedTrace s1 tables = FixedTables.fixedTrace s2 tables := by
  unfold FixedTables.fixedTrace
  rw [hc, hi]

theorem fixedRoot_congr {s1 s2 : System Goldilocks Digest} (hc : s1.circuits = s2.circuits)
    (hi : s1.preprocessedIndices = s2.preprocessedIndices) (hf : s1.fri = s2.fri)
    (T : FixedKeygen.FixedTrace Goldilocks) :
    FixedKeygen.fixedRoot s1 T = FixedKeygen.fixedRoot s2 T := by
  simp only [FixedKeygen.fixedRoot, FixedKeygen.fixedRootWith, FixedKeygen.fixedMats, hc, hi, hf]

/-! ## The key -/

theorem lowerInput_preprocessed (lb ext : Nat) (inp : CircuitInput Fp) :
    (lowerInput lb ext inp).preprocessed = inp.preprocessed := by
  unfold lowerInput retune
  split <;> rfl

theorem toPinnedSystem_fields {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) :
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
      sys.preprocessedIndices = k.preprocessedIndices ∧ sys.fri = k.params.toFriParams := by
  unfold Key.toPinnedSystem Key.buildSystem at h
  split at h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem assembleKey_indices {params : KeyParams} {circuits : Array KeyCircuit}
    {commit : Option (Array Digest)} {k : Key} (h : assembleKey params circuits commit = .ok k) :
    k.preprocessedIndices = prepIndices circuits := by
  unfold assembleKey at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      rfl
    · cases h

/-- `withFixedRoot` sets the commitment to the root of the fixed traces of the template's system. -/
theorem withFixedRoot_eq {template k : Key} {tables : Array FixedTables.Table}
    (h : withFixedRoot template tables = .ok k) :
    ∃ sysT, template.toPinnedSystem = some sysT ∧
      k = { template with
        preprocessedCommit := some #[FixedKeygen.fixedRoot sysT
          (FixedTables.fixedTrace sysT tables)] } := by
  unfold withFixedRoot at h
  split at h
  · cases h
  · rename_i sysT hsysT
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq] at h
      exact ⟨sysT, hsysT, h.symm⟩
    · cases h

/-- The preprocessed indices of a key computed by `formalKeyOf` rank its circuits with a fixed
trace. -/
theorem formalKeyOf_indices {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    k.preprocessedIndices = prepIndices k.circuits := by
  unfold formalKeyOf at h
  split at h
  · cases h
  · split at h
    · rw [assembleKey_indices h, (assembleKey_spec h).1]
    · split at h
      · cases h
      · rename_i template ht
        obtain ⟨_, _, rfl⟩ := withFixedRoot_eq h
        exact (assembleKey_indices ht).trans (by rw [(assembleKey_spec ht).1])

/-- **The commitment of a key computed by `formalKeyOf`**: with `sys` its pinned system, the key
commits to the root of `T = fixedTrace sys tables` whenever one of its circuits has a fixed trace,
and to nothing otherwise. -/
theorem formalKeyOf_commit {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} {sys : System Goldilocks Digest}
    (h : formalKeyOf params inputs tables = .ok k) (hsys : k.toPinnedSystem = some sys) :
    (k.circuits.all (·.preprocessedHeight == 0) = true ∧ k.preprocessedCommit = none) ∨
      (k.circuits.all (·.preprocessedHeight == 0) = false ∧
        k.preprocessedCommit =
          some #[FixedKeygen.fixedRoot sys (FixedTables.fixedTrace sys tables)]) := by
  unfold formalKeyOf at h
  split at h
  · cases h
  · rename_i cs _
    split at h
    · rename_i hall
      obtain ⟨hc, -, hcommit, -⟩ := assembleKey_spec h
      exact Or.inl ⟨by rw [hc]; exact hall, hcommit⟩
    · rename_i hall
      split at h
      · cases h
      · rename_i template ht
        obtain ⟨hct, -, -, -⟩ := assembleKey_spec ht
        obtain ⟨sysT, hsysT, rfl⟩ := withFixedRoot_eq h
        refine Or.inr ⟨by simpa [hct] using hall, ?_⟩
        obtain ⟨c1, i1, f1⟩ := toPinnedSystem_fields hsysT
        obtain ⟨c2, i2, f2⟩ := toPinnedSystem_fields hsys
        have hc : sysT.circuits = sys.circuits := c1.trans c2.symm
        have hi : sysT.preprocessedIndices = sys.preprocessedIndices := i1.trans i2.symm
        have hf : sysT.fri = sys.fri := f1.trans f2.symm
        simp only
        rw [fixedTrace_congr hc hi, fixedRoot_congr hc hi hf]

/-- The fixed shapes of the circuits of a key computed by `formalKeyOf` are those of its inputs. -/
theorem formalKeyOf_shapes {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    k.circuits.toList.map (fun kc => (kc.preprocessedWidth, kc.preprocessedHeight)) =
      inputs.map (fun inp => (inp.preprocessed.width, inp.preprocessed.height)) := by
  have href := formalKeyOf_refines h
  unfold KeyGraphRefinesLowering at href
  rw [forall₂_map_eq
    (g := fun c : CompiledCircuit Fp => (c.preprocessed.width, c.preprocessed.height))
    (fun a b hr => by rw [hr.preprocessedWidth, hr.preprocessedHeight]) href, List.map_map]
  apply List.map_congr_left
  intro inp _
  simp only [Function.comp_apply, lowerInput_preprocessed]

/-! ## The lowered circuits -/

/-- The function circuits have no fixed trace. -/
theorem lowerPlanFunctionsOrdered_preprocessed {F : Type} [Field F] [DecidableEq F]
    {source : Aiur.Circuit.System F} {id : String → Except String Nat} (callableId : String → Nat)
    (plan : Aiur.Optimized.Grouping.Plan source id) :
    ∀ c ∈ lowerPlanFunctionsOrdered callableId plan, c.preprocessed = {} := by
  unfold lowerPlanFunctionsOrdered
  apply foldl_inv
    (fun acc : List String × List (CircuitInput F) => ∀ c ∈ acc.2, c.preprocessed = {})
  · rintro ⟨emitted, out⟩ chip hP
    dsimp only at hP ⊢
    split
    · split
      · exact hP
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hP c hc
        · rw [List.mem_singleton] at hc; subst hc; rfl
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hP c hc
      · rw [List.mem_singleton] at hc; subst hc; rfl
  · intro c hc; cases hc

/-- The vectorized function circuits have no fixed trace. -/
theorem lowerVectorizedPlanFunctionsOrdered_preprocessed {F : Type} [Field F] [DecidableEq F]
    {source : Aiur.Circuit.System F} {id : String → Except String Nat} (callableId : String → Nat)
    (vplan : Aiur.Optimized.Vectorize.VectorizedPlan source id) :
    ∀ c ∈ Aiur.Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan,
      c.preprocessed = {} := by
  unfold Aiur.Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered
  apply foldl_inv
    (fun acc : List String × List (CircuitInput F) => ∀ c ∈ acc.2, c.preprocessed = {})
  · rintro ⟨emitted, out⟩ chip hP
    dsimp only at hP ⊢
    split
    · split
      · exact hP
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hP c hc
        · rw [List.mem_singleton] at hc; subst hc; rfl
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hP c hc
      · rw [List.mem_singleton] at hc; subst hc
        unfold Aiur.Optimized.Vectorize.lowerVectorizedChip
        split <;> rfl
  · intro c hc; cases hc

/-! ## The rows of a fixed table -/

/-- Appending chunks of the widths `Consec` lists ends at its last column. -/
theorem foldl_append_size {α : Type} (wd : Nat → Nat) (chunk : Nat → Array α) :
    ∀ (cs : List (Nat × Nat)) (row : Array α) (n m : Nat), FixedTables.Consec wd n cs m →
      row.size = n → (∀ p ∈ cs, (chunk p.1).size = wd p.1) →
      (cs.foldl (fun row p => row ++ chunk p.1) row).size = m
  | [], _, _, _, hc, hsize, _ => by
    simp only [FixedTables.Consec] at hc
    simpa [← hc] using hsize
  | p :: rest, row, n, m, hc, hsize, hw => by
    obtain ⟨-, hrest⟩ := hc
    simp only [List.foldl_cons]
    exact foldl_append_size wd chunk rest (row ++ chunk p.1) (n + wd p.1) m hrest
      (by rw [Array.size_append, hsize, hw p List.mem_cons_self])
      (fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- Every row of the fixed table of a group with rows has the width of the group's columns. -/
theorem _root_.Ix.Cert.MultiStark.FixedTables.Source.groupTable_row_size {s : Source}
    (hshape : s.shapeOk = true)
    {g : Nat × Array Nat} (hg : g ∈ s.groups) (hreal : s.rowCount g.1 ≠ 0) {r : Nat}
    (hr : r < (s.rowCount g.1).nextPowerOfTwo) :
    ((s.groupTable g).rows.getD r #[]).size = (s.columns g.2).2 := by
  set src := if r < s.rowCount g.1 then r else 0 with hsrc
  have hsrcLt : src < s.rowCount g.1 := by
    rw [hsrc]; split <;> omega
  obtain ⟨hconsec, hCtables, -⟩ := s.columns_spec g.2
  have hchunk : ∀ p ∈ (s.columns g.2).1.toList,
      ((s.row p.1 src).map Goldilocks.ofNat).size = s.tableWidth p.1 := by
    intro p hp
    obtain ⟨mi', hmi', hp1⟩ := hCtables p hp
    obtain ⟨hlt', hrows'⟩ := s.groups_mem hg (Array.mem_toList_iff.mp hmi')
    have := s.shapeOk_spec hshape hlt' (r := src) (by rw [hrows']; exact hsrcLt)
    rw [Array.size_map]
    rcases hp1 with hp1 | hp1 <;> rw [hp1]
    · exact this.1
    · exact this.2
  rw [s.groupTable_row g hreal hr]
  exact foldl_append_size s.tableWidth (fun t => (s.row t src).map Goldilocks.ofNat) _ _ 1 _
    hconsec rfl hchunk

theorem baseToFp_eq_cast (x : Goldilocks) :
    Ix.Cert.MultiStark.baseToFp x = ((x.toNat : Nat) : Fp) :=
  rfl

/-- A row of a fixed table read by `fixedRowFp`'s formula, at the table's width, is the row of
its cells. -/
theorem row_read_eq_cell (t : FixedTables.Table) {r : Nat}
    (hsize : (t.rows.getD r #[]).size = t.width)
    (j : Nat) :
    (if j < t.width then Ix.Cert.MultiStark.baseToFp ((t.rows.getD r #[]).getD j 0) else 0) =
      ((t.cell r j : Nat) : Fp) := by
  unfold FixedTables.Table.cell
  split
  · rename_i hj
    rw [← hsize] at hj
    rw [Array.getElem?_eq_getElem hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
    rfl
  · rename_i hj
    rw [← hsize] at hj
    rw [Array.getElem?_eq_none (by omega)]
    simp

/-! ## The link -/

/-- **The fixed traces of a Lean-computed key are the lowered fixed tables.** For a bytecode
program `b` over the naturals, the key `formalKeyOf params inputs tables` of the circuit inputs
`lowerFullInputs callableId plan (fixedMapsOfBytecode b) …` and the fixed tables
`(Source.ofBytecode b).fixedTables`, with pinned system `sys`, satisfies `FixedTableSem` at
`T = fixedTrace sys tables` (the traces the key commits to, `formalKeyOf_commit`), after the
`nFn` function circuits of the plan, for the lowered fixed tables `lowerFixedTables
(fixedMapsOfBytecode b) lb`, provided the tables have the shape `Source.shapeOk` checks and their
call tuples are encoded map claims of `source` (`Source.claimsCoveredB`). -/
theorem fixedTableSem_of_formalKey {params : KeyParams} {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {plan : Aiur.Optimized.Grouping.Plan psrc id} {b : Aiur.Execution.Bytecode Nat}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (hkey : formalKeyOf params
      (lowerFullInputs callableId plan (fixedMapsOfBytecode b) romWidths lb segmented romLayout)
      (Source.ofBytecode b).fixedTables = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Source.ofBytecode b).shapeOk = true)
    (hclaims : (Source.ofBytecode b).claimsCoveredB b.functions.length source callableId = true) :
    FixedTableSem sys (FixedTables.fixedTrace sys (Source.ofBytecode b).fixedTables) source
      callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb) := by
  set s := Source.ofBytecode b with hs
  set tables := s.fixedTables with htables
  set fns := lowerPlanFunctionsOrdered callableId plan with hfns
  set tbls := lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb with htbls
  set roms := lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout with hroms
  have hinputs : lowerFullInputs callableId plan (fixedMapsOfBytecode b) romWidths lb segmented
      romLayout = fns ++ tbls ++ roms := rfl
  rw [hinputs] at hkey
  intro i hi hpos
  -- the group of table `i`
  have hgroupsT : tbls = s.groups.toList.map fun g =>
      FixedTables.lowerGroupCircuit lb (FixedTables.groupView b g) := by
    rw [htbls, FixedTables.lowerFixedTables_eq, FixedTables.groupFixedMaps_fixedMapsOfBytecode,
      List.map_map]
    rfl
  have hgi : i < s.groups.size := by
    have := hi; rw [hgroupsT] at this; simpa using this
  set g := s.groups[i] with hg
  have hgmem : g ∈ s.groups := Array.getElem_mem hgi
  have htbl_i : tbls[i] = FixedTables.lowerGroupCircuit lb (FixedTables.groupView b g) := by
    simp only [hgroupsT, List.getElem_map, Array.getElem_toList, hg]
  have hreal : s.rowCount g.1 ≠ 0 := by
    intro hreal
    rw [htbl_i] at hpos
    simp [FixedTables.lowerGroupCircuit, FixedTables.groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨hprepShape, hlookups⟩ := FixedTables.lowerGroupCircuit_lookups (F := Fp) b lb hgmem hreal
  have htabSize : tables.size = s.groups.size := by
    simp [htables, FixedTables.Source.fixedTables_eq]
  have hiT : i < tables.size := by omega
  have htab_i : tables[i] = s.groupTable g := by
    simp only [htables, FixedTables.Source.fixedTables_eq, Array.getElem_map, hg]
  obtain ⟨htw, hth⟩ := s.groupTable_shape g
  simp only [hreal, ↓reduceIte] at htw hth
  -- the key circuit `nFn + i`
  have hks := formalKeyOf_shapes hkey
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
  have hsi' : sys.preprocessedIndices = prepIndices key.circuits :=
    hsi.trans (formalKeyOf_indices hkey)
  have hsysc : sys.circuits.getD (fns.length + i) default =
      key.circuits[fns.length + i].toCircuit := by
    rw [hsc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hci]
    rfl
  have hpow : 0 < (s.rowCount g.1).nextPowerOfTwo := Nat.pos_of_ne_zero (by
    have := Nat.le_nextPowerOfTwo (s.rowCount g.1); omega)
  -- the preprocessed indices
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
  -- the fixed rows of circuit `nFn + i`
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
    have hshapeL := FixedTables.lowerFixedTables_shape (F := Fp) b lb
    have hT := congrArg (List.map Prod.snd) hshapeL
    simp only [List.map_map] at hT
    rw [show (tbls.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))) =
        tables.toList.map (Prod.snd ∘ fun t : FixedTables.Table => (t.width, t.height)) from hT,
      ← List.map_take, List.countP_map]
    rfl
  have hrows : Cryptix.CertiFRI.Exec.Stark.fixedRows (FixedTables.fixedTrace sys tables) (fns.length + i) =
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
    have hf := getElem?_filter_countP (fun t : FixedTables.Table => t.height != 0) tables.toList i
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
  rw [FixedTables.fixedLookup_eval s _ hshape hord hgmem hreal tr hr' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hgmem hmi
  exact (Source.claimsCoveredB_spec hclaims) x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

/-- `fixedTableSem_of_formalKey` for a bytecode program `bc` over a field, its fixed tables read
through `enc` (`natView`). -/
theorem fixedTableSem_of_formalKey_natView {F : Type} (enc : F → Nat)
    (bc : Aiur.Execution.Bytecode F) {params : KeyParams} {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {plan : Aiur.Optimized.Grouping.Plan psrc id}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (hkey : formalKeyOf params
      (lowerFullInputs callableId plan (fixedMapsOfBytecode bc) romWidths lb segmented romLayout)
      (Source.ofBytecode (natView enc bc)).fixedTables = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Source.ofBytecode (natView enc bc)).shapeOk = true)
    (hclaims : (Source.ofBytecode (natView enc bc)).claimsCoveredB bc.functions.length source
      callableId = true) :
    FixedTableSem sys (FixedTables.fixedTrace sys (Source.ofBytecode (natView enc bc)).fixedTables)
      source callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) (fixedMapsOfBytecode bc) lb) := by
  have h := fixedTableSem_of_formalKey (b := natView enc bc) source
    (by rwa [fixedMapsOfBytecode_natView]) hsys hshape
    (by rwa [natView_functions_length])
  rwa [fixedMapsOfBytecode_natView] at h

/-- Vectorized companion of `fixedTableSem_of_formalKey`: the fixed traces of a Lean-computed
vectorized key are the lowered fixed tables. -/
theorem fixedTableSem_of_vectorizedFormalKey {params : KeyParams} {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {vplan : Aiur.Optimized.Vectorize.VectorizedPlan psrc id} {b : Aiur.Execution.Bytecode Nat}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (hkey : formalKeyOf params
      (lowerVectorizedFullInputs callableId vplan (fixedMapsOfBytecode b) romWidths lb segmented
        romLayout)
      (Source.ofBytecode b).fixedTables = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Source.ofBytecode b).shapeOk = true)
    (hclaims : (Source.ofBytecode b).claimsCoveredB b.functions.length source callableId = true) :
    FixedTableSem sys (FixedTables.fixedTrace sys (Source.ofBytecode b).fixedTables) source
      callableId
      (Aiur.Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
      (lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb) := by
  set s := Source.ofBytecode b with hs
  set tables := s.fixedTables with htables
  set fns := Aiur.Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan with hfns
  set tbls := lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb with htbls
  set roms := lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout with hroms
  have hinputs : lowerVectorizedFullInputs callableId vplan (fixedMapsOfBytecode b) romWidths lb
      segmented romLayout = fns ++ tbls ++ roms := rfl
  rw [hinputs] at hkey
  intro i hi hpos
  have hgroupsT : tbls = s.groups.toList.map fun g =>
      FixedTables.lowerGroupCircuit lb (FixedTables.groupView b g) := by
    rw [htbls, FixedTables.lowerFixedTables_eq, FixedTables.groupFixedMaps_fixedMapsOfBytecode,
      List.map_map]
    rfl
  have hgi : i < s.groups.size := by
    have := hi; rw [hgroupsT] at this; simpa using this
  set g := s.groups[i] with hg
  have hgmem : g ∈ s.groups := Array.getElem_mem hgi
  have htbl_i : tbls[i] = FixedTables.lowerGroupCircuit lb (FixedTables.groupView b g) := by
    simp only [hgroupsT, List.getElem_map, Array.getElem_toList, hg]
  have hreal : s.rowCount g.1 ≠ 0 := by
    intro hreal
    rw [htbl_i] at hpos
    simp [FixedTables.lowerGroupCircuit, FixedTables.groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨hprepShape, hlookups⟩ := FixedTables.lowerGroupCircuit_lookups (F := Fp) b lb hgmem hreal
  have htabSize : tables.size = s.groups.size := by
    simp [htables, FixedTables.Source.fixedTables_eq]
  have hiT : i < tables.size := by omega
  have htab_i : tables[i] = s.groupTable g := by
    simp only [htables, FixedTables.Source.fixedTables_eq, Array.getElem_map, hg]
  obtain ⟨htw, hth⟩ := s.groupTable_shape g
  simp only [hreal, ↓reduceIte] at htw hth
  have hks := formalKeyOf_shapes hkey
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
  have hsi' : sys.preprocessedIndices = prepIndices key.circuits :=
    hsi.trans (formalKeyOf_indices hkey)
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
      simp [lowerVectorizedPlanFunctionsOrdered_preprocessed callableId vplan c hc]
    rw [hz, Nat.zero_add, List.take_append_of_le_length (by simp; omega)]
    have hshapeL := FixedTables.lowerFixedTables_shape (F := Fp) b lb
    have hT := congrArg (List.map Prod.snd) hshapeL
    simp only [List.map_map] at hT
    rw [show (tbls.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))) =
        tables.toList.map (Prod.snd ∘ fun t : FixedTables.Table => (t.width, t.height)) from hT,
      ← List.map_take, List.countP_map]
    rfl
  have hrows : Cryptix.CertiFRI.Exec.Stark.fixedRows (FixedTables.fixedTrace sys tables) (fns.length + i) =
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
    have hf := getElem?_filter_countP (fun t : FixedTables.Table => t.height != 0) tables.toList i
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
  rw [FixedTables.fixedLookup_eval s _ hshape hord hgmem hreal tr hr' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hgmem hmi
  exact (Source.claimsCoveredB_spec hclaims) x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

/-- `fixedTableSem_of_vectorizedFormalKey` for a bytecode program `bc` over a field, its fixed
tables read through `enc` (`natView`). -/
theorem fixedTableSem_of_vectorizedFormalKey_natView {F : Type} (enc : F → Nat)
    (bc : Aiur.Execution.Bytecode F) {params : KeyParams} {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {vplan : Aiur.Optimized.Vectorize.VectorizedPlan psrc id}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (hkey : formalKeyOf params
      (lowerVectorizedFullInputs callableId vplan (fixedMapsOfBytecode bc) romWidths lb segmented
        romLayout)
      (Source.ofBytecode (natView enc bc)).fixedTables = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Source.ofBytecode (natView enc bc)).shapeOk = true)
    (hclaims : (Source.ofBytecode (natView enc bc)).claimsCoveredB bc.functions.length source
      callableId = true) :
    FixedTableSem sys (FixedTables.fixedTrace sys (Source.ofBytecode (natView enc bc)).fixedTables)
      source callableId
      (Aiur.Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vplan).length
      (lowerFixedTables (F := Fp) (fixedMapsOfBytecode bc) lb) := by
  have h := fixedTableSem_of_vectorizedFormalKey (b := natView enc bc) source
    (by rwa [fixedMapsOfBytecode_natView]) hsys hshape
    (by rwa [natView_functions_length])
  rwa [fixedMapsOfBytecode_natView] at h

/-- **The commitment, in the terms of `FixedTableSem`.** A key with pinned system `sys` that
commits to nothing exactly when none of its circuits has a fixed trace (`formalKeyOf_commit`), and
whose fixed tables satisfy `FixedTableSem`, either commits to the root `r` or has no lowered fixed
table with rows. -/
theorem commit_of_fixedTableSem {key : Key} {sys : System Goldilocks Digest}
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks} {source : Aiur.Circuit.System Fp}
    {callableId : String → Nat} {nFn : Nat} {tbls : List (CircuitInput Fp)} {r : Digest}
    (hcommit : (key.circuits.all (·.preprocessedHeight == 0) = true ∧
        key.preprocessedCommit = none) ∨
      (key.circuits.all (·.preprocessedHeight == 0) = false ∧
        key.preprocessedCommit = some #[r]))
    (hsys : key.toPinnedSystem = some sys)
    (hsem : FixedTableSem sys T source callableId nFn tbls) :
    key.preprocessedCommit = some #[r] ∨
      (key.preprocessedCommit = none ∧
        ∀ (i : Nat) (hi : i < tbls.length), (tbls[i]'hi).preprocessed.height = 0) := by
  rcases hcommit with ⟨hall, hnone⟩ | ⟨-, hsome⟩
  · refine Or.inr ⟨hnone, fun i hi => ?_⟩
    apply Nat.eq_zero_of_not_pos
    intro hpos
    have hh := (hsem i hi hpos).2.1
    obtain ⟨hsc, -, -⟩ := toPinnedSystem_fields hsys
    rw [hsc, Array.getD_eq_getD_getElem?, Array.getElem?_map] at hh
    cases hget : key.circuits[nFn + i]? with
    | none =>
      rw [hget, Option.map_none, Option.getD_none] at hh
      exact absurd hh (Nat.lt_irrefl 0)
    | some c =>
      rw [hget] at hh
      have hmem : c ∈ key.circuits := Array.mem_of_getElem? hget
      have := Array.all_eq_true'.mp hall c hmem
      simp only [Option.map_some, Option.getD_some, KeyCircuit.toCircuit] at hh
      simp only [beq_iff_eq] at this
      omega
  · exact Or.inl hsome

end Ix.Cert.MultiStark.FormalKey
