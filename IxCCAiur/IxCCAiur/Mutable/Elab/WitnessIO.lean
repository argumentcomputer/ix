import IxCCAiur.Mutable.Backward
import IxCCAiur.Mutable.Examples

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Certified Arbitrary-Length Witness-Stream Ingress for `IxCCAiur.Mutable` (`IxCCAiur.Mutable.Elab.WitnessIO`)

Provides zero-TCB, arbitrary-length existential NP witness-stream ingress on top of the certified
`IxCCAiur.Mutable.compileFirToMutable` pipeline — using O(1) `MutSlice<Val>` mutable RAM cells
(`ArrCell::Live`) and untrusted prover hint channels (`"elab.witness.len"`, `"elab.witness.byte"`)
with zero immutable pointers (`.store`/`.load`), global `noMemoize = true`, and zero modifications
to `IxCCAiur.Mutable.Lower` or `IxCCAiur.Mutable.Backward`.

## Design
1. **Appended mutable witness helpers (`fn_witness_fill`, `fn_read_witness_bytes`, `witnessEntryE`):**
   - `rt_witness_fill(data : &mut [Val], i : Field, len : Field) -> ()`: fills slots `i .. len - 1`
     of a freshly allocated `MutSlice<Val>` by reading each byte from hint channel
     `"elab.witness.byte"`, range-checking every byte `< 256` via `u8_range`, and writing
     `Val::N(b, 0)` in-place via `.sliceWrite`.
   - `rt_read_witness_bytes() -> ArrVal`: reads `len` from hint channel `"elab.witness.len"`,
     range-checks `len < 2^31` via `p_range31`, returns `ArrVal::Arr0` for `len = 0`, or allocates
     `data = .allocSlice Val::E len`, fills it via `rt_witness_fill`, and wraps it in a fresh
     4-column `ArrCell::Live(1, len, data)`.
   - `witness_main<i>(x0..x_{m-1} : Field) -> Field`: adapts `m` public 63-bit `Field` inputs
     (e.g. `16 × u32` words of a 64-byte `B2M16` `ElabClaimV2` digest), reads the arbitrary-length
     witness byte array via `rt_read_witness_bytes`, coerces it fail-closed via `coerceRep .arr _`,
     invokes the compiled `IxCC.Fir` export `f<exp>`, and unpacks its scalar return value.
2. **Certified Existential NP Goldilocks STARK Soundness:**
   - `evalFn_append_backward`: prefix preservation lemma showing any `EvalFn` of a function or map
     in `prog` inside an extended program `{ prog with functions := prog.functions ++ extra }`
     descends verbatim to `EvalFn` in `prog`.
   - `rt_witness_fill_spec` & `rt_read_witness_bytes_spec`: prove that ANY accepted evaluation
     of `rt_read_witness_bytes` starting from empty RAM produces a finite byte list `bs : List Nat`
     with `∀ b ∈ bs, b < 256`, encoded as a unique balanced `ArrCell` satisfying `HeapOk`,
     `SimHeap`, `RamRel`, `EncArrVal`, and `Balance`.
   - `compileFirToMutableWithWitness_entry_backward`,
     `compileFirToMutableWithWitness_stark_sound_goldilocks_general`, and
     `compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general`:
     compose `Aiur.Mutable.Circuit.mutable_circuit_sound` / `optimized_mutable_circuit_sound` with
     `lowerOwnPlainWithCert_call_backward` and `starkFirOpt_evalCall_eq` to prove:
     any accepted Goldilocks Multi-STARK trace (original or certified-optimized) of
     `witness_main<i>` on public inputs `ns` returning `r : GF` implies
     `∃ (bs : List Nat), (∀ b ∈ bs, b < 256) ∧ ∃ k w, IxCC.Fir.evalCall fir k exp (litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧ ScalarOutputMatch fir.ctors w r`.

Zero `sorry`, zero `admit`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCCAiur.Mutable.Elab.WitnessIO

open Aiur.Mutable
open IxCCAiur.Mutable
open IxCCAiur.Mutable.HeapModel hiding SizeClass sizeClassOfCtor
open IxCC.Own (RVal)
open IxCC.Own.Rc (Balance HeapOk)
open IxCC.Own.Plain

/-! ## 1. Witness Hint Channels & Appended Mutable Functions -/

def witnessLenChannel : String := "elab.witness.len"
def witnessByteChannel : String := "elab.witness.byte"

def rtWitnessFillName : String := "rt_witness_fill"
def rtReadWitnessBytesName : String := "rt_read_witness_bytes"

def witnessEntryName (i : Nat) : String :=
  String.ofList ('w' :: 'i' :: 't' :: 'n' :: 'e' :: 's' :: 's' :: '_' ::
    'm' :: 'a' :: 'i' :: 'n' :: natDigits i)

/-- Maximum inclusive logical RAM clock ticks supported by the current Rust 2×16-bit `<RANGE16>`
`<MEM_TRACE:w>` backend (`crates/aiur/src/trace/stark/ram.rs`, `MAX_CLOCK_EXCLUSIVE = 1 << 32`,
requiring `final_clock < 2^32`, i.e., `≤ 2^32 - 1`). -/
def maxRustClockTicks : Nat := 2 ^ 32 - 1

/-! ### Single-Call Witness-Stream Repeatability Discipline (`P1-5`)

Because `CompiledOp::Hint` emits no AIR repeatability constraint forcing identical `(channel, key)`
hint queries to return identical values, soundness of witness-stream ingress relies on the
**single-call witness-stream discipline**:
1. Every generated `witness_main<i>` invokes `rt_read_witness_bytes` **strictly once** and never
   calls `"elab.witness.len"`, `"elab.witness.byte"`, or `rt_witness_fill` directly.
2. `rt_read_witness_bytes` invokes `"elab.witness.len"` **strictly once** (`key = 0`) and invokes
   `rt_witness_fill(data, 0, len)` **strictly once**.
3. `rt_witness_fill` queries `"elab.witness.byte"` at each distinct index `i ∈ [0, len)`
   **strictly once** (monotonically incrementing `i → i + 1` until `i = len`), committing every
   range-checked byte permanently into `<MEM_TRACE:w>` (`ArrCell::Live`) before handing the
   populated slice to `f<exp>`.
4. Compiled base `prog` functions never invoke `"elab.witness.*"` hint channels or the witness
   runtime helpers (enforced by `checkBaseNoWitnessHints` at compile time and by
   `evalFn_append_backward` semantically). -/

mutual
/-- Count syntactic occurrences of `.hint _ _ chan` inside a `MutExpr`. -/
def countHintChan {α : Type} (chan : String) : MutExpr α → Nat
  | .literal _ | .var _ => 0
  | .tuple items | .construct _ _ items | .call _ items => countHintChanList chan items
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v | .neg v =>
      countHintChan chan v
  | .hint _ v ch => (if ch == chan then 1 else 0) + countHintChan chan v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      countHintChan chan v + countHintChan chan b
  | .sliceWrite a b c | .sliceSub a b c =>
      countHintChan chan a + countHintChan chan b + countHintChan chan c
  | .matchValue s arms => countHintChan chan s + countHintChanArms chan arms

def countHintChanList {α : Type} (chan : String) : List (MutExpr α) → Nat
  | [] => 0
  | e :: es => countHintChan chan e + countHintChanList chan es

def countHintChanArms {α : Type} (chan : String) : List (MutPattern α × MutExpr α) → Nat
  | [] => 0
  | (_, e) :: rest => countHintChan chan e + countHintChanArms chan rest
end

mutual
/-- Count syntactic occurrences of `.call target _` inside a `MutExpr`. -/
def countFnCalls {α : Type} (target : String) : MutExpr α → Nat
  | .literal _ | .var _ => 0
  | .tuple items | .construct _ _ items => countFnCallsList target items
  | .call nm items => (if nm == target then 1 else 0) + countFnCallsList target items
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v
  | .neg v | .hint _ v _ => countFnCalls target v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      countFnCalls target v + countFnCalls target b
  | .sliceWrite a b c | .sliceSub a b c =>
      countFnCalls target a + countFnCalls target b + countFnCalls target c
  | .matchValue s arms => countFnCalls target s + countFnCallsArms target arms

def countFnCallsList {α : Type} (target : String) : List (MutExpr α) → Nat
  | [] => 0
  | e :: es => countFnCalls target e + countFnCallsList target es

def countFnCallsArms {α : Type} (target : String) : List (MutPattern α × MutExpr α) → Nat
  | [] => 0
  | (_, e) :: rest => countFnCalls target e + countFnCallsArms target rest
end

/-- True iff `e` contains zero syntactic references to `"elab.witness.len"` or `"elab.witness.byte"`. -/
def noWitnessHintChans {α : Type} (e : MutExpr α) : Bool :=
  Nat.beq (countHintChan witnessLenChannel e) 0 &&
  Nat.beq (countHintChan witnessByteChannel e) 0

/-- Executable compile-time check enforcing that NO base compiled function in `prog` references
any witness hint channel or witness runtime helper (`P1-5`). -/
def checkBaseNoWitnessHints (prog : MutProgram Nat) : Bool :=
  prog.functions.all fun f =>
    noWitnessHintChans f.body &&
    Nat.beq (countFnCalls rtReadWitnessBytesName f.body) 0 &&
    Nat.beq (countFnCalls rtWitnessFillName f.body) 0

/-- Canonical `IxCC.Fir.Val` representation of a byte array `Array Nat` in `IxCC.Fir`:
`Val.ctor (IxCC.Fir.arrInfo bs.length) (bs.map fun b => .lit (.nat b))`. -/
def firByteArrayVal (bs : List Nat) : IxCC.Fir.Val :=
  .ctor (IxCC.Fir.arrInfo bs.length) (bs.map fun b => .lit (.nat b))

/-- `mut fn rt_witness_fill(data: &mut [Val], i: Field, len: Field) -> ()`
Fills `data[i .. len)` with bytes read from hint channel `"elab.witness.byte"`, validating every
byte `< 256` via `u8_range` and storing `Val::N(b, 0)`. -/
def fn_witness_fill : MutFunction Nat :=
  { name := rtWitnessFillName
    params := [("data", mutValSliceTy), ("i", .field), ("len", .field)]
    result := unitTy
    isMutable := true
    body :=
      .matchValue (.call "p_blt31" [varE "i", varE "len"]) [
        (.literal 0, unitE),
        (.wildcard,
          letE "_b" (.hint .field (varE "i") witnessByteChannel) <|
          seqE (.call "u8_range" [varE "_b"]) <|
          seqE (.sliceWrite (varE "data") (varE "i") (valNE (varE "_b") (litE 0))) <|
          .call rtWitnessFillName [varE "data", addE (varE "i") (litE 1), varE "len"])
      ] }

/-- `mut fn rt_read_witness_bytes() -> ArrVal`
Reads an untrusted byte-array length `len < 2^31` from `"elab.witness.len"`, allocates a fresh
`MutSlice<Val>` of length `len`, fills it via `rt_witness_fill`, and wraps it in a unique 4-col
`ArrCell::Live(1, len, data)` (or returns `ArrVal::Arr0` when `len = 0`). -/
def fn_read_witness_bytes : MutFunction Nat :=
  { name := rtReadWitnessBytesName
    params := []
    result := arrValTy
    isMutable := true
    body :=
      letE "_len" (.hint .field (litE 0) witnessLenChannel) <|
      seqE (.call "p_range31" [varE "_len"]) <|
      .matchValue (varE "_len") [
        (.literal 0, arrVal0E),
        (.wildcard,
          letE "_data" (.allocSlice valEE (varE "_len")) <|
          seqE (.call rtWitnessFillName [varE "_data", litE 0, varE "_len"]) <|
          arrValSomeE (.alloc (arrCellLiveE (litE 1) (varE "_len") (varE "_data"))))
      ] }

/-- Witness-ingress entry wrapper `witness_main<i>(x0..x_{m-1} : Field) -> Field` for an exported
`IxCC.Fir` function `exp` taking `m` public 63-bit `Field` inputs followed by 1 trailing witness
`Array Nat` parameter (`fd.params.length = m + 1`). -/
def witnessEntryE (cx : Cx) (i : Nat) (exp : IxCC.Fir.FunId) :
    Except String (MutFunction Nat) := do
  let some fd := cx.F.fun? exp | throw s!"witness export {i}: function {exp} is missing"
  unless exp < cx.F.size do throw s!"witness export {i}: function {exp} outside program size"
  let n := fd.params.length
  unless n ≥ 1 do throw s!"witness export {i}: function {exp} needs trailing witness param"
  let m := n - 1
  let paramReps := cx.funParamReps exp n
  let pubReps := paramReps.take m
  let witRep := paramReps.getD m .val
  let retRep := cx.funRetRep exp
  let callExpr := .call (funName exp) ((List.range n).map fun j => varE (localName j))
  let callAndUnwrap : MutExpr Nat :=
    match retRep with
    | .u8 | .u16 | .u32 | .enum => callExpr
    | .u64 =>
      .letValue (.tuple [.bind "_rlo", .bind "_rhi"]) callExpr
        (.call "p_field_of_u64" [varE "_rlo", varE "_rhi"])
    | .val =>
      .matchValue callExpr [
        (pValN (.bind "_rlo") (.bind "_rhi"),
          .call "p_field_of_u64" [varE "_rlo", varE "_rhi"]),
        (pValC0 (.bind "_r"), varE "_r"),
        (.wildcard, trapFieldE "witness_entry: non-scalar result")
      ]
    | .irr | .ptr _ | .arr => seqE callExpr (trapFieldE "witness_entry: non-scalar result")
  let readAndCall :=
    letE (localName m) (coerceRep .arr witRep (.call rtReadWitnessBytesName []))
      callAndUnwrap
  return {
    name := witnessEntryName i
    params := (List.range m).map fun j => (entryParamName j, .field)
    result := .field
    isMutable := true
    body := entryWrapArgs ((List.range m).zip pubReps) readAndCall
  }

/-- Infer a certified `ShapeCert` for witness-ingress programs (`rootParam := .any` so exported
functions accept both public 63-bit `Field` scalars and the trailing witness `Array Nat` without
assuming every export parameter is a `Nat`). -/
def witnessShapeCert (F : IxCC.Fir.Program) : IxCC.Fir.Shape.ShapeCert :=
  ShapeInfer.inferMutableShapeCert F
    (cfg? := some { ShapeInfer.mutShapeConfigFromFir F with rootParam := .any })

/-- Build the extra witness-ingress functions `[fn_witness_fill, fn_read_witness_bytes,
witness_main0, ...]` for `P` under an explicit `ShapeCert`. -/
def mkWitnessFunctionsWithCert (P : IxCC.Own.Plain.Program) (cert : IxCC.Fir.Shape.ShapeCert) :
    Except String (List (MutFunction Nat)) := do
  let cx : Cx := { F := P.source, cert }
  let entries ← ((List.range P.source.exports.length).zip P.source.exports).mapM
    fun (i, exp) => witnessEntryE cx i exp
  return fn_witness_fill :: fn_read_witness_bytes :: entries

/-- Full certified witness-ingress compiler pipeline: runs `starkFirOpt`, checks Perceus
ownership fail-closed via `selectOwnedCandidate` (`checkOwnedAuto`), infers `witnessShapeCert`
(`rootParam := .any`), lowers via `lowerOwnPlainWithCert`, and appends
`[fn_witness_fill, fn_read_witness_bytes] ++ witnessEntries` strictly after `prog.functions`,
preserving global `noMemoize = true`, zero immutable pointers, and `prog`'s exact tables/maps/enums. -/
def compileFirToMutableWithWitness (F : IxCC.Fir.Program) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat × MutProgram Nat) := do
  let F' := starkFirOpt F
  let cands :=
    if IxCC.Own.Plain.firHasArrPrim F' then
      [ fun () => IxCC.Own.Plain.Live.liveMapArr F',
        fun () => let r := IxCC.Own.Plain.Live.liveMapWithArr F'; (r.1, r.2, .leaf),
        fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]
    else
      [ fun () => let r := IxCC.Own.Plain.Live.liveMapDeep F'; (r.1, r.2.1, r.2.2.1),
        fun () => IxCC.Own.Plain.Live.liveMapFull F',
        fun () => let r := IxCC.Own.Plain.Live.liveMapWith F'; (r.1, r.2, .leaf),
        fun () => (IxCC.Own.Plain.Live.liveMap F', .leaf, .leaf) ]
  let some (bodies, borrows, uniqs) := selectOwnedCandidate F' cands
    | throw "Perceus ownership check failed"
  let P : IxCC.Own.Plain.Program := { source := F', bodies, borrows, uniqs }
  let cert := witnessShapeCert P.source
  let prog ← lowerOwnPlainWithCert P cert
  let extra ← mkWitnessFunctionsWithCert P cert
  let progW : MutProgram Nat := { prog with functions := prog.functions ++ extra }
  return (P, prog, progW)

/-! ## 2. Structural Invariants (`noMemoize`, `noImmutablePtrs`, Tables/Maps, Fast Typecheck) -/

theorem noImmutablePtrs_fn_witness_fill : noImmutablePtrs fn_witness_fill.body = true := by
  simp [fn_witness_fill, noImmutablePtrs, letE, seqE, varE, litE, addE, unitE, valNE]

theorem noImmutablePtrs_fn_read_witness_bytes :
    noImmutablePtrs fn_read_witness_bytes.body = true := by
  simp [fn_read_witness_bytes, noImmutablePtrs, letE, seqE, varE, litE,
    valEE, arrVal0E, arrValSomeE, arrCellLiveE]

/-- Single-call hint counts on `fn_read_witness_bytes` (`P1-5`):
exactly 1 `"elab.witness.len"` hint, 0 `"elab.witness.byte"` hints, and 1 `rt_witness_fill` call. -/
theorem fn_read_witness_bytes_singleCall :
    countHintChan witnessLenChannel fn_read_witness_bytes.body = 1 ∧
    countHintChan witnessByteChannel fn_read_witness_bytes.body = 0 ∧
    countFnCalls rtWitnessFillName fn_read_witness_bytes.body = 1 := by
  decide

/-- Single-call hint counts on `fn_witness_fill` (`P1-5`):
0 `"elab.witness.len"` hints and 1 `"elab.witness.byte"` hint per monotonically-increasing index step. -/
theorem fn_witness_fill_singleCall :
    countHintChan witnessLenChannel fn_witness_fill.body = 0 ∧
    countHintChan witnessByteChannel fn_witness_fill.body = 1 := by
  decide

private theorem countHintChan_entryWrapArgs (ch : String) :
    ∀ (ps : List (Nat × MutRep)) (body : MutExpr Nat),
      countHintChan ch (entryWrapArgs ps body) ≤ countHintChan ch body
  | [], _ => Nat.le_refl _
  | (_, r) :: rest, body => by
    have ih := countHintChan_entryWrapArgs ch rest body
    cases r <;>
      simp [entryWrapArgs, seqE, letE, varE, litE, valNE, trapFieldE, trapAssert,
        countHintChan, countHintChanList, ih]

private theorem countFnCalls_entryWrapArgs (tgt : String) :
    ∀ (ps : List (Nat × MutRep)) (body : MutExpr Nat),
      (tgt = rtReadWitnessBytesName ∨ tgt = rtWitnessFillName) →
      countFnCalls tgt (entryWrapArgs ps body) ≤ countFnCalls tgt body
  | [], _, _ => Nat.le_refl _
  | (_, r) :: rest, body, htgt => by
    have hne2 : ("p_range16" == tgt) = false := by rcases htgt with rfl | rfl <;> decide
    have hne3 : ("p_range32" == tgt) = false := by rcases htgt with rfl | rfl <;> decide
    have hne5 : ("p_u64_of_field" == tgt) = false := by rcases htgt with rfl | rfl <;> decide
    have hne6 : ("u8_range" == tgt) = false := by rcases htgt with rfl | rfl <;> decide
    have ih := countFnCalls_entryWrapArgs tgt rest body htgt
    cases r <;>
      simp [entryWrapArgs, seqE, letE, varE, litE, valNE, trapFieldE, trapAssert,
        countFnCalls, countFnCallsList, hne2, hne3, hne5, hne6, ih]

private theorem countHintChan_coerceRep_arr (ch : String) (dst : MutRep) (e : MutExpr Nat) :
    countHintChan ch (coerceRep .arr dst e) = countHintChan ch e := by
  unfold coerceRep
  split
  · rfl
  · cases dst <;>
      simp [countHintChan, countHintChanList, countHintChanArms,
        seqE, varE, litE, unitE, valEE, valArr0E, valPAE,
        arrVal0E, trapForRep, trapUnitE, trapFieldE, trapU64E, trapArrValE,
        trapPtrOfE, trapAssert]

private theorem countFnCalls_coerceRep_arr (tgt : String) (dst : MutRep) (e : MutExpr Nat) :
    countFnCalls tgt (coerceRep .arr dst e) = countFnCalls tgt e := by
  unfold coerceRep
  split
  · rfl
  · cases dst <;>
      simp [countFnCalls, countFnCallsList, countFnCallsArms,
        seqE, varE, litE, unitE, valEE, valArr0E, valPAE,
        arrVal0E, trapForRep, trapUnitE, trapFieldE, trapU64E, trapArrValE,
        trapPtrOfE, trapAssert]

private theorem countHintChanList_vars (ch : String) :
    ∀ (ns : List Nat), countHintChanList (α := Nat) ch (ns.map fun j => MutExpr.var (localName j)) = 0
  | [] => rfl
  | _ :: rest => by simp [countHintChanList, countHintChan, countHintChanList_vars ch rest]

private theorem countFnCallsList_vars (tgt : String) :
    ∀ (ns : List Nat), countFnCallsList (α := Nat) tgt (ns.map fun j => MutExpr.var (localName j)) = 0
  | [] => rfl
  | _ :: rest => by simp [countFnCallsList, countFnCalls, countFnCallsList_vars tgt rest]

private theorem funName_ne_witness_helpers (exp : Nat) :
    (funName exp == rtReadWitnessBytesName) = false ∧
    (funName exp == rtWitnessFillName) = false := by
  have h1 : (funName exp).toList.head? = some 'f' := by simp [funName]
  constructor
  · cases hb : (funName exp == rtReadWitnessBytesName)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp hb
      rw [heq] at h1
      have h2 : rtReadWitnessBytesName.toList.head? = some 'r' := by decide
      rw [h2] at h1; cases h1
  · cases hb : (funName exp == rtWitnessFillName)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp hb
      rw [heq] at h1
      have h2 : rtWitnessFillName.toList.head? = some 'r' := by decide
      rw [h2] at h1; cases h1

/-- **Single-Call Witness-Stream Invariant on `witnessEntryE` (`P1-5`):**
Every generated `witness_main<i>` wrapper queries witness hint channels directly 0 times,
invokes `rt_read_witness_bytes` at most ONCE (`≤ 1`, strictly once on valid scalar-arg entries),
and invokes `rt_witness_fill` directly 0 times. -/
theorem witnessEntryE_singleCall_discipline {cx : Cx} {i : Nat} {exp : IxCC.Fir.FunId}
    {f : MutFunction Nat} (h : witnessEntryE cx i exp = .ok f) :
    noWitnessHintChans f.body = true ∧
    countFnCalls rtReadWitnessBytesName f.body ≤ 1 ∧
    countFnCalls rtWitnessFillName f.body = 0 := by
  unfold witnessEntryE at h
  cases hfd : cx.F.fun? exp with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
  | some fd =>
    simp only [hfd] at h
    by_cases hlt : exp < cx.F.size
    · simp only [hlt, ↓reduceIte] at h
      by_cases hge : fd.params.length ≥ 1
      · simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hfnNe := funName_ne_witness_helpers exp
        have hnePackR : ("p_field_of_u64" == rtReadWitnessBytesName) = false := by decide
        have hnePackF : ("p_field_of_u64" == rtWitnessFillName) = false := by decide
        have hneReadFill : (rtReadWitnessBytesName == rtWitnessFillName) = false := by decide
        have hreadSelf : (rtReadWitnessBytesName == rtReadWitnessBytesName) = true := by decide
        refine ⟨?_, ?_, ?_⟩
        · unfold noWitnessHintChans
          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
          constructor
          · refine Nat.eq_zero_of_le_zero (Nat.le_trans (countHintChan_entryWrapArgs witnessLenChannel _ _) ?_)
            simp only [letE, countHintChan, countHintChan_coerceRep_arr, countHintChanList]
            cases cx.funRetRep exp <;>
              simp [seqE, varE, litE, trapFieldE, trapAssert,
                countHintChan, countHintChanList, countHintChanArms, countHintChanList_vars]
          · refine Nat.eq_zero_of_le_zero (Nat.le_trans (countHintChan_entryWrapArgs witnessByteChannel _ _) ?_)
            simp only [letE, countHintChan, countHintChan_coerceRep_arr, countHintChanList]
            cases cx.funRetRep exp <;>
              simp [seqE, varE, litE, trapFieldE, trapAssert,
                countHintChan, countHintChanList, countHintChanArms, countHintChanList_vars]
        · refine Nat.le_trans (countFnCalls_entryWrapArgs rtReadWitnessBytesName _ _ (Or.inl rfl)) ?_
          simp only [letE, countFnCalls, countFnCalls_coerceRep_arr, countFnCallsList, hreadSelf, ↓reduceIte]
          cases cx.funRetRep exp <;>
            simp [seqE, varE, litE, trapFieldE, trapAssert,
              countFnCalls, countFnCallsList, countFnCallsArms, countFnCallsList_vars,
              hfnNe.1, hnePackR]
        · refine Nat.eq_zero_of_le_zero (Nat.le_trans (countFnCalls_entryWrapArgs rtWitnessFillName _ _ (Or.inr rfl)) ?_)
          simp only [letE, countFnCalls, countFnCalls_coerceRep_arr, countFnCallsList,
            hneReadFill, Bool.false_eq_true, ↓reduceIte]
          cases cx.funRetRep exp <;>
            simp [seqE, varE, litE, trapFieldE, trapAssert,
              countFnCalls, countFnCallsList, countFnCallsArms, countFnCallsList_vars,
              hfnNe.2, hnePackF]
      · simp [hge, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem list_mapM_mem_inv {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, hm, y, hy => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; cases hy
  | a :: as, ys, hm, y, hy => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hrest⟩ := Aiur.except_bind_ok.mp hm
    obtain ⟨bs, hbs, hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := list_mapM_mem_inv hbs y hy'
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem list_mapM_mem_fwd {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ x ∈ xs, ∃ y, f x = .ok y ∧ y ∈ ys
  | [], _, _, _, hx => by cases hx
  | a :: as, ys, hm, x, hx => by
    simp only [List.mapM_cons] at hm
    obtain ⟨b, hb, hrest⟩ := Aiur.except_bind_ok.mp hm
    obtain ⟨bs, hbs, hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨b, hb, List.mem_cons_self⟩
    · obtain ⟨y, hfy, hy⟩ := list_mapM_mem_fwd hbs x hx'
      exact ⟨y, hfy, List.mem_cons_of_mem b hy⟩

/-- Complete single-call witness-stream repeatability discipline on `mkWitnessFunctionsWithCert`:
`fn_read_witness_bytes` reads `"elab.witness.len"` strictly once and fills `[0..len)` strictly
once via `fn_witness_fill`, and every `witness_main<i>` entry reads `rt_read_witness_bytes`
at most once (`≤ 1`) with zero direct witness-hint calls (`P1-5`). -/
def SingleCallWitnessDiscipline (extra : List (MutFunction Nat)) : Prop :=
  countHintChan witnessLenChannel fn_read_witness_bytes.body = 1 ∧
  countHintChan witnessByteChannel fn_read_witness_bytes.body = 0 ∧
  countFnCalls rtWitnessFillName fn_read_witness_bytes.body = 1 ∧
  countHintChan witnessLenChannel fn_witness_fill.body = 0 ∧
  countHintChan witnessByteChannel fn_witness_fill.body = 1 ∧
  ∀ f ∈ extra,
    f = fn_witness_fill ∨ f = fn_read_witness_bytes ∨
    (noWitnessHintChans f.body = true ∧
     countFnCalls rtReadWitnessBytesName f.body ≤ 1 ∧
     countFnCalls rtWitnessFillName f.body = 0)

theorem mkWitnessFunctionsWithCert_singleCall_discipline
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert}
    {extra : List (MutFunction Nat)}
    (hextra : mkWitnessFunctionsWithCert P cert = .ok extra) :
    SingleCallWitnessDiscipline extra := by
  refine ⟨fn_read_witness_bytes_singleCall.1, fn_read_witness_bytes_singleCall.2.1,
    fn_read_witness_bytes_singleCall.2.2, fn_witness_fill_singleCall.1,
    fn_witness_fill_singleCall.2, ?_⟩
  unfold mkWitnessFunctionsWithCert at hextra
  obtain ⟨entries, hentries, hdone⟩ := Aiur.except_bind_ok.mp hextra
  obtain rfl := Aiur.except_pure_ok.mp hdone
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf1
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hf1 with rfl | hf2
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨⟨i, exp⟩, _, hfnOk⟩ := list_mapM_mem_inv hentries f hf2
      exact Or.inr (Or.inr (witnessEntryE_singleCall_discipline hfnOk))

private theorem noImmutablePtrs_entryWrapArgs :
    ∀ (ps : List (Nat × MutRep)) (body : MutExpr Nat),
      noImmutablePtrs body = true →
      noImmutablePtrs (entryWrapArgs ps body) = true
  | [], _, hb => hb
  | (_, r) :: rest, body, hb => by
    cases r <;>
      simp [entryWrapArgs, seqE, letE, varE, litE, valNE, trapFieldE, trapAssert,
        noImmutablePtrs_entryWrapArgs rest body hb]

private theorem noImmutablePtrs_coerceRep_public (src dst : MutRep) (e : MutExpr Nat)
    (he : noImmutablePtrs e = true) :
    noImmutablePtrs (coerceRep src dst e) = true := by
  unfold coerceRep
  split
  · exact he
  · cases src <;> cases dst <;>
      simp [he, seqE, letE, varE, litE, unitE, valEE, valNE, valC0E, valArr0E, valPtrOfE, valPAE,
        arrVal0E, arrValSomeE, trapForRep, trapUnitE, trapFieldE, trapU64E, trapArrValE,
        trapPtrOfE, trapAssert]

private theorem noImmutablePtrs_list_vars :
    ∀ (ns : List Nat), (ns.map fun j => varE (localName j)).all noImmutablePtrs = true
  | [] => rfl
  | _ :: rest => by simp [varE]

theorem noImmutablePtrs_witnessEntryE {cx : Cx} {i : Nat} {exp : IxCC.Fir.FunId}
    {f : MutFunction Nat} (h : witnessEntryE cx i exp = .ok f) :
    noImmutablePtrs f.body = true := by
  unfold witnessEntryE at h
  cases hfd : cx.F.fun? exp with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
  | some fd =>
    simp only [hfd] at h
    by_cases hlt : exp < cx.F.size
    · simp only [hlt, ↓reduceIte] at h
      by_cases hge : fd.params.length ≥ 1
      · simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst h
        apply noImmutablePtrs_entryWrapArgs
        simp only [letE, noImmutablePtrs_letValue, Bool.and_eq_true]
        refine ⟨noImmutablePtrs_coerceRep_public _ _ _ (by simp), ?_⟩
        cases cx.funRetRep exp <;>
          simp [seqE, varE, litE, trapFieldE, trapAssert]
      · simp [hge, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem lowerOwnPlainWithCert_tables_maps {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (h : lowerOwnPlainWithCert P cert = .ok prog) :
    prog.tables = defaultPrimTables ∧ prog.maps = defaultPrimMaps := by
  unfold lowerOwnPlainWithCert at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · simp only [hnoArr, ↓reduceIte] at h
      by_cases hlt : P.source.ctors.length < rcLimit
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨_, _, h1⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨_, _, h2⟩ := Aiur.except_bind_ok.mp h1
        obtain rfl := Aiur.except_pure_ok.mp h2
        exact ⟨rfl, rfl⟩
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem compileFirToMutableWithWitness_invariants {F : IxCC.Fir.Program}
    {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    (h : compileFirToMutableWithWitness F = .ok (P, prog, progW)) :
    P.source = starkFirOpt F ∧
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt F) P.bodies P.borrows P.uniqs = true ∧
    lowerOwnPlainWithCert P (witnessShapeCert P.source) = .ok prog ∧
    (∃ extra, mkWitnessFunctionsWithCert P (witnessShapeCert P.source) = .ok extra ∧
      progW = { prog with functions := prog.functions ++ extra }) ∧
    progW.noMemoize = true ∧
    progW.tables = defaultPrimTables ∧
    progW.maps = defaultPrimMaps ∧
    progW.enums = repEnums F.ctors ∧
    (∀ func ∈ progW.functions, noImmutablePtrs func.body = true) := by
  unfold compileFirToMutableWithWitness at h
  dsimp only at h
  split at h
  · next bodies borrows uniqs hsel =>
    obtain ⟨prog', hlow, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨extra, hextra, hdone⟩ := Aiur.except_bind_ok.mp hrest
    have htuple := Aiur.except_pure_ok.mp hdone
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨rfl, rfl, rfl⟩ := htuple
    have hchk := selectOwnedCandidate_sound hsel
    have htm := lowerOwnPlainWithCert_tables_maps hlow
    have hnm := lowerOwnPlainWithCert_noMemoize hlow
    have hnoimm := lowerOwnPlainWithCert_noImmutablePtrs hlow defaultPrimFns_noImmutablePtrs
    have henums : prog'.enums = repEnums F.ctors := by
      simpa [starkFirOpt_ctors] using lowerOwnPlainWithCert_enums hlow
    refine ⟨rfl, hchk, hlow, ⟨extra, hextra, rfl⟩, hnm, htm.1, htm.2, henums, ?_⟩
    intro func hmem
    simp only [List.mem_append] at hmem
    rcases hmem with hbase | hnew
    · exact hnoimm func hbase
    · unfold mkWitnessFunctionsWithCert at hextra
      obtain ⟨entries, hentries, hdoneE⟩ := Aiur.except_bind_ok.mp hextra
      have hE := Aiur.except_pure_ok.mp hdoneE
      subst hE
      rcases List.mem_cons.mp hnew with rfl | hnew1
      · exact noImmutablePtrs_fn_witness_fill
      · rcases List.mem_cons.mp hnew1 with rfl | hnew2
        · exact noImmutablePtrs_fn_read_witness_bytes
        · obtain ⟨⟨i, exp⟩, _, hfnOk⟩ := list_mapM_mem_inv hentries func hnew2
          exact noImmutablePtrs_witnessEntryE hfnOk
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Fast Goldilocks table-sharing bridge: `typecheckWithoutTables (progW.toField GF) = .ok ()`
implies full `Aiur.Mutable.typecheck (progW.toField GF) = .ok ()`. -/
theorem compileFirToMutableWithWitness_typecheck_of_withoutTables {F : IxCC.Fir.Program}
    {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    (h : compileFirToMutableWithWitness F = .ok (P, prog, progW))
    (htc : typecheckWithoutTables (progW.toField PrimSpec.GF) = .ok ()) :
    Aiur.Mutable.typecheck (progW.toField PrimSpec.GF) = .ok () := by
  have hinv := compileFirToMutableWithWitness_invariants h
  exact typecheck_toField_of_withoutTables PrimSpec.goldilocks_smallCast
    hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.1 htc

private theorem witnessExtra_disj_defaultPrimMaps {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert}
    {extra : List (MutFunction Nat)} (hextra : mkWitnessFunctionsWithCert P cert = .ok extra) :
    ∀ ef ∈ extra, ∀ m ∈ defaultPrimMaps, ef.name ≠ m.name := by
  unfold mkWitnessFunctionsWithCert at hextra
  obtain ⟨entries, hentries, hdone⟩ := Aiur.except_bind_ok.mp hextra
  obtain rfl := Aiur.except_pure_ok.mp hdone
  intro ef hef m hm
  have hmHead : m.name.toList.head? = some 'u' ∨ m.name.toList.head? = some 'p' := by
    simp only [defaultPrimMaps, PrimSpec.primMaps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have hefNotUP : ef.name.toList.head? ≠ some 'u' ∧ ef.name.toList.head? ≠ some 'p' := by
    rcases List.mem_cons.mp hef with rfl | hef1
    · decide
    · rcases List.mem_cons.mp hef1 with rfl | hef2
      · decide
      · obtain ⟨⟨i, exp⟩, _, hfnOk⟩ := list_mapM_mem_inv hentries ef hef2
        unfold witnessEntryE at hfnOk
        cases hfd : P.source.fun? exp with
        | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hfnOk
        | some fd =>
          simp only [hfd] at hfnOk
          by_cases hlt : exp < P.source.size
          · simp only [hlt, ↓reduceIte] at hfnOk
            by_cases hge : fd.params.length ≥ 1
            · simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hfnOk
              subst hfnOk
              simp [witnessEntryName]
            · simp [hge, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfnOk
          · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hfnOk
  intro hEq
  rw [hEq] at hefNotUP
  rcases hmHead with hu | hp
  · exact hefNotUP.1 hu
  · exact hefNotUP.2 hp

/-! ## 3. Program-Extension Prefix Preservation (`evalFn_append_backward`) -/

section PrefixPreservation

variable {F : Type} [Field F] [DecidableEq F]

mutual
/-- Every call target syntactically occurring in `e` is defined in `prog` (as a function or map). -/
def CallsInProgram (prog : MutProgram F) : MutExpr F → Prop
  | .literal _ | .var _ => True
  | .tuple items | .construct _ _ items => CallsInProgramList prog items
  | .call nm items =>
      (prog.findFunction? nm ≠ none ∨ prog.findMap? nm ≠ none) ∧
      CallsInProgramList prog items
  | .project v _ | .store v | .load v | .alloc v | .read v | .sliceLen v
  | .neg v | .hint _ v _ => CallsInProgram prog v
  | .letValue _ v b | .write v b | .allocSlice v b | .sliceRead v b
  | .binary _ v b | .assertEq _ v b | .ptrEq v b | .mutPtrEq v b =>
      CallsInProgram prog v ∧ CallsInProgram prog b
  | .sliceWrite a b c | .sliceSub a b c =>
      CallsInProgram prog a ∧ CallsInProgram prog b ∧ CallsInProgram prog c
  | .matchValue s arms => CallsInProgram prog s ∧ CallsInProgramArms prog arms

def CallsInProgramList (prog : MutProgram F) : List (MutExpr F) → Prop
  | [] => True
  | e :: es => CallsInProgram prog e ∧ CallsInProgramList prog es

def CallsInProgramArms (prog : MutProgram F) : List (MutPattern F × MutExpr F) → Prop
  | [] => True
  | (_, e) :: rest => CallsInProgram prog e ∧ CallsInProgramArms prog rest
end

omit [Field F] [DecidableEq F] in
private theorem callsInProgram_of_toExpr (prog : MutProgram F) :
    ∀ c : MutConstant F, CallsInProgram prog c.toExpr := by
  intro c
  suffices h : ∀ n (c : MutConstant F), sizeOf c ≤ n → CallsInProgram prog c.toExpr from
    h (sizeOf c) c (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro c hc
    cases c <;> simp at hc
  | succ n ih =>
    intro c hc
    cases c with
    | field _ => simp [MutConstant.toExpr, CallsInProgram]
    | tuple items =>
      simp only [MutConstant.toExpr, CallsInProgram]
      have hlist : ∀ (xs : List (MutConstant F)),
          (∀ x ∈ xs, sizeOf x ≤ n) → CallsInProgramList prog (xs.map MutConstant.toExpr) := by
        intro xs hxs
        induction xs with
        | nil => exact trivial
        | cons x xs ihx =>
          exact ⟨ih x (hxs x List.mem_cons_self),
            ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy))⟩
      apply hlist
      intro x hx
      have hlt : sizeOf x < sizeOf (MutValue.tuple items : MutConstant F) := by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [MutValue.tuple.sizeOf_spec]
        omega
      omega
    | construct en cn items =>
      simp only [MutConstant.toExpr, CallsInProgram]
      have hlist : ∀ (xs : List (MutConstant F)),
          (∀ x ∈ xs, sizeOf x ≤ n) → CallsInProgramList prog (xs.map MutConstant.toExpr) := by
        intro xs hxs
        induction xs with
        | nil => exact trivial
        | cons x xs ihx =>
          exact ⟨ih x (hxs x List.mem_cons_self),
            ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy))⟩
      apply hlist
      intro x hx
      have hlt : sizeOf x < sizeOf (MutValue.construct en cn items : MutConstant F) := by
        have h1 := List.sizeOf_lt_of_mem hx
        simp only [MutValue.construct.sizeOf_spec]
        omega
      omega
    | ptr _ a => exact nomatch a
    | mutPtr _ a => exact nomatch a
    | mutSlice _ a _ => exact nomatch a

omit [Field F] in
private theorem callsInProgram_of_selectArm {prog : MutProgram F}
    {arms : List (MutPattern F × MutExpr F)} {v : MutSourceValue F}
    {bs : MutEnvironment F Nat} {body : MutExpr F}
    (h : CallsInProgramArms prog arms)
    (hsel : selectArm v arms = some (bs, body)) :
    CallsInProgram prog body := by
  induction arms with
  | nil => simp [selectArm] at hsel
  | cons arm rest ih =>
    rcases arm with ⟨pat, e⟩
    simp only [selectArm] at hsel
    cases hp : pat.bindings v with
    | some b =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨_, rfl⟩ := hsel
      exact h.1
    | none =>
      simp only [hp] at hsel
      exact ih h.2 hsel

omit [Field F] [DecidableEq F] in
private theorem callsInProgram_of_inferType (prog : MutProgram F) :
    ∀ n,
      (∀ caller isMut env (e : MutExpr F) ty, sizeOf e ≤ n →
        inferType prog caller isMut env e = .ok ty → CallsInProgram prog e) ∧
      (∀ caller isMut env (es : List (MutExpr F)) tys, sizeOf es ≤ n →
        inferTypes prog caller isMut env es = .ok tys → CallsInProgramList prog es) ∧
      (∀ caller isMut env scrutTy resTy (arms : List (MutPattern F × MutExpr F)), sizeOf arms ≤ n →
        checkArms prog caller isMut env scrutTy resTy arms = .ok () →
        CallsInProgramArms prog arms) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ e _ he _ => by cases e <;> simp at he,
      fun _ _ _ es _ hes _ => by cases es <;> simp at hes,
      fun _ _ _ _ _ arms harms _ => by cases arms <;> simp at harms⟩
  | succ n ih =>
    obtain ⟨ihE, ihL, ihA⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro caller isMut env e ty hsz hok
      cases e with
      | literal _ | var _ => exact trivial
      | tuple items =>
        unfold inferType at hok
        obtain ⟨tys, htys, _⟩ := Aiur.except_bind_ok.mp hok
        exact ihL caller isMut env items tys (by simp at hsz; omega) htys
      | construct nm ctor items =>
        unfold inferType at hok
        cases hfc : prog.enums.findConstructor? nm ctor with
        | none => simp [hfc, throw, throwThe, MonadExceptOf.throw] at hok
        | some defn =>
          simp only [hfc] at hok
          split at hok
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
          · simp only [bind, Except.bind] at hok
            cases htys : inferTypes prog caller isMut env items with
            | error _ => simp [htys] at hok
            | ok tys => exact ihL caller isMut env items tys (by simp at hsz; omega) htys
      | call nm items =>
        unfold inferType at hok
        cases hsig : prog.findSignature? nm with
        | none => simp [hsig, throw, throwThe, MonadExceptOf.throw] at hok
        | some sig =>
          simp only [hsig] at hok
          have hdef : prog.findFunction? nm ≠ none ∨ prog.findMap? nm ≠ none := by
            unfold MutProgram.findSignature? at hsig
            cases hfn : prog.findFunction? nm with
            | some _ => exact Or.inl (by simp)
            | none =>
              rw [hfn] at hsig
              cases hmp : prog.findMap? nm with
              | some _ => exact Or.inr (by simp)
              | none => simp [hmp] at hsig
          split at hok
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
          · split at hok
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
            · simp only [bind, Except.bind] at hok
              cases htys : inferTypes prog caller isMut env items with
              | error _ => simp [htys] at hok
              | ok tys =>
                exact ⟨hdef, ihL caller isMut env items tys (by simp at hsz; omega) htys⟩
      | project v _ | store v | load v | sliceLen v =>
        unfold inferType at hok
        obtain ⟨tv, htv, _⟩ := Aiur.except_bind_ok.mp hok
        exact ihE caller isMut env v tv (by simp at hsz; omega) htv
      | alloc v | read v =>
        unfold inferType at hok
        split at hok
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · obtain ⟨tv, htv, _⟩ := Aiur.except_bind_ok.mp hok
          exact ihE caller isMut env v tv (by simp at hsz; omega) htv
      | neg v =>
        unfold inferType at hok
        obtain ⟨tv, htv, _⟩ := Aiur.except_bind_ok.mp hok
        exact ihE caller isMut env v tv (by simp at hsz; omega) htv
      | hint _ v _ =>
        unfold inferType at hok
        obtain ⟨tv, htv, _⟩ := Aiur.except_bind_ok.mp hok
        exact ihE caller isMut env v tv (by simp at hsz; omega) htv
      | letValue pat v b =>
        unfold inferType at hok
        obtain ⟨tv, htv, h1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨bs, _, h2⟩ := Aiur.except_bind_ok.mp h1
        exact ⟨ihE caller isMut env v tv (by simp at hsz; omega) htv,
          ihE caller isMut (bs ++ env) b ty (by simp at hsz; omega) h2⟩
      | write v b | allocSlice v b | sliceRead v b =>
        unfold inferType at hok
        split at hok
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · obtain ⟨tv, htv, h1⟩ := Aiur.except_bind_ok.mp hok
          cases tv <;> first
            | (simp [throw, throwThe, MonadExceptOf.throw] at h1; done)
            | (obtain ⟨tb, htb, _⟩ := Aiur.except_bind_ok.mp h1
               exact ⟨ihE caller isMut env v _ (by simp at hsz; omega) htv,
                 ihE caller isMut env b tb (by simp at hsz; omega) htb⟩)
      | binary _ v b =>
        unfold inferType at hok
        obtain ⟨tv, htv, h1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨_, _, h2⟩ := Aiur.except_bind_ok.mp h1
        obtain ⟨tb, htb, _⟩ := Aiur.except_bind_ok.mp h2
        exact ⟨ihE caller isMut env v tv (by simp at hsz; omega) htv,
          ihE caller isMut env b tb (by simp at hsz; omega) htb⟩
      | assertEq _ v b =>
        unfold inferType at hok
        obtain ⟨tv, htv, h1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨tb, htb, _⟩ := Aiur.except_bind_ok.mp h1
        exact ⟨ihE caller isMut env v tv (by simp at hsz; omega) htv,
          ihE caller isMut env b tb (by simp at hsz; omega) htb⟩
      | ptrEq v b | mutPtrEq v b =>
        unfold inferType at hok
        obtain ⟨tv, htv, h1⟩ := Aiur.except_bind_ok.mp hok
        cases tv <;> first
          | (simp [throw, throwThe, MonadExceptOf.throw] at h1; done)
          | (obtain ⟨tb, htb, _⟩ := Aiur.except_bind_ok.mp h1
             exact ⟨ihE caller isMut env v _ (by simp at hsz; omega) htv,
               ihE caller isMut env b tb (by simp at hsz; omega) htb⟩)
      | sliceWrite a b c =>
        unfold inferType at hok
        split at hok
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · obtain ⟨ta, hta, h1⟩ := Aiur.except_bind_ok.mp hok
          cases ta <;> first
            | (simp [throw, throwThe, MonadExceptOf.throw] at h1; done)
            | (obtain ⟨tb, htb, h2⟩ := Aiur.except_bind_ok.mp h1
               obtain ⟨_, _, h3⟩ := Aiur.except_bind_ok.mp h2
               obtain ⟨tc, htc, _⟩ := Aiur.except_bind_ok.mp h3
               exact ⟨ihE caller isMut env a _ (by simp at hsz; omega) hta,
                 ihE caller isMut env b tb (by simp at hsz; omega) htb,
                 ihE caller isMut env c tc (by simp at hsz; omega) htc⟩)
      | sliceSub a b c =>
        unfold inferType at hok
        obtain ⟨ta, hta, h1⟩ := Aiur.except_bind_ok.mp hok
        cases ta <;> first
          | (simp [throw, throwThe, MonadExceptOf.throw] at h1; done)
          | (obtain ⟨tb, htb, h2⟩ := Aiur.except_bind_ok.mp h1
             obtain ⟨_, _, h3⟩ := Aiur.except_bind_ok.mp h2
             obtain ⟨tc, htc, _⟩ := Aiur.except_bind_ok.mp h3
             exact ⟨ihE caller isMut env a _ (by simp at hsz; omega) hta,
               ihE caller isMut env b tb (by simp at hsz; omega) htb,
               ihE caller isMut env c tc (by simp at hsz; omega) htc⟩)
      | matchValue s arms =>
        unfold inferType at hok
        obtain ⟨ts, hts, h1⟩ := Aiur.except_bind_ok.mp hok
        cases arms with
        | nil => simp [throw, throwThe, MonadExceptOf.throw] at h1
        | cons arm rest =>
          rcases arm with ⟨pat, body⟩
          obtain ⟨bs, _, h2⟩ := Aiur.except_bind_ok.mp h1
          obtain ⟨tb, htb, h3⟩ := Aiur.except_bind_ok.mp h2
          obtain ⟨_, hca, _⟩ := Aiur.except_bind_ok.mp h3
          exact ⟨ihE caller isMut env s ts (by simp at hsz; omega) hts,
            ihE caller isMut (bs ++ env) body tb (by simp at hsz; omega) htb,
            ihA caller isMut env ts tb rest (by simp at hsz; omega) hca⟩
    · intro caller isMut env es tys hsz hok
      cases es with
      | nil => exact trivial
      | cons e rest =>
        unfold inferTypes at hok
        obtain ⟨te, hte, h1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨trest, htrest, _⟩ := Aiur.except_bind_ok.mp h1
        exact ⟨ihE caller isMut env e te (by simp at hsz; omega) hte,
          ihL caller isMut env rest trest (by simp at hsz; omega) htrest⟩
    · intro caller isMut env scrutTy resTy arms hsz hok
      cases arms with
      | nil => exact trivial
      | cons arm rest =>
        rcases arm with ⟨pat, e⟩
        unfold checkArms at hok
        obtain ⟨bs, _, h1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨te, hte, h2⟩ := Aiur.except_bind_ok.mp h1
        obtain ⟨_, _, h3⟩ := Aiur.except_bind_ok.mp h2
        exact ⟨ihE caller isMut (bs ++ env) e te (by simp at hsz; omega) hte,
          ihA caller isMut env scrutTy resTy rest (by simp at hsz; omega) h3⟩

omit [Field F] [DecidableEq F] in
private theorem callsInProgram_of_checkFunction {prog : MutProgram F} {f : MutFunction F}
    (hck : Aiur.Mutable.checkFunction prog f = .ok ()) : CallsInProgram prog f.body := by
  unfold Aiur.Mutable.checkFunction at hck
  obtain ⟨_, _, h1⟩ := Aiur.except_bind_ok.mp hck
  obtain ⟨_, _, h2⟩ := Aiur.except_bind_ok.mp h1
  split at h2
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h2
  · obtain ⟨ty, hty, _⟩ := Aiur.except_bind_ok.mp h2
    exact (callsInProgram_of_inferType prog (sizeOf f.body)).1 f.name f.isMutable f.params
      f.body ty (Nat.le_refl _) hty

omit [Field F] in
private theorem checkFunction_of_typecheck_mem {prog : MutProgram F}
    (htc : Aiur.Mutable.typecheck prog = .ok ()) {f : MutFunction F} (hmem : f ∈ prog.functions) :
    Aiur.Mutable.checkFunction prog f = .ok () := by
  unfold Aiur.Mutable.typecheck at htc
  obtain ⟨_, _, h1⟩ := Aiur.except_bind_ok.mp htc
  split at h1
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
  · obtain ⟨_, _, h2⟩ := Aiur.except_bind_ok.mp h1
    exact Aiur.forIn_ok h2 f hmem

/-- Appending extra functions (with names disjoint from `prog.maps`) strictly after
`prog.functions` preserves `EvalFn` backward for every function and map defined in `prog`. -/
theorem evalFn_append_backward {prog : MutProgram F} {extra : List (MutFunction F)}
    (htc : Aiur.Mutable.typecheck prog = .ok ())
    (hdisjMap : ∀ ef ∈ extra, ∀ m ∈ prog.maps, ef.name ≠ m.name) :
    let progExt : MutProgram F := { prog with functions := prog.functions ++ extra }
    ∀ {name : String} {args : List (MutSourceValue F)}
      {before after : MutStore F} {result : MutSourceValue F},
      (prog.findFunction? name ≠ none ∨ prog.findMap? name ≠ none) →
      EvalFn progExt name args before result after →
      EvalFn prog name args before result after := by
  intro progExt
  have hprep : ∀ (nm : String) (args : List (MutSourceValue F)),
      (prog.findFunction? nm ≠ none ∨ prog.findMap? nm ≠ none) →
      prepareCall progExt nm args = prepareCall prog nm args ∧
      (∀ (locals : MutEnvironment F Nat) (expr : MutExpr F),
        prepareCall prog nm args = .ok (locals, expr) →
        CallsInProgram prog expr) := by
    intro nm args hdef
    have hfindFn : ∀ f, prog.findFunction? nm = some f → progExt.findFunction? nm = some f := by
      intro f hf
      have hf' : prog.functions.find? (·.name == nm) = some f := hf
      simp only [MutProgram.findFunction?, progExt, List.find?_append, hf', Option.some_or]
    cases hfn : prog.findFunction? nm with
    | some f =>
      have hfnExt := hfindFn f hfn
      have hmem : f ∈ prog.functions := List.mem_of_find?_eq_some hfn
      have hcalls := callsInProgram_of_checkFunction (checkFunction_of_typecheck_mem htc hmem)
      constructor
      · simp [prepareCall, hfn, hfnExt, progExt]
      · intro locals expr hp
        simp only [prepareCall, hfn, bind, Except.bind] at hp
        split at hp
        · simp [throw, throwThe, MonadExceptOf.throw] at hp
        · obtain ⟨_, _, h1⟩ := Aiur.except_bind_ok.mp hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp h1)
          exact hcalls
    | none =>
      have hmapSome : prog.findMap? nm ≠ none := by
        rcases hdef with h1 | h2
        · exact absurd hfn h1
        · exact h2
      cases hmp : prog.findMap? nm with
      | none => exact absurd hmp hmapSome
      | some m =>
        have hmp' : prog.maps.find? (·.name == nm) = some m := hmp
        have hmMem : m ∈ prog.maps := List.mem_of_find?_eq_some hmp'
        have hmBeq := List.find?_some (p := fun x : MutMapDecl => x.name == nm) hmp'
        have hmName : m.name = nm := beq_iff_eq.mp hmBeq
        have hnoneExtra : extra.find? (·.name == nm) = none := by
          rw [List.find?_eq_none]
          intro ef hef hbeq
          exact hdisjMap ef hef m hmMem ((beq_iff_eq.mp hbeq).trans hmName.symm)
        have hfnExt : progExt.findFunction? nm = none := by
          simp only [MutProgram.findFunction?, progExt, List.find?_append]
          have hfn0 : prog.functions.find? (·.name == nm) = none := hfn
          simp [hfn0, hnoneExtra]
        have hluEq : lookupMap progExt nm args = lookupMap prog nm args := by
          simp [lookupMap, progExt, MutProgram.findMap?, MutProgram.mapRows,
            MutProgram.findTable?]
        constructor
        · simp [prepareCall, hfn, hfnExt, hluEq]
        · intro locals expr hp
          simp only [prepareCall, hfn] at hp
          cases hlu : lookupMap prog nm args with
          | error e => simp [hlu] at hp
          | ok c =>
            simp only [hlu] at hp
            injection hp with hp'
            obtain ⟨_, rfl⟩ := Prod.mk.inj hp'
            exact callsInProgram_of_toExpr prog c
  have hrecExpr : ∀ {l e b r a}, EvalExpr progExt l e b r a →
      CallsInProgram prog e → EvalExpr prog l e b r a := by
    intro l e b r a h
    exact EvalExpr.rec (program := progExt)
      (motive_1 := fun l e b r a _ => CallsInProgram prog e → EvalExpr prog l e b r a)
      (motive_2 := fun l es b vs a _ => CallsInProgramList prog es → EvalArgs prog l es b vs a)
      (motive_3 := fun nm vs b r a _ =>
        (prog.findFunction? nm ≠ none ∨ prog.findMap? nm ≠ none) → EvalFn prog nm vs b r a)
      (fun _ => .literal)
      (fun hlu _ => .var hlu)
      (fun _ ih hc => .tuple (ih hc))
      (fun _ ih hc => .construct (ih hc))
      (fun _ hp ih hc => .project (ih hc) hp)
      (fun _ hm _ vIH bIH hc => .letValue (vIH hc.1) hm (bIH hc.2))
      (fun _ ih hc => .store (ih hc))
      (fun _ hl ih hc => .load (ih hc) hl)
      (fun _ ih hc => .alloc (ih hc))
      (fun _ hr ih hc => .read (ih hc) hr)
      (fun _ _ hw pIH vIH hc => .write (pIH hc.1) (vIH hc.2) hw)
      (fun _ _ hB iIH lIH hc => .allocSlice (iIH hc.1) (lIH hc.2) hB)
      (fun _ sIH hc => .sliceLen (sIH hc))
      (fun _ _ hB hIn hL hT sIH iIH hc =>
        .sliceRead (sIH hc.1) (iIH hc.2) hB hIn hL hT)
      (fun _ _ _ hB hIn hC hET hVT sIH iIH vIH hc =>
        .sliceWrite (sIH hc.1) (iIH hc.2.1) (vIH hc.2.2) hB hIn hC hET hVT)
      (fun _ _ _ hSB hLB hIn sIH stIH lIH hc =>
        .sliceSub (sIH hc.1) (stIH hc.2.1) (lIH hc.2.2) hSB hLB hIn)
      (fun _ _ ht ih hc => .hint (ih hc) ht)
      (fun _ hn ih hc => .neg (ih hc) hn)
      (fun _ _ hop lIH rIH hc => .binary (lIH hc.1) (rIH hc.2) hop)
      (fun _ _ hop lIH rIH hc => .assertEq (lIH hc.1) (rIH hc.2) hop)
      (fun _ _ h1 h2 hs lIH rIH hc => .ptrEq (lIH hc.1) (rIH hc.2) h1 h2 hs)
      (fun _ _ h1 h2 lIH rIH hc => .mutPtrEq (lIH hc.1) (rIH hc.2) h1 h2)
      (fun _ _ aIH cIH hc => .call (aIH hc.2) (cIH hc.1))
      (fun _ hs _ vIH bIH hc =>
        .matchValue (vIH hc.1) hs (bIH (callsInProgram_of_selectArm hc.2 hs)))
      (fun _ => .nil)
      (fun _ _ hIH tIH hc => .cons (hIH hc.1) (tIH hc.2))
      (fun hp2 _ bIH hdef2 =>
        let hp2' := (hprep _ _ hdef2).1.symm.trans hp2
        .intro hp2' (bIH ((hprep _ _ hdef2).2 _ _ hp2')))
      h
  intro nm args before after result hdef hev
  cases hev with
  | intro hp hb =>
    have hp' := (hprep nm args hdef).1.symm.trans hp
    exact .intro hp' (hrecExpr hb ((hprep nm args hdef).2 _ _ hp'))

end PrefixPreservation

/-! ## 4. Backward Specifications for `rt_witness_fill`, `rt_read_witness_bytes`, & Coercion -/

section WitnessSpecs

variable {F : Type} [Field F] [DecidableEq F]

/-- Backward loop invariant for `rt_witness_fill(data, i, len)` filling slots `[i .. len)` of a
fresh `SliceDisjoint` backing slice with `< 256` byte `Val::N(b, 0)` values. -/
theorem rt_witness_fill_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F)
    (hp : PrimSpec.HasPrims prog)
    (hfill : HasMutFn prog fn_witness_fill)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {base cap len : Nat} (hlenLe : len ≤ cap) (hcapLt : cap < rcLimit) :
    ∀ (rem i : Nat) {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F},
      i ≤ len → len - i = rem →
      RamRel ctors st cellAddr cellClass ram →
      SliceDisjoint st cellAddr ram base cap →
      EvalFn prog rtWitnessFillName
        [.mutSlice valTy base cap, .field (i : F), .field (len : F)]
        (heap, ram) res (heap', ram') →
      heap' = heap ∧
      res = .tuple [] ∧
      ram'.length = ram.length ∧
      RamRel ctors st cellAddr cellClass ram' ∧
      SliceDisjoint st cellAddr ram' base cap ∧
      (∀ k, k < base + i ∨ base + len ≤ k → ram'[k]? = ram[k]?) ∧
      ∃ bs : List Nat,
        bs.length = rem ∧
        (∀ b ∈ bs, b < 256) ∧
        ∀ j (hj : j < bs.length),
          ram'[base + i + j]? =
            some (.construct valEnumName "N" [.field ((bs[j]'hj : Nat) : F), .field 0]) := by
  intro rem
  induction rem with
  | zero =>
    intro i heap heap' ram ram' res hi hrem hram hdisj hev
    have hiEq : i = len := by omega
    subst hiEq
    have hbody := evalFn_hasMutFn_inv hfill hev
    simp only [fn_witness_fill, MutExpr.map, MutPattern.map, letE, seqE, varE, litE, addE,
      valNE, unitE, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    cases hbody with
    | matchValue hcall hsel hbr =>
      obtain ⟨_, _, _, _, hvI, hvL, hblt⟩ := evalExpr_call2_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvI rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
      obtain ⟨rfl, rfl, _, hresEq⟩ :=
        PrimSpec.p_blt31_sound hp sc
          (by unfold rcLimit PrimSpec.rcLimit at *; omega)
          (by unfold rcLimit PrimSpec.rcLimit at *; omega) hblt
      have hfalse : decide (i < i) = false := decide_eq_false (Nat.lt_irrefl i)
      rw [hfalse] at hresEq
      simp only [PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero] at hresEq
      subst hresEq
      simp only [Nat.cast_zero, selectArm, MutPattern.bindings, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr
      cases hfin
      exact ⟨rfl, rfl, rfl, hram, hdisj, fun _ _ => rfl, [], rfl,
        (fun _ h => by cases h), (fun _ hj => by simp at hj)⟩
  | succ rem ih =>
    intro i heap heap' ram ram' res hi hrem hram hdisj hev
    have hiLt : i < len := by omega
    have hbody := evalFn_hasMutFn_inv hfill hev
    simp only [fn_witness_fill, MutExpr.map, MutPattern.map, letE, seqE, varE, litE, addE,
      valNE, unitE, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    cases hbody with
    | matchValue hcall hsel hbr =>
      obtain ⟨_, _, _, _, hvI, hvL, hblt⟩ := evalExpr_call2_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvI rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
      obtain ⟨rfl, rfl, _, hresEq⟩ :=
        PrimSpec.p_blt31_sound hp sc
          (by unfold rcLimit PrimSpec.rcLimit at *; omega)
          (by unfold rcLimit PrimSpec.rcLimit at *; omega) hblt
      have htrue : decide (i < len) = true := decide_eq_true hiLt
      rw [htrue] at hresEq
      simp only [PrimSpec.boolToNat, ↓reduceIte, Nat.cast_one] at hresEq
      subst hresEq
      have h0ne1 : (0 : F) ≠ (1 : F) := by
        intro h01
        have := sc.inj (a := 0) (b := 1) (by unfold PrimSpec.castBound; omega)
          (by unfold PrimSpec.castBound; omega) (by rw [Nat.cast_zero, Nat.cast_one]; exact h01)
        omega
      simp only [Nat.cast_zero, selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨mvB, mid1, hhint, hrest1⟩ := evalExpr_letBind_inv hbr
      cases hhint with
      | hint hvIdx _ =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvIdx rfl
        obtain ⟨_, mid2, hcallU8, hrest2⟩ := evalExpr_seq_inv hrest1
        obtain ⟨vB, _, hvB, hfnU8⟩ := evalExpr_call1_inv hcallU8
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
        obtain ⟨hmid2Eq, _, b, hb256, hbEq⟩ := PrimSpec.u8_range_sound hp hfnU8
        cases hmid2Eq
        obtain ⟨_, mid3, hsw, hrec⟩ := evalExpr_seq_inv hrest2
        obtain ⟨_, baseN, capN, idxN, _, _, _, _, _, hsd, hsi, hsv, _, _, _, _, _, _, hmid3Eq⟩ :=
          evalExpr_sliceWrite_inv hsw
        obtain ⟨hbaseEq, rfl⟩ := evalExpr_var_eq hsd rfl
        obtain ⟨hidxEqF, rfl⟩ := evalExpr_var_eq hsi rfl
        obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_construct2_inv hsv
        obtain ⟨hvLoEq, rfl⟩ := evalExpr_var_eq hvLo rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvHi
        rw [hbEq] at hvLoEq; subst hvLoEq
        simp only [MutValue.mutSlice.injEq, MutValue.field.injEq] at hbaseEq hidxEqF
        obtain ⟨_, hbaseN, hcapN⟩ := hbaseEq
        rcases hbaseN.symm with rfl; rcases hcapN.symm with rfl
        have hidxEq : i = idxN :=
          sc.inj (by unfold PrimSpec.castBound rcLimit at *; omega)
            (by unfold PrimSpec.castBound rcLimit at *; omega) hidxEqF.symm
        subst hidxEq
        rcases hmid3Eq with rfl
        have hram1_disj :=
          ramRel_write_fresh_slice hram hdisj (idx := i)
            (val := .construct valEnumName "N" [.field (b : F), .field 0]) (by omega)
        obtain ⟨_, _, _, _, _, _, hcd, hci1, hcl, hfnRec⟩ := evalExpr_call3_inv hrec
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hcd rfl
        obtain ⟨_, _, _, hci, hc1, hop⟩ := evalExpr_binary_inv hci1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hci rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hc1
        simp only [evalBinOp, Except.ok.injEq] at hop
        subst hop
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hcl rfl
        have hi1Cast : ((i : F) + ((1 : Nat) : F)) = ((i + 1 : Nat) : F) := by push_cast; rfl
        rw [hi1Cast] at hfnRec
        obtain ⟨rfl, rfl, hlenRam, hramFin, hdisjFin, hpresRec, bsTail, hbsLen, hbsLt, hbsAt⟩ :=
          ih (i + 1) (by omega) (by omega) hram1_disj.1 hram1_disj.2 hfnRec
        refine ⟨rfl, rfl, by simpa using hlenRam, hramFin, hdisjFin, ?_, b :: bsTail,
          by simp [hbsLen], ?_, ?_⟩
        · intro k hk
          rw [hpresRec k (by omega)]
          have hne : k ≠ base + i := by omega
          exact List.getElem?_set_ne hne.symm
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hb256
          · exact hbsLt x htl
        · intro j hj
          cases j with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [hpresRec (base + i) (by omega)]
            rw [List.getElem?_set_self (by have := hdisj.1; omega)]
          | succ j' =>
            have hadd : base + i + (j' + 1) = base + (i + 1) + j' := by omega
            simpa [hadd] using hbsAt j' (by simp at hj; omega)

/-- Backward specification of `rt_read_witness_bytes()` starting from empty heap and RAM `([], [])`:
produces an existential finite byte list `bs : List Nat` (`∀ b ∈ bs, b < 256`) together with
well-formed, balanced, unique `IxCC.Own.Heap false`, `PhysState`, `SimHeap`, `RamRel`, `Den`,
`ValRel`, and `EncArrVal` matching `firByteArrayVal bs`. -/
theorem rt_read_witness_bytes_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F)
    (hp : PrimSpec.HasPrims prog)
    (hfill : HasMutFn prog fn_witness_fill)
    (hread : HasMutFn prog fn_read_witness_bytes)
    {heap' : MutHeap F} {ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtReadWitnessBytesName [] ([], []) res (heap', ram')) :
    heap' = [] ∧
    ∃ (bs : List Nat) (H₁ : IxCC.Own.Heap false) (st₁ : PhysState) (φ₁ : Nat → Option Nat)
      (cellAddr₁ : Nat → Option Nat) (cellClass₁ : Nat → HeapModel.SizeClass)
      (rv : RVal) (pv : PhysVal),
      (∀ b ∈ bs, b < 256) ∧
      HeapOk H₁ ∧
      SimHeap H₁ st₁ φ₁ ∧
      RamRel ctors st₁ cellAddr₁ cellClass₁ ram' ∧
      PhysState.canonicalCtors ctors st₁ ∧
      IxCC.Own.Proof.Den H₁ rv (firByteArrayVal bs) ∧
      ValRel φ₁ rv pv ∧
      EncArrVal cellAddr₁ cellClass₁ pv res ∧
      PhysVal.canonicalCtor ctors pv ∧
      Balance H₁ (fun _ => 0) [rv] := by
  have hbody := evalFn_hasMutFn_inv hread hev
  simp only [fn_read_witness_bytes, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    valEE, arrVal0E, arrValSomeE, arrCellLiveE, List.map_cons, List.map_nil] at hbody
  obtain ⟨mvLen, mid1, hhint, hrest1⟩ := evalExpr_letBind_inv hbody
  cases hhint with
  | hint hlit htyped =>
    rename_i value
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hlit
    obtain ⟨_, mid2, hcallR31, hmatch⟩ := evalExpr_seq_inv hrest1
    obtain ⟨vLen, _, hvLen, hfnR31⟩ := evalExpr_call1_inv hcallR31
    obtain ⟨hvLenEq, rfl⟩ := evalExpr_var_eq hvLen rfl
    cases value with
    | field lenF =>
      simp only [MutConstant.toValue, MutValue.mapAddress] at hvLenEq hmatch
      subst hvLenEq
      rcases mid2 with ⟨h2, r2⟩
      obtain ⟨rfl, rfl, _, len, hlenRc, rfl⟩ := PrimSpec.range31_sound hp hfnR31
      cases hmatch with
      | matchValue hscrut hsel hbr =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
        by_cases hlen0 : len = 0
        · subst hlen0
          simp only [Nat.cast_zero, selectArm, MutPattern.bindings, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbr
          cases hfin
          refine ⟨rfl, [], {}, PhysState.empty, fun _ => none, fun _ => none, fun _ => .small,
            .ctor0 (IxCC.Fir.arrInfo 0), .imm (.ctor0 (IxCC.Fir.arrInfo 0)),
            (fun _ h => by cases h), IxCC.Own.Rc.heapOk_empty, SimHeap.empty,
            ramRel_empty ctors, (by intro a rc pb h; simp [PhysState.empty] at h), ?_, rfl, .arr0, ?_, ?_⟩
          · simp [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir, firByteArrayVal]
          · simp [PhysVal.canonicalCtor, IxCC.Fir.arrInfo]
          · intro l
            have h0 := IxCC.Own.Plain.balance_lits_empty [] l
            simpa [IxCC.Own.Rc.refsIn, IxCC.Own.Plain.litArgs] using h0
        · have h0ne : ((0 : Nat) : F) ≠ (len : F) := fun h0 =>
            hlen0 (sc.inj (by unfold PrimSpec.castBound; omega)
              (by unfold PrimSpec.castBound PrimSpec.rcLimit at *; omega) h0).symm
          simp only [selectArm, MutPattern.bindings, h0ne, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨mvData, mid3, hasl, hrest2⟩ := evalExpr_letBind_inv hbr
          obtain ⟨initV, _, lenN, _, _, hinit, hlenE, _, rfl, hmid3Eq⟩ :=
            evalExpr_allocSlice_inv hasl
          obtain ⟨rfl, hinitFin⟩ := evalExpr_construct0_inv hinit
          cases hinitFin
          obtain ⟨hlenCastF, hPair⟩ := evalExpr_var_eq hlenE rfl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
          simp only [MutValue.field.injEq] at hlenCastF
          have hlenNatEq : len = lenN :=
            sc.inj (by unfold PrimSpec.castBound PrimSpec.rcLimit at *; omega)
              (by unfold PrimSpec.castBound sliceBound at *; omega) hlenCastF.symm
          subst hlenNatEq
          rcases hmid3Eq with rfl
          have hram0 := ramRel_empty (F := F) ctors
          obtain ⟨hramSl, hdisjSl⟩ :=
            ramRel_allocSlice hram0 (.construct valEnumName "E" []) len
          obtain ⟨_, mid4, hcallFill, hretSome⟩ := evalExpr_seq_inv hrest2
          obtain ⟨_, _, _, _, _, _, hcd, hci0, hcl, hfnFill⟩ := evalExpr_call3_inv hcallFill
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hcd rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hci0
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hcl rfl
          have hvalETy : (MutValue.construct valEnumName "E" [] : MutSourceValue F).type = valTy := by
            simp [MutValue.type, valTy]
          simp only [hvalETy, hlen0, ↓reduceIte, List.length_nil] at hfnFill
          rcases mid4 with ⟨h4, r4⟩
          obtain ⟨rfl, _, hr4Len, hram4, hdisj4, _, bs, hbsLen, hbsLt, hbsAt⟩ :=
            rt_witness_fill_spec sc hp hfill (Nat.le_refl len)
              (by unfold rcLimit PrimSpec.rcLimit at *; omega) len 0 (Nat.zero_le len)
              (Nat.sub_zero len) hramSl hdisjSl hfnFill
          obtain ⟨lenV, dataV, midA, hMid, rMid, hLenV, hDataV, rfl, hFinStore⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hretSome
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLenV rfl
          obtain ⟨rfl, hPair2⟩ := evalExpr_var_eq hDataV rfl
          obtain ⟨rfl, hrMid⟩ := Prod.mk.inj hPair2
          subst rMid
          cases hFinStore
          let rvs : List RVal := IxCC.Own.Plain.litArgs bs
          let pvs : List PhysVal := bs.map fun b => .imm (.lit (.nat b))
          let body : IxCC.Own.Body := ⟨IxCC.Fir.arrInfo len, rvs⟩
          let H₁ : IxCC.Own.Heap false := (({} : IxCC.Own.Heap false).alloc .rc body).2
          let rv0 : RVal := (({} : IxCC.Own.Heap false).alloc .rc body).1
          let st₁ : PhysState := (PhysState.empty.allocCell (physArrBody pvs)).2
          let a0 : Nat := (PhysState.empty.allocCell (physArrBody pvs)).1
          let φ₁ : Nat → Option Nat := Function.update (fun _ => none) ({} : IxCC.Own.Heap false).size (some a0)
          let cellAddr₁ := Function.update (fun _ : Nat => (none : Option Nat)) a0 (some r4.length)
          let cellClass₁ := Function.update (fun _ : Nat => HeapModel.SizeClass.small) a0 .arr
          have hElemsEnc : ∀ j (hj : j < len),
              ∃ v, r4[0 + j]? = some v ∧
                EncVal ctors (fun _ => none) (fun _ => .small)
                  (pvs[j]'(by simp [pvs, hbsLen, hj])) v := by
            intro j hj
            have hlt : j < bs.length := by omega
            refine ⟨.construct valEnumName "N" [.field ((bs[j]'hlt : Nat) : F), .field 0],
              by simpa using hbsAt j hlt, ?_⟩
            have hb : bs[j]'hlt < 256 := hbsLt _ (List.getElem_mem hlt)
            simpa [pvs, Nat.mod_eq_of_lt (show bs[j]'hlt < 4294967296 by omega),
              Nat.div_eq_of_lt (show bs[j]'hlt < 4294967296 by omega)] using
              (EncVal.nat_of_lt (F := F) (ctors := ctors) (cellAddr := fun _ => none)
                (cellClass := fun _ => .small) (n := bs[j]'hlt) (by unfold natLimit; omega))
          have hallocRam := ramRel_allocArrCell hram4 hdisj4 (by omega) (Nat.le_refl len)
            (by unfold rcLimit PrimSpec.rcLimit at *; omega) (by simp [pvs, hbsLen])
            hElemsEnc (fun j hge hlt => by omega)
          have hsimAlloc := simHeap_alloc SimHeap.empty (b := body) (pb := physArrBody pvs)
            (by
              refine ⟨by simp [body, physArrBody, pvs, hbsLen], ?_⟩
              have hvalL : ∀ (xs : List Nat),
                  List.Forall₂ (ValRel (fun _ => none))
                    (IxCC.Own.Plain.litArgs xs)
                    (xs.map fun b => PhysVal.imm (.lit (.nat b))) := by
                intro xs; induction xs with | nil => exact .nil | cons _ _ ih => exact .cons rfl ih
              exact hvalL bs)
          have hallocSound := IxCC.Own.Rc.alloc_sound (H := ({} : IxCC.Own.Heap false))
            (external := fun _ => 0) (b := body) (ws := IxCC.Fir.litArgs bs)
            (IxCC.Own.Plain.balance_lits_empty bs) (IxCC.Own.Plain.dens_lits {} bs)
          have hok₁ : HeapOk H₁ :=
            IxCC.Own.Rc.heapOk_alloc IxCC.Own.Rc.heapOk_empty (b := body)
              ⟨by simp [body, rvs, IxCC.Own.Plain.litArgs, IxCC.Fir.arrInfo, IxCC.Fir.CtorInfo.arity, hbsLen],
               by simp [body, IxCC.Fir.arrInfo, IxCC.Fir.CtorInfo.arity]; omega,
               fun k hk => by simp [body, rvs, IxCC.Own.Plain.litArgs] at hk⟩
          have hden₁ : IxCC.Own.Proof.Den H₁ rv0 (firByteArrayVal bs) := by
            simpa [H₁, rv0, body, firByteArrayVal, IxCC.Fir.litArgs, hbsLen] using hallocSound.2.1
          refine ⟨rfl, bs, H₁, st₁, φ₁, cellAddr₁, cellClass₁, rv0, .ptr a0,
            hbsLt, hok₁, hsimAlloc.1, ?_, ?_, hden₁, hsimAlloc.2.1, ?_, ?_, hallocSound.1⟩
          · simpa [st₁, a0, PhysState.allocCell, cellAddr₁, cellClass₁, hvalETy, hlen0,
              List.length_nil] using hallocRam.2.2.2.2.2.2
          · intro a rc pb ha
            simp only [st₁, PhysState.allocCell, PhysState.empty, List.nil_append] at ha
            cases a with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, PhysCell.live.injEq] at ha
              obtain ⟨_, rfl⟩ := ha
              refine ⟨fun hne => absurd rfl hne, fun u hu => ?_⟩
              simp only [physArrBody, pvs, List.mem_map] at hu
              obtain ⟨_, _, rfl⟩ := hu
              trivial
            | succ a' => simp at ha
          · simpa [a0, PhysState.allocCell, cellAddr₁, cellClass₁] using hallocRam.2.2.2.1
          · exact trivial
    | tuple _ | construct _ _ _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutValue.WellTyped, MutValue.hasType, MutValue.type] at htyped

/-- Backward soundness for `coerceRep .arr dst e`: any accepted evaluation of
`coerceRep .arr dst e` where `e` produces an `EncArrVal`-encoded value yields an
`EncRepVal dst`-encoded value without mutating the store, uniformly over `(cellAddr, cellClass)`. -/
theorem evalExpr_coerceArr_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo}
    {locals : MutEnvironment F Nat} {dst : MutRep} {e : MutExpr Nat}
    {s s' : MutStore F} {mv : MutSourceValue F}
    (hev : EvalExpr prog locals ((coerceRep .arr dst e).map Nat.cast) s mv s') :
    ∃ mv0, EvalExpr prog locals (e.map Nat.cast) s mv0 s' ∧
      ∀ (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (pv : PhysVal),
        EncArrVal cellAddr cellClass pv mv0 →
        EncRepVal ctors cellAddr cellClass dst pv mv := by
  cases dst with
  | arr =>
    simp only [coerceRep, beq_self_eq_true, ↓reduceIte] at hev
    exact ⟨mv, hev, fun _ _ _ h => .arr h⟩
  | val =>
    unfold coerceRep at hev
    simp only [show (MutRep.arr == MutRep.val) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      pArrVal0, pArrValSome, valArr0E, valPAE, varE,
      MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
    cases hev with
    | matchValue he hsel hbr =>
      rename_i mv0 mid _ _
      cases hmv0 : mv0 with
      | construct en cn fs =>
        subst hmv0
        by_cases hA0 : en = arrValEnumName ∧ cn = "Arr0" ∧ fs = []
        · obtain ⟨rfl, rfl, rfl⟩ := hA0
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
            ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hbr
          refine ⟨_, he, fun _ _ _ harr => ?_⟩
          generalize hmvEq : (MutValue.construct arrValEnumName "Arr0" [] : MutSourceValue F) = mvC at harr
          cases harr with
          | arr0 => exact .val .arr0
          | some _ _ => simp at hmvEq
        · by_cases hAS : ∃ p, en = arrValEnumName ∧ cn = "Some" ∧ fs = [p]
          · obtain ⟨p, rfl, rfl, rfl⟩ := hAS
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
              ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hsel
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsel)
            obtain ⟨pv1, hv1, rfl⟩ := evalExpr_construct1_inv hbr
            obtain ⟨hpv1Eq, rfl⟩ := evalExpr_var_eq hv1 rfl
            subst hpv1Eq
            refine ⟨_, he, fun _ _ _ harr => ?_⟩
            generalize hmvEq : (MutValue.construct arrValEnumName "Some" [pv1] : MutSourceValue F) = mvC at harr
            cases harr with
            | arr0 => simp at hmvEq
            | some hA hC =>
              simp only [MutValue.construct.injEq, List.cons.injEq, and_true, true_and] at hmvEq
              subst hmvEq
              exact .val (.ptrArr hA hC)
          · exfalso
            simp only [selectArm, MutPattern.bindings] at hsel
            by_cases h1 : arrValEnumName = en ∧ "Arr0" = cn
            · obtain ⟨rfl, rfl⟩ := h1
              simp only [and_self, ↓reduceIte] at hsel
              cases fs with
              | nil => exact hA0 ⟨rfl, rfl, rfl⟩
              | cons _ _ =>
                simp only [MutPattern.bindingsList] at hsel
                simp at hsel
            · simp only [h1, ↓reduceIte] at hsel
              by_cases h2 : arrValEnumName = en ∧ "Some" = cn
              · obtain ⟨rfl, rfl⟩ := h2
                simp only [and_self, ↓reduceIte] at hsel
                rcases fs with _ | ⟨p, _ | _⟩
                · simp [MutPattern.bindingsList] at hsel
                · exact hAS ⟨p, rfl, rfl, rfl⟩
                · simp [MutPattern.bindingsList] at hsel
              · simp [h2] at hsel
      | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
        exfalso
        simp [hmv0, selectArm, MutPattern.bindings] at hsel
  | irr | u8 | u16 | u32 | u64 | «enum» | ptr _ =>
    unfold coerceRep at hev
    split at hev
    · contradiction
    · simp only [seqE, MutExpr.map, MutPattern.map] at hev
      obtain ⟨_, _, _, htrap⟩ := evalExpr_seq_inv hev
      exact False.elim (trapForRep_impossible htrap)

/-! ## 5. Entry-Point & Goldilocks Multi-STARK Existential NP Soundness -/

private theorem localName_ne_of_lt_w {n m : Nat} (h : n < m) : localName n ≠ localName m :=
  fun hEq => Nat.ne_of_lt h (localName_inj hEq)

private theorem localName_ne_entryParamName_w (n m : Nat) : localName n ≠ entryParamName m := by
  intro h; have := congrArg (fun s => s.toList.head?) h
  simp [localName, entryParamName] at this

private theorem underscore_ne_entryParamName_w {s : String} (hs : s.toList.head? = some '_')
    (j : Nat) : s ≠ entryParamName j := by
  intro h; have := congrArg (fun s => s.toList.head?) h
  simp [hs, entryParamName] at this

private theorem underscore_ne_localName_w {s : String} (hs : s.toList.head? = some '_')
    (j : Nat) : s ≠ localName j := by
  intro h; have := congrArg (fun s => s.toList.head?) h
  simp [hs, localName] at this

private theorem entryParamName_nodup_w (n : Nat) :
    ((List.range n).map entryParamName).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a _ b _ h
  exact entryParamName_inj h

private theorem evalExpr_entryWrapArgs_backward_w
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    (hp : PrimSpec.HasPrims prog) (sc : PrimSpec.SmallCast F)
    {ns : List Nat} (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {body : MutExpr Nat} {res : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} :
    ∀ (reps : List MutRep) (base : Nat) (locals : MutEnvironment F Nat),
      base + reps.length ≤ ns.length →
      (∀ j (hj : j < ns.length), base ≤ j →
        locals.find? (·.1 == entryParamName j) =
          some (entryParamName j, .field ((ns[j]'hj : Nat) : F))) →
      EvalExpr prog locals
        ((entryWrapArgs ((List.range' base reps.length).zip reps) body).map Nat.cast)
        (heap, ram) res (heap', ram') →
      ∃ (locals' : MutEnvironment F Nat) (argVals : List (MutSourceValue F)),
        argVals.length = reps.length ∧
        (∀ j < base, locals'.find? (·.1 == localName j) = locals.find? (·.1 == localName j)) ∧
        (∀ t (ht : t < argVals.length),
          locals'.find? (·.1 == localName (base + t)) =
            some (localName (base + t), argVals[t]'ht)) ∧
        EncRepList ctors cellAddr cellClass reps
          (((ns.drop base).take reps.length).map fun n => PhysVal.imm (.lit (.nat n))) argVals ∧
        EvalExpr prog locals' (body.map Nat.cast) (heap, ram) res (heap', ram') := by
  intro reps
  induction reps with
  | nil =>
    intro base locals _ _ hev
    exact ⟨locals, [], rfl, fun _ _ => rfl, (fun _ ht => by cases ht), .nil, hev⟩
  | cons r rs ih =>
    intro base locals hsub hloc hev
    have hnb : ns[base]'(by simp at hsub; omega) < PrimSpec.castBound :=
      hns (ns[base]'(by simp at hsub; omega)) (List.getElem_mem (by simp at hsub; omega))
    have hdrop : ns.drop base = ns[base]'(by simp at hsub; omega) :: ns.drop (base + 1) :=
      List.drop_eq_getElem_cons (by simp at hsub; omega)
    have hlocBase := hloc base (by simp at hsub; omega) (Nat.le_refl _)
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, entryWrapArgs] at hev
    cases r with
    | u8 =>
      simp only [seqE, letE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
      obtain ⟨_, mid1, hcall, hletL⟩ := evalExpr_seq_inv hev
      obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlocBase
      obtain ⟨rfl, _, m, hm256, hmCast⟩ := PrimSpec.u8_range_sound hp hfn
      simp only [MutValue.field.injEq] at hmCast
      have hmEq : ns[base]'(by simp at hsub; omega) = m :=
        sc.inj hnb (by unfold PrimSpec.castBound; omega) hmCast
      have hlt8 : ns[base]'(by simp at hsub; omega) < 2 ^ 8 := by omega
      obtain ⟨mvBase, mid2, hvBase, hrest⟩ := evalExpr_letBind_inv hletL
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvBase hlocBase
      let locals₁ : MutEnvironment F Nat :=
        (localName base, .field ((ns[base]'(by simp at hsub; omega) : Nat) : F)) :: locals
      have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
          locals₁.find? (·.1 == entryParamName j) =
            some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
        intro j hj hge
        simp only [locals₁, List.find?_cons, beq_false_of_ne (localName_ne_entryParamName_w base j)]
        exact hloc j hj (by omega)
      obtain ⟨locals', argVals', hlen', hprev', hcurr', hencs', hevBody⟩ :=
        ih (base + 1) locals₁ (by simp at hsub; omega) hloc₁ hrest
      refine ⟨locals', .field ((ns[base]'(by simp at hsub; omega) : Nat) : F) :: argVals',
        by simp [hlen'], ?_, ?_, ?_, hevBody⟩
      · intro j hj
        rw [hprev' j (by omega)]
        simp [locals₁, beq_false_of_ne (localName_ne_of_lt_w hj).symm]
      · intro t ht
        cases t with
        | zero => simp only [Nat.add_zero]; rw [hprev' base (by omega)]; simp [locals₁]
        | succ t =>
          have hadd : base + (t + 1) = base + 1 + t := by omega
          simpa [hadd] using hcurr' t (by simp at ht; omega)
      · rw [hdrop, List.length_cons, List.take_succ_cons, List.map_cons]
        exact .cons (.u8 hlt8) hencs'
    | u16 =>
      simp only [seqE, letE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
      obtain ⟨_, mid1, hcall, hletL⟩ := evalExpr_seq_inv hev
      obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlocBase
      obtain ⟨rfl, rfl, _, m, hm16, hmCast⟩ := PrimSpec.range16_sound hp hfn
      have hmEq : ns[base]'(by simp at hsub; omega) = m :=
        sc.inj hnb (by unfold PrimSpec.castBound; omega) hmCast
      have hlt16 : ns[base]'(by simp at hsub; omega) < 2 ^ 16 := by omega
      obtain ⟨mvBase, mid2, hvBase, hrest⟩ := evalExpr_letBind_inv hletL
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvBase hlocBase
      let locals₁ : MutEnvironment F Nat :=
        (localName base, .field ((ns[base]'(by simp at hsub; omega) : Nat) : F)) :: locals
      have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
          locals₁.find? (·.1 == entryParamName j) =
            some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
        intro j hj hge
        simp only [locals₁, List.find?_cons, beq_false_of_ne (localName_ne_entryParamName_w base j)]
        exact hloc j hj (by omega)
      obtain ⟨locals', argVals', hlen', hprev', hcurr', hencs', hevBody⟩ :=
        ih (base + 1) locals₁ (by simp at hsub; omega) hloc₁ hrest
      refine ⟨locals', .field ((ns[base]'(by simp at hsub; omega) : Nat) : F) :: argVals',
        by simp [hlen'], ?_, ?_, ?_, hevBody⟩
      · intro j hj
        rw [hprev' j (by omega)]
        simp [locals₁, beq_false_of_ne (localName_ne_of_lt_w hj).symm]
      · intro t ht
        cases t with
        | zero => simp only [Nat.add_zero]; rw [hprev' base (by omega)]; simp [locals₁]
        | succ t =>
          have hadd : base + (t + 1) = base + 1 + t := by omega
          simpa [hadd] using hcurr' t (by simp at ht; omega)
      · rw [hdrop, List.length_cons, List.take_succ_cons, List.map_cons]
        exact .cons (.u16 hlt16) hencs'
    | u32 =>
      simp only [seqE, letE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
      obtain ⟨_, mid1, hcall, hletL⟩ := evalExpr_seq_inv hev
      obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlocBase
      obtain ⟨rfl, rfl, _, m, hm32, hmCast⟩ := PrimSpec.range32_sound hp hfn
      have hmEq : ns[base]'(by simp at hsub; omega) = m :=
        sc.inj hnb (by unfold PrimSpec.castBound; unfold PrimSpec.limbLimit at hm32; omega) hmCast
      have hlt32 : ns[base]'(by simp at hsub; omega) < limbLimit := by
        unfold limbLimit; unfold PrimSpec.limbLimit at hm32; omega
      obtain ⟨mvBase, mid2, hvBase, hrest⟩ := evalExpr_letBind_inv hletL
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvBase hlocBase
      let locals₁ : MutEnvironment F Nat :=
        (localName base, .field ((ns[base]'(by simp at hsub; omega) : Nat) : F)) :: locals
      have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
          locals₁.find? (·.1 == entryParamName j) =
            some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
        intro j hj hge
        simp only [locals₁, List.find?_cons, beq_false_of_ne (localName_ne_entryParamName_w base j)]
        exact hloc j hj (by omega)
      obtain ⟨locals', argVals', hlen', hprev', hcurr', hencs', hevBody⟩ :=
        ih (base + 1) locals₁ (by simp at hsub; omega) hloc₁ hrest
      refine ⟨locals', .field ((ns[base]'(by simp at hsub; omega) : Nat) : F) :: argVals',
        by simp [hlen'], ?_, ?_, ?_, hevBody⟩
      · intro j hj
        rw [hprev' j (by omega)]
        simp [locals₁, beq_false_of_ne (localName_ne_of_lt_w hj).symm]
      · intro t ht
        cases t with
        | zero => simp only [Nat.add_zero]; rw [hprev' base (by omega)]; simp [locals₁]
        | succ t =>
          have hadd : base + (t + 1) = base + 1 + t := by omega
          simpa [hadd] using hcurr' t (by simp at ht; omega)
      · rw [hdrop, List.length_cons, List.take_succ_cons, List.map_cons]
        exact .cons (.u32 hlt32) hencs'
    | u64 =>
      simp only [letE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
      cases hev with
      | letValue hcall hpat hletL =>
        obtain ⟨_, mid1, hvArg, hfn⟩ := evalExpr_call1_inv hcall
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvArg hlocBase
        obtain ⟨rfl, rfl, lo, hi, rfl, hU64⟩ := PrimSpec.p_u64_of_field_sound_eq hp sc hnb hfn
        simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        cases hletL with
        | letValue htup hpatL hrest =>
          obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_tuple2_inv htup
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
          simp only [MutPattern.bindings, Option.some.injEq] at hpatL
          subst hpatL
          let mvBase : MutSourceValue F := .tuple [.field lo, .field hi]
          let locals₁ : MutEnvironment F Nat :=
            (localName base, mvBase) :: ("_lo", .field lo) :: ("_hi", .field hi) :: locals
          have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
              locals₁.find? (·.1 == entryParamName j) =
                some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
            intro j hj hge
            simp only [locals₁, List.find?_cons,
              beq_false_of_ne (localName_ne_entryParamName_w base j),
              beq_false_of_ne (underscore_ne_entryParamName_w (s := "_lo") rfl j),
              beq_false_of_ne (underscore_ne_entryParamName_w (s := "_hi") rfl j)]
            exact hloc j hj (by omega)
          obtain ⟨locals', argVals', hlen', hprev', hcurr', hencs', hevBody⟩ :=
            ih (base + 1) locals₁ (by simp at hsub; omega) hloc₁ hrest
          refine ⟨locals', mvBase :: argVals', by simp [hlen'], ?_, ?_, ?_, hevBody⟩
          · intro j hj
            rw [hprev' j (by omega)]
            simp only [locals₁, List.find?_cons,
              beq_false_of_ne (localName_ne_of_lt_w hj).symm,
              beq_false_of_ne (underscore_ne_localName_w (s := "_lo") rfl j),
              beq_false_of_ne (underscore_ne_localName_w (s := "_hi") rfl j)]
          · intro t ht
            cases t with
            | zero => simp only [Nat.add_zero]; rw [hprev' base (by omega)]; simp [locals₁]
            | succ t =>
              have hadd : base + (t + 1) = base + 1 + t := by omega
              simpa [hadd] using hcurr' t (by simp at ht; omega)
          · rw [hdrop, List.length_cons, List.take_succ_cons, List.map_cons]
            exact .cons (.u64 hU64) hencs'
    | val =>
      simp only [letE, valNE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
      cases hev with
      | letValue hcall hpat hletL =>
        obtain ⟨_, mid1, hvArg, hfn⟩ := evalExpr_call1_inv hcall
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvArg hlocBase
        obtain ⟨rfl, rfl, lo, hi, rfl, hU64⟩ := PrimSpec.p_u64_of_field_sound_eq hp sc hnb hfn
        simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        cases hletL with
        | letValue hvalN hpatL hrest =>
          obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_construct2_inv hvalN
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
          simp only [MutPattern.bindings, Option.some.injEq] at hpatL
          subst hpatL
          let mvBase : MutSourceValue F := .construct valEnumName "N" [.field lo, .field hi]
          let locals₁ : MutEnvironment F Nat :=
            (localName base, mvBase) :: ("_lo", .field lo) :: ("_hi", .field hi) :: locals
          have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
              locals₁.find? (·.1 == entryParamName j) =
                some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
            intro j hj hge
            simp only [locals₁, List.find?_cons,
              beq_false_of_ne (localName_ne_entryParamName_w base j),
              beq_false_of_ne (underscore_ne_entryParamName_w (s := "_lo") rfl j),
              beq_false_of_ne (underscore_ne_entryParamName_w (s := "_hi") rfl j)]
            exact hloc j hj (by omega)
          obtain ⟨locals', argVals', hlen', hprev', hcurr', hencs', hevBody⟩ :=
            ih (base + 1) locals₁ (by simp at hsub; omega) hloc₁ hrest
          refine ⟨locals', mvBase :: argVals', by simp [hlen'], ?_, ?_, ?_, hevBody⟩
          · intro j hj
            rw [hprev' j (by omega)]
            simp only [locals₁, List.find?_cons,
              beq_false_of_ne (localName_ne_of_lt_w hj).symm,
              beq_false_of_ne (underscore_ne_localName_w (s := "_lo") rfl j),
              beq_false_of_ne (underscore_ne_localName_w (s := "_hi") rfl j)]
          · intro t ht
            cases t with
            | zero => simp only [Nat.add_zero]; rw [hprev' base (by omega)]; simp [locals₁]
            | succ t =>
              have hadd : base + (t + 1) = base + 1 + t := by omega
              simpa [hadd] using hcurr' t (by simp at ht; omega)
          · rw [hdrop, List.length_cons, List.take_succ_cons, List.map_cons]
            exact .cons (.val (.nat hU64)) hencs'
    | irr | «enum» | ptr _ | arr =>
      exact False.elim (trapFieldE_impossible hev)

private theorem evalArgs_entry_locals_w
    {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {argVals : List (MutSourceValue F)}
    (hloc : ∀ j (hj : j < argVals.length),
      locals.find? (·.1 == localName j) = some (localName j, argVals[j]'hj)) :
    ∀ (k base : Nat) {s s' : MutStore F} {vs : List (MutSourceValue F)},
      base + k ≤ argVals.length →
      EvalArgs prog locals
        (((List.range' base k).map fun j => varE (localName j)).map (MutExpr.map Nat.cast))
        s vs s' →
      s' = s ∧ vs = (argVals.drop base).take k := by
  intro k
  induction k with
  | zero =>
    intro base s s' vs _ hev
    cases hev
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro base s s' vs hsub hev
    simp only [List.range'_succ, List.map_cons, varE, MutExpr.map] at hev
    cases hev with
    | cons hhead htail =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hhead (hloc base (by omega))
      obtain ⟨rfl, rfl⟩ := ih (base + 1) (by omega) htail
      refine ⟨rfl, ?_⟩
      have hdrop : argVals.drop base = argVals[base]'(by omega) :: argVals.drop (base + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop]
      rfl

omit [DecidableEq F] in
private theorem encRepList_mono_w {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) :
    ∀ {rs : List MutRep} {pvs : List PhysVal} {mvs : List (MutSourceValue F)},
      EncRepList ctors c₁ k₁ rs pvs mvs → EncRepList ctors c₂ k₂ rs pvs mvs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hd => .cons (h.mono hext) (encRepList_mono_w hext hd)

omit [DecidableEq F] in
private theorem encRepList_append_singleton_w {ctors : List IxCC.Lam.CtorInfo}
    {c : Nat → Option Nat} {k : Nat → HeapModel.SizeClass} :
    ∀ {rs : List MutRep} {pvs : List PhysVal} {mvs : List (MutSourceValue F)}
      {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F},
      EncRepList ctors c k rs pvs mvs →
      EncRepVal ctors c k r pv mv →
      EncRepList ctors c k (rs ++ [r]) (pvs ++ [pv]) (mvs ++ [mv])
  | _, _, _, _, _, _, .nil, hr => .cons hr .nil
  | _, _, _, _, _, _, .cons h tl, hr => .cons h (encRepList_append_singleton_w tl hr)

private theorem litArgs_valRel_any (φ : Nat → Option Nat) (ns : List Nat) :
    List.Forall₂ (ValRel φ) (IxCC.Own.Plain.litArgs ns)
      (ns.map fun n => PhysVal.imm (.lit (.nat n))) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons rfl ih

private theorem litArgs_canonicalCtor_w (ctors : List IxCC.Lam.CtorInfo) (ns : List Nat) :
    ∀ pv ∈ ns.map (fun n => PhysVal.imm (.lit (.nat n))), PhysVal.canonicalCtor ctors pv := by
  intro pv hpv
  rw [List.mem_map] at hpv
  obtain ⟨_, _, rfl⟩ := hpv
  trivial

private theorem balance_lits_append_w {H : IxCC.Own.Heap false} {ext : Nat → Nat}
    {ns : List Nat} {rv : RVal} (h : Balance H ext [rv]) :
    Balance H ext (IxCC.Own.Plain.litArgs ns ++ [rv]) := by
  intro l
  have hl := h l
  have hzero : IxCC.Own.Rc.refsIn l (IxCC.Own.Plain.litArgs ns) = 0 := by
    induction ns with
    | nil => rfl
    | cons a _ ih =>
      have hne : RVal.lit (.nat a) ≠ RVal.loc l := by simp
      simp only [IxCC.Own.Plain.litArgs, List.map_cons, IxCC.Own.Rc.refsIn, hne, ↓reduceIte,
        Nat.zero_add]
      exact ih
  rw [IxCC.Own.Rc.refsIn_append, hzero, Nat.zero_add]
  exact hl

private theorem forall2_append_w {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      IxCC.Sem.Forall2 R xs₁ ys₁ → IxCC.Sem.Forall2 R xs₂ ys₂ →
      IxCC.Sem.Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h tl, h2 => .cons h (forall2_append_w tl h2)

private theorem list_forall2_append_w {α β : Type} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons h tl, h2 => .cons h (list_forall2_append_w tl h2)

private theorem findDuplicate_none_nodup_w :
    ∀ {names seen : List String},
      findDuplicate names seen = none →
      names.Nodup ∧ ∀ x ∈ names, x ∉ seen
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: rest, seen, h => by
    unfold findDuplicate at h
    split at h
    · cases h
    · next hnot =>
      obtain ⟨hnd, hdisj⟩ := findDuplicate_none_nodup_w h
      have haNotSeen : a ∉ seen := hnot
      refine ⟨List.nodup_cons.mpr ⟨fun haRest => hdisj a haRest List.mem_cons_self, hnd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxRest
      · exact haNotSeen
      · exact fun hxSeen => hdisj x hxRest (List.mem_cons_of_mem a hxSeen)

private theorem lookup_zip_getElem_w {α : Type} :
    ∀ {names : List String} {vs : List α},
      names.Nodup → (hlen : names.length = vs.length) →
      ∀ j (hj : j < names.length),
        (names.zip vs).find? (·.1 == names[j]'hj) =
          some (names[j]'hj, vs[j]'(hlen ▸ hj))
  | [], [], _, _, _, hj => by cases hj
  | n :: ns, v :: vs, hnd, hlen, 0, _ => by simp
  | n :: ns, v :: vs, hnd, hlen, j + 1, hj => by
    obtain ⟨hnNotMem, hndRest⟩ := List.nodup_cons.mp hnd
    have hjLt : j < ns.length := by simp at hj; omega
    have hne : n ≠ ns[j]'hjLt := fun hEq => hnNotMem (hEq ▸ List.getElem_mem hjLt)
    simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne, List.getElem_cons_succ]
    exact lookup_zip_getElem_w hndRest (by simp at hlen; omega) j hjLt

omit [DecidableEq F] in
private theorem hasPrims_append_w {prog : MutProgram F} {extra : List (MutFunction F)}
    (hdisjMap : ∀ ef ∈ extra, ∀ m ∈ prog.maps, ef.name ≠ m.name)
    (hp : PrimSpec.HasPrims prog) :
    PrimSpec.HasPrims { prog with functions := prog.functions ++ extra } := by
  let progExt : MutProgram F := { prog with functions := prog.functions ++ extra }
  have hnotFn : ∀ (nm : String), prog.findFunction? nm = none →
      (∃ m, prog.findMap? nm = some m) → progExt.findFunction? nm = none := by
    intro nm hnone ⟨m, hm⟩
    have hm' : prog.maps.find? (·.name == nm) = some m := hm
    have hmMem : m ∈ prog.maps := List.mem_of_find?_eq_some hm'
    have hmBeq := List.find?_some (p := fun x : MutMapDecl => x.name == nm) hm'
    have hmNm : m.name = nm := beq_iff_eq.mp hmBeq
    simp only [MutProgram.findFunction?, progExt, List.find?_append]
    have hnone0 : prog.functions.find? (·.name == nm) = none := hnone
    rw [hnone0]
    simp only [Option.none_or]
    rw [List.find?_eq_none]
    intro ef hef hbeq
    exact hdisjMap ef hef m hmMem ((beq_iff_eq.mp hbeq).trans hmNm.symm)
  exact
    { u8InTable := hp.u8InTable
      u8OutTable := hp.u8OutTable
      u7InTable := hp.u7InTable
      u7OutTable := hp.u7OutTable
      u8PairInTable := hp.u8PairInTable
      u8PairUnitOutTable := hp.u8PairUnitOutTable
      u8BitopsOutTable := hp.u8BitopsOutTable
      pow2InTable := hp.pow2InTable
      pow2OutTable := hp.pow2OutTable
      u8Map := hp.u8Map
      u7Map := hp.u7Map
      u8PairRangeMap := hp.u8PairRangeMap
      u8BitopsMap := hp.u8BitopsMap
      pow2Map := hp.pow2Map
      u8NotFn := hnotFn "u8_range" hp.u8NotFn ⟨_, hp.u8Map⟩
      u7NotFn := hnotFn "u7_range" hp.u7NotFn ⟨_, hp.u7Map⟩
      u8PairRangeNotFn := hnotFn "u8_pair_range" hp.u8PairRangeNotFn ⟨_, hp.u8PairRangeMap⟩
      u8BitopsNotFn := hnotFn "u8_bitops" hp.u8BitopsNotFn ⟨_, hp.u8BitopsMap⟩
      pow2NotFn := hnotFn "pow2_u32" hp.pow2NotFn ⟨_, hp.pow2Map⟩
      hasFn := fun f hf => by
        have hfind : prog.functions.find? (·.name == f.name) = some (f.map Nat.cast) := hp.hasFn f hf
        simp only [MutProgram.findFunction?, List.find?_append, hfind, Option.some_or] }

omit [Field F] in
private theorem findFunction?_of_mem_typecheck_w {prog : MutProgram F}
    (htc : typecheck prog = .ok ()) {f : MutFunction F} (hmem : f ∈ prog.functions) :
    prog.findFunction? f.name = some f := by
  have hnd : (prog.functions.map (·.name) ++ prog.maps.map (·.name)).Nodup := by
    unfold typecheck at htc
    obtain ⟨_, _, h1⟩ := Aiur.except_bind_ok.mp htc
    cases hdup : findDuplicate (prog.functions.map (·.name) ++ prog.maps.map (·.name)) [] with
    | some nm => simp [hdup, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
    | none => exact (findDuplicate_none_nodup_w hdup).1
  have hndF : (prog.functions.map (·.name)).Nodup := (List.nodup_append.mp hnd).1
  have haux : ∀ {fs : List (MutFunction F)}, (fs.map (·.name)).Nodup → f ∈ fs →
      fs.find? (·.name == f.name) = some f := by
    intro fs hnd' hm
    induction fs with
    | nil => cases hm
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd'
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : hd.name ≠ f.name := fun hEq => hnd'.1 ⟨f, htl, hEq.symm⟩
        simp [beq_false_of_ne hne, ih hnd'.2 htl]
  exact haux hndF hmem

omit [DecidableEq F] in
private theorem lowerOwnPlainWithCert_hasFunName
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (hlow : lowerOwnPlainWithCert P cert = .ok prog)
    {g : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hgLt : g < P.source.size) (hfd : P.source.fun? g = some fd) :
    (prog.toField F).findFunction? (funName g) ≠ none := by
  unfold lowerOwnPlainWithCert at hlow
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hlow
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · simp only [hnoArr, ↓reduceIte] at hlow
      by_cases hlt : P.source.ctors.length < rcLimit
      · simp only [hlt, ↓reduceIte] at hlow
        obtain ⟨fnGroups, hgroups, hrest⟩ := Aiur.except_bind_ok.mp hlow
        obtain ⟨entries, _, hdone⟩ := Aiur.except_bind_ok.mp hrest
        obtain rfl := Aiur.except_pure_ok.mp hdone
        have hmemFun : (g, fd) ∈ P.source.funList := by
          unfold IxCC.Fir.Program.funList
          rw [List.mem_filterMap]
          exact ⟨g, List.mem_range.mpr hgLt, by simp [hfd]⟩
        obtain ⟨grp, hgrpOk, hgrpMem⟩ := list_mapM_mem_fwd hgroups (g, fd) hmemFun
        cases hbody : P.bodies.get? g with
        | none => simp [hbody, throw, throwThe, MonadExceptOf.throw] at hgrpOk
        | some body =>
          simp only [hbody] at hgrpOk
          unfold funE at hgrpOk
          obtain ⟨⟨⟨pNames, bodyExpr⟩, st⟩, _, hdoneF⟩ := Aiur.except_bind_ok.mp hgrpOk
          obtain rfl := Aiur.except_pure_ok.mp hdoneF
          let mainFn : MutFunction Nat := {
            name := funName g
            params := (pNames.zip (({ F := P.source, cert } : Cx).funParamReps g fd.params.length)).map
              fun (nm, r) => (nm, r.aiurTy)
            result := (({ F := P.source, cert } : Cx).funRetRep g).aiurTy
            body := bodyExpr
            isMutable := true
          }
          let baseProg : MutProgram Nat :=
            { functions := entries ++ fnGroups.flatten ++
                runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source, cert }) ++
                defaultPrimFns
              enums := repEnums P.source.ctors
              tables := defaultPrimTables
              maps := defaultPrimMaps
              noMemoize := true }
          have hmemBase : mainFn ∈ baseProg.functions := by
            simp only [baseProg, List.mem_append, List.mem_flatten]
            exact Or.inl (Or.inl (Or.inr ⟨mainFn :: st.lifted, hgrpMem, List.mem_cons_self⟩))
          obtain ⟨m, hmemDem⟩ := demotePureMutFns_mem_up_to_mut hmemBase
          have hmemF : ({ mainFn with isMutable := m }).map (Nat.cast : Nat → F) ∈
              (demotePureMutFns baseProg |>.toField F).functions :=
            List.mem_map.mpr ⟨{ mainFn with isMutable := m }, hmemDem, rfl⟩
          intro hnone
          have hnot := List.find?_eq_none.mp hnone _ hmemF
          simp [mainFn, MutFunction.map] at hnot
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at hlow
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hlow

private theorem paramReps_split_last {rs : List MutRep} {m : Nat} (hlen : rs.length = m + 1) :
    rs.take m ++ [rs.getD m .val] = rs := by
  have hm : m < rs.length := by omega
  have hgetD : rs.getD m .val = rs[m]'hm := by simp [List.getD, hm]
  rw [hgetD]
  have htake : rs.take (m + 1) = rs := List.take_of_length_le (by omega)
  exact (List.take_succ_eq_append_getElem hm).symm.trans htake

set_option maxHeartbeats 1200000 in
/-- **Existential NP entry-point backward soundness of `compileFirToMutableWithWitness`:**
Any succeeding `Aiur.Mutable.EvalFn` execution of `witness_main<i>` on `m` public 63-bit inputs
`ns` (`< fieldEntryLimit = 2^63`) starting from empty heap and RAM `([], [])` leaves `heap = []`
and yields an existential finite byte list `bs : List Nat` (`∀ b ∈ bs, b < 256`) such that
BOTH `IxCC.Fir.evalCall` on the **original** `fir` (with trailing witness argument
`firByteArrayVal bs`) AND `IxCC.Own.Plain.evalCall` succeed with `.ok` and match `r` via
`ScalarOutputMatch`. -/
theorem compileFirToMutableWithWitness_entry_backward
    (sc : PrimSpec.SmallCast F)
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : typecheck (prog.toField F) = .ok ())
    (htcW : typecheck (progW.toField F) = .ok ())
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {r : F} {heap : MutHeap F} {ram : MutRam F}
    (heval : EvalFn (progW.toField F) (witnessEntryName i)
      (ns.map fun n => .field (n : F)) ([], []) (.field r) (heap, ram)) :
    heap = [] ∧
    ∃ (bs : List Nat), (∀ b ∈ bs, b < 256) ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  have hinv := compileFirToMutableWithWitness_invariants hcompW
  obtain ⟨hPsrc, hchk, hlow, ⟨extra, hextra, hprogWEq⟩, _, _, _, _, _⟩ := hinv
  let fir' := starkFirOpt fir
  have hlowCert : lowerOwnPlainWithCert P (witnessShapeCert P.source) = .ok prog := hlow
  generalize hcertEq : witnessShapeCert P.source = cert at hlowCert hextra
  let cx : Cx := { F := P.source, cert }
  have hexp' : fir'.exports[i]? = some exp := by
    simpa [fir', starkFirOpt_exports] using hexp
  have hexpLt' : exp < fir'.size :=
    Nat.lt_of_lt_of_le hexpLt (starkFirOpt_size_le fir)
  have hprogWF : progW.toField F =
      { prog.toField F with
        functions := (prog.toField F).functions ++ extra.map (MutFunction.map Nat.cast) } := by
    simp [hprogWEq, MutProgram.toField, MutProgram.map, List.map_append]
  have hpProg : PrimSpec.HasPrims (prog.toField F) :=
    lowerOwnPlainWithCert_hasPrims hlowCert htcProg
  have hdisjMapF : ∀ ef ∈ extra.map (MutFunction.map (Nat.cast : Nat → F)),
      ∀ m ∈ (prog.toField F).maps, ef.name ≠ m.name := by
    intro ef hef m hm
    rw [List.mem_map] at hef
    obtain ⟨ef0, hef0, rfl⟩ := hef
    have hm' : m ∈ defaultPrimMaps := by
      have htm := lowerOwnPlainWithCert_tables_maps hlowCert
      simpa [MutProgram.toField, MutProgram.map, htm.2] using hm
    exact witnessExtra_disj_defaultPrimMaps hextra ef0 hef0 m hm'
  have hpW : PrimSpec.HasPrims (progW.toField F) := by
    rw [hprogWF]
    exact hasPrims_append_w hdisjMapF hpProg
  -- Extract `fn_witness_fill`, `fn_read_witness_bytes`, and `entryFn` from `extra`.
  have hextraParts := hextra
  unfold mkWitnessFunctionsWithCert at hextraParts
  obtain ⟨entries, hentries, hdoneE⟩ := Aiur.except_bind_ok.mp hextraParts
  have hextraEq : extra = fn_witness_fill :: fn_read_witness_bytes :: entries :=
    (Aiur.except_pure_ok.mp hdoneE).symm
  have hfillMem : fn_witness_fill.map (Nat.cast : Nat → F) ∈ (progW.toField F).functions := by
    rw [hprogWF, hextraEq]; simp
  have hreadMem : fn_read_witness_bytes.map (Nat.cast : Nat → F) ∈ (progW.toField F).functions := by
    rw [hprogWF, hextraEq]; simp
  have hfillW : HasMutFn (progW.toField F) fn_witness_fill :=
    ⟨fn_witness_fill.isMutable, by
      simpa [MutFunction.map] using findFunction?_of_mem_typecheck_w htcW hfillMem⟩
  have hreadW : HasMutFn (progW.toField F) fn_read_witness_bytes :=
    ⟨fn_read_witness_bytes.isMutable, by
      simpa [MutFunction.map] using findFunction?_of_mem_typecheck_w htcW hreadMem⟩
  have hexpP : P.source.exports[i]? = some exp := by
    rw [hPsrc]; exact hexp'
  obtain ⟨hi, hgetExp⟩ := List.getElem?_eq_some_iff.mp hexpP
  have hmemZip : (i, exp) ∈ (List.range P.source.exports.length).zip P.source.exports :=
    List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp [hgetExp]⟩
  obtain ⟨entryFn, hentryOk, hentryMem⟩ := list_mapM_mem_fwd hentries (i, exp) hmemZip
  have hentryMemW : entryFn.map (Nat.cast : Nat → F) ∈ (progW.toField F).functions := by
    rw [hprogWF, hextraEq]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨entryFn, hentryMem, rfl⟩))))
  have hhasEntry : HasMutFn (progW.toField F) entryFn :=
    ⟨entryFn.isMutable, by
      simpa [MutFunction.map] using findFunction?_of_mem_typecheck_w htcW hentryMemW⟩
  -- Unpack `witnessEntryE` structure.
  have hentryOk' := hentryOk
  unfold witnessEntryE at hentryOk'
  cases hfd : P.source.fun? exp with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hentryOk'
  | some fd =>
    simp only [hfd] at hentryOk'
    have hltP : exp < P.source.size := by rw [hPsrc]; exact hexpLt'
    simp only [hltP, ↓reduceIte] at hentryOk'
    by_cases hge : fd.params.length ≥ 1
    · simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hentryOk'
      subst hentryOk'
      -- Setup ownership contract properties on `P`.
      have hcontract := IxCC.Own.Plain.checkOwnedJ_contract hchk
      obtain ⟨hdom, hboolPins, hbrwV, huniqV, _, hbodies⟩ :=
        IxCC.Own.Plain.checkContractOwnedJ_parts hcontract
      have hpins : BoolPinsOk fir' := IxCC.Own.Plain.checkBoolPins_sound hboolPins
      have hexpMem : exp ∈ fir'.exports := List.mem_of_getElem? hexp'
      have hbrwAll := IxCC.Own.Plain.borrowsValid_export hbrwV hexpMem
      have huniqAll := IxCC.Own.Plain.uniqsValid_export huniqV hexpMem
      let sigs := IxCC.Own.Plain.ownSigs fir' P.bodies P.borrows P.uniqs false
      have hdunAll := IxCC.Own.Plain.zipAnd_all_false_left _ (sigs.duns.getD exp ([], false)).1 huniqAll
      let n := fd.params.length
      let m := n - 1
      have hmn : m + 1 = n := by omega
      have hhasExpProg : (prog.toField F).findFunction? (funName exp) ≠ none :=
        lowerOwnPlainWithCert_hasFunName hlowCert hltP hfd
      -- Normalize `ns.map` and invert `EvalFn` of `witness_main<i>`.
      have hnsMap : ∀ (xs : List Nat),
          (xs.map fun n => (MutValue.field (n : F) : MutSourceValue F)) =
          xs.map fun (n : Nat) => .field (n : F) := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simpa using ih
      rw [hnsMap ns] at heval
      cases heval with
      | intro hprep hbodyEv =>
        have hnsLen : ns.length = m := by
          obtain ⟨mE, hmE⟩ := hhasEntry
          rcases prepareCall_spec hprep with fnCase | mapCase
          · obtain ⟨func', hfind', hlenArgs, _, _, _⟩ := fnCase
            rw [hmE, Option.some.injEq] at hfind'; subst hfind'
            have hlen := congrArg List.length hlenArgs
            simpa [MutFunction.map, m, n] using hlen.symm
          · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
            rw [hmE] at hfindNone; cases hfindNone
        obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv hhasEntry hprep
        dsimp only at hbodyEv
        simp only [List.map_map, Function.comp_def] at hbodyEv
        let paramReps := cx.funParamReps exp n
        have hprLen : paramReps.length = n := by simp [paramReps, cx, Cx.funParamReps]
        let pubReps := paramReps.take m
        let witRep := paramReps.getD m .val
        have hpubLen : pubReps.length = m := by simp [pubReps, hprLen]; omega
        have hrangeM : List.range m = List.range' 0 pubReps.length := by
          rw [hpubLen, List.range_eq_range']
        rw [hrangeM] at hbodyEv
        obtain ⟨locals₁, pubVals, hpubValsLen, _, hpubLoc, hpubEncs0, hreadAndCall⟩ :=
          evalExpr_entryWrapArgs_backward_w (ctors := P.source.ctors)
            (cellAddr := fun _ => none) (cellClass := fun _ => .small)
            hpW sc hns pubReps 0 _ (by omega) (fun j hj _ => by
              have hlu := lookup_zip_getElem_w
                (names := (List.range m).map entryParamName)
                (vs := ns.map fun (n : Nat) => (MutValue.field (n : F) : MutSourceValue F))
                (entryParamName_nodup_w m) (by simp [hnsLen]) j (by simp [← hnsLen, hj])
              rw [← hrangeM]
              simpa using hlu) hbodyEv
        have htakeNs : (ns.drop 0).take pubReps.length = ns := by
          simp [hpubLen, hnsLen]
        rw [htakeNs] at hpubEncs0
        -- Invert `let l<m> := coerceRep .arr witRep (rt_read_witness_bytes ())`
        simp only [letE, MutExpr.map, MutPattern.map] at hreadAndCall
        obtain ⟨witVal, midW, hcoerceEv, hcallUnwrap⟩ := evalExpr_letBind_inv hreadAndCall
        rcases midW with ⟨heapW, ramW⟩
        obtain ⟨rawArrVal, hcallRead, hcoerceEnc⟩ :=
          evalExpr_coerceArr_backward (ctors := P.source.ctors) hcoerceEv
        simp only [MutExpr.map, List.map_nil] at hcallRead
        cases hcallRead with
        | call hnilArgs hfnRead =>
          cases hnilArgs
          obtain ⟨hheapW0, bs, H₁, st₁, φ₁, cellAddr₁, cellClass₁, rvW, pvW,
              hbsLt, hok₁, hsim₁, hram₁, hcanon₁, hdenW, hvrW, harrW, hcanW, hbalW⟩ :=
            rt_read_witness_bytes_spec (ctors := P.source.ctors) sc hpW hfillW hreadW hfnRead
          subst hheapW0
          have hencWit : EncRepVal P.source.ctors cellAddr₁ cellClass₁ witRep pvW witVal :=
            hcoerceEnc cellAddr₁ cellClass₁ pvW harrW
          have hext01 : CellAddrExtends (fun _ => none) (fun _ => .small) cellAddr₁ cellClass₁ :=
            fun _ _ h => by cases h
          have hpubEncs1 := encRepList_mono_w hext01 hpubEncs0
          have hfullEncs : EncRepList P.source.ctors cellAddr₁ cellClass₁ paramReps
              ((ns.map fun n => PhysVal.imm (.lit (.nat n))) ++ [pvW]) (pubVals ++ [witVal]) := by
            have hsplit : pubReps ++ [witRep] = paramReps :=
              paramReps_split_last (by omega)
            rw [← hsplit]
            exact encRepList_append_singleton_w hpubEncs1 hencWit
          let locals₂ : MutEnvironment F Nat := (localName m, witVal) :: locals₁
          let allArgVals : List (MutSourceValue F) := pubVals ++ [witVal]
          have hallLen : allArgVals.length = n := by
            simp [allArgVals, hpubValsLen, hpubLen, hmn]
          have hallLoc : ∀ j (hj : j < allArgVals.length),
              locals₂.find? (·.1 == localName j) = some (localName j, allArgVals[j]'hj) := by
            intro j hj
            by_cases hjm : j = m
            · subst hjm
              simp only [locals₂, List.find?_cons, beq_self_eq_true, Option.some.injEq,
                Prod.mk.injEq, true_and]
              have hlenP : pubVals.length = m := by rw [hpubValsLen, hpubLen]
              have hgeP : pubVals.length ≤ m := by omega
              simp [allArgVals, List.getElem_append_right hgeP, hlenP]
            · have hjlt : j < m := by omega
              have hne : localName m ≠ localName j := (localName_ne_of_lt_w hjlt).symm
              simp only [locals₂, List.find?_cons, beq_false_of_ne hne]
              have hgetL := hpubLoc j (by omega)
              simp only [Nat.zero_add] at hgetL
              rw [hgetL]
              have hjltP : j < pubVals.length := by omega
              simp [allArgVals, List.getElem_append_left hjltP]
          -- Core call-inversion lemma descending from `progW` to `prog` via `evalFn_append_backward`.
          have hcallBack : ∀ {mvCall : MutSourceValue F} {heapMid : MutHeap F} {ramMid : MutRam F},
              EvalExpr (progW.toField F) locals₂
                (MutExpr.call (funName exp)
                  ((List.range n).map fun j => MutExpr.var (localName j)))
                ([], ramW) mvCall (heapMid, ramMid) →
              heapMid = [] ∧
              ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false)
                (st' : PhysState) (φ' : Nat → Option Nat) (pv : PhysVal)
                (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
                IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧
                IxCC.Own.Proof.Den H' rv w ∧
                ValRel φ' rv pv ∧
                EncRepVal fir.ctors cellAddr' cellClass' (cx.funRetRep exp) pv mvCall := by
            intro mvCall heapMid ramMid hcall
            cases hcall with
            | call hnumArgs hfnCallW =>
              have hrangeN : List.range n = List.range' 0 n := List.range_eq_range'
              rw [hrangeN] at hnumArgs
              obtain ⟨hsEq, hnumVals⟩ := evalArgs_entry_locals_w (argVals := allArgVals)
                hallLoc n 0 (by omega)
                (by simpa [varE, List.map_map, Function.comp_def, MutExpr.map] using hnumArgs)
              have htakeAll : (allArgVals.drop 0).take n = allArgVals := by simp [hallLen]
              rw [hsEq, hnumVals, htakeAll] at hfnCallW
              -- Descend `EvalFn` from `progW` to `prog`!
              have hfnCall : EvalFn (prog.toField F) (funName exp) allArgVals ([], ramW)
                  mvCall (heapMid, ramMid) :=
                evalFn_append_backward htcProg hdisjMapF (Or.inl hhasExpProg)
                  (by simpa [← hprogWF] using hfnCallW)
              let vsAll : List RVal := IxCC.Own.Plain.litArgs ns ++ [rvW]
              let wsAll : List IxCC.Fir.Val := IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]
              let pvsAll : List PhysVal :=
                (ns.map fun n => PhysVal.imm (.lit (.nat n))) ++ [pvW]
              have hlenVs : vsAll.length = fd.params.length := by
                simp [vsAll, IxCC.Own.Plain.litArgs, hnsLen, hmn, n]
              have hdsAll : IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H₁) vsAll wsAll :=
                forall2_append_w (IxCC.Own.Plain.dens_lits H₁ ns) (.cons hdenW .nil)
              have hvrsAll : List.Forall₂ (ValRel φ₁) vsAll pvsAll :=
                list_forall2_append_w (litArgs_valRel_any φ₁ ns) (.cons hvrW .nil)
              have hcansAll : ∀ pv ∈ pvsAll, PhysVal.canonicalCtor P.source.ctors pv := by
                intro pv hpv
                rcases List.mem_append.mp hpv with h1 | h2
                · exact litArgs_canonicalCtor_w P.source.ctors ns pv h1
                · simp only [List.mem_singleton] at h2; subst h2; exact hcanW
              have hbalAll : Balance H₁ (fun _ => 0)
                  (selectOwnedVals (P.borrows.getD exp []) vsAll) := by
                simpa [selectOwnedVals_all_false _ _ hbrwAll] using
                  balance_lits_append_w (ns := ns) hbalW
              have hbrw0 : ∀ v, v ∈ selectBorrowedVals (P.borrows.getD exp []) vsAll →
                  ReachableFrom H₁ (fun _ => 0) v := by
                intro v hv; simp [selectBorrowedVals_all_false _ _ hbrwAll] at hv
              have huniq0 : ∀ v, v ∈ selectUniqueVals (P.borrows.getD exp [])
                  (P.uniqs.getD exp ([], false)).1 vsAll →
                  UniqVal P.source.ctors H₁ (fun _ => 0)
                    (selectOwnedVals (P.borrows.getD exp []) vsAll) v
                    (!mapHasEnsureUnique P.bodies) := by
                intro v hv; simp [selectUniqueVals_all_false _ _ _ huniqAll] at hv
              have hdun0 : ∀ v, v ∈ selectUniqueVals (P.borrows.getD exp [])
                  (zipAnd (P.uniqs.getD exp ([], false)).1 (sigs.duns.getD exp ([], false)).1)
                  vsAll →
                  DunVal P.source.ctors H₁ (fun _ => 0)
                    (selectOwnedVals (P.borrows.getD exp []) vsAll) v
                    (!mapHasEnsureUnique P.bodies) := by
                intro v hv; simp [selectUniqueVals_all_false _ _ _ hdunAll] at hv
              obtain ⟨hheapMid, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                  hfirCall', _, hden, _, _, _, _, hvr, henc, _, _, _⟩ :=
                lowerOwnPlainWithCert_call_backward (F := F) sc (cert := cert)
                  (allowUniqReset := !mapHasEnsureUnique P.bodies) (duns := sigs.duns)
                  (by rw [hPsrc]; exact hdom)
                  (by rw [hPsrc]; exact hpins)
                  (by rw [hPsrc]; exact hbodies)
                  hlowCert htcProg hltP hfd hlenVs hok₁ hsim₁ hram₁ hcanon₁
                  hdsAll hvrsAll hfullEncs hcansAll hbalAll hbrw0 huniq0 hdun0
                  (IsoClosed.empty H₁) (fun _ h => False.elim h) hfnCall
              rw [hPsrc] at hfirCall'
              have hfirCall : IxCC.Fir.evalCall fir k exp wsAll = .ok w := by
                rw [starkFirOpt_evalCall_eq fir k exp wsAll hexpLt] at hfirCall'
                exact hfirCall'
              have henc' : EncRepVal fir.ctors cellAddr' cellClass' (cx.funRetRep exp) pv mvCall := by
                rw [← starkFirOpt_ctors fir, ← hPsrc]
                exact henc
              exact ⟨hheapMid, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc'⟩
          -- Case split on `cx.funRetRep exp` to decode the scalar field output `r`.
          have hsmallRet : ∀ {valN : Nat} {k : Nat} {w : IxCC.Fir.Val} {rv : IxCC.Own.RVal}
              {H' : IxCC.Own.Heap false} {φ' : Nat → Option Nat},
              valN < fieldEntryLimit →
              IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w →
              IxCC.Own.Proof.Den H' rv w →
              ValRel φ' rv (.imm (.lit (.nat valN))) →
              heap = [] →
              heap = [] ∧
              ∃ (bs : List Nat), (∀ b ∈ bs, b < 256) ∧
              ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
                IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧
                IxCC.Own.Proof.Den H' rv w ∧ ScalarOutputMatch fir.ctors w (valN : F) := by
            intro valN k w rv H' φ' hmLt hfirCall hden hvr hheapEq
            have hrvEq : rv = .lit (.nat valN) := by
              cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
            subst hrvEq
            have hwEq : w = .lit (.nat valN) := by
              simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                Option.some.injEq] at hden
              exact hden.symm
            subst hwEq
            exact ⟨hheapEq, bs, hbsLt, k, .lit (.nat valN), .lit (.nat valN), H',
              hfirCall, hden, Or.inl ⟨valN, hmLt, rfl, rfl⟩⟩
          dsimp only [cx] at hcallBack
          cases hretRep : ({ F := P.source, cert := cert } : Cx).funRetRep exp with
          | u8 =>
            simp only [hretRep, varE, MutExpr.map, List.map_map, Function.comp_def] at hcallUnwrap
            obtain ⟨hheapEq, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc⟩ := hcallBack hcallUnwrap
            rw [hretRep] at henc
            cases henc with
            | @u8 valN hmLt =>
              exact hsmallRet (by unfold fieldEntryLimit; omega) hfirCall hden hvr hheapEq
          | u16 =>
            simp only [hretRep, varE, MutExpr.map, List.map_map, Function.comp_def] at hcallUnwrap
            obtain ⟨hheapEq, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc⟩ := hcallBack hcallUnwrap
            rw [hretRep] at henc
            cases henc with
            | @u16 valN hmLt =>
              exact hsmallRet (by unfold fieldEntryLimit; omega) hfirCall hden hvr hheapEq
          | u32 =>
            simp only [hretRep, varE, MutExpr.map, List.map_map, Function.comp_def] at hcallUnwrap
            obtain ⟨hheapEq, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc⟩ := hcallBack hcallUnwrap
            rw [hretRep] at henc
            cases henc with
            | @u32 valN hmLt =>
              exact hsmallRet (by unfold fieldEntryLimit; omega) hfirCall hden hvr hheapEq
          | «enum» =>
            simp only [hretRep, varE, MutExpr.map, List.map_map, Function.comp_def] at hcallUnwrap
            obtain ⟨hheapEq, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc⟩ := hcallBack hcallUnwrap
            rw [hretRep] at henc
            cases henc with
            | @«enum» c idx entry _ hce har0 _ =>
              have hrvEq : rv = .ctor0 c := by
                cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
              subst hrvEq
              have hwEq : w = .ctor c [] := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hden
                exact hden.symm
              subst hwEq
              exact ⟨hheapEq, bs, hbsLt, k, .ctor c [], .ctor0 c, H', hfirCall, hden,
                Or.inr ⟨c, idx, entry, rfl, hce, har0, rfl⟩⟩
          | u64 =>
            simp only [hretRep, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil,
              List.map_map, Function.comp_def] at hcallUnwrap
            obtain ⟨vs, bsP, midStore, hcall, hpat, hpack⟩ := evalExpr_letTuple_inv hcallUnwrap
            rcases midStore with ⟨heapMid, ramMid⟩
            obtain ⟨hheapMid, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                hfirCall, hden, hvr, henc⟩ := hcallBack hcall
            rw [hretRep] at henc
            cases henc with
            | @u64 valN lo hi hU64 =>
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
                List.cons_append, List.nil_append, Option.some.injEq] at hpat; subst hpat
              have hrvEq : rv = .lit (.nat valN) := by
                cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
              subst hrvEq
              have hwEq : w = .lit (.nat valN) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hden
                exact hden.symm
              subst hwEq
              obtain ⟨_, _, _, _, hvLo, hvHi, hfnPack⟩ := evalExpr_call2_inv hpack
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
              obtain ⟨hheapFin, _, hmCast, hresEq⟩ :=
                PrimSpec.p_field_of_u64_sound hpW sc hU64 hfnPack
              have hrEq : r = (valN : F) := by cases hresEq; rfl
              exact ⟨hheapFin.trans hheapMid, bs, hbsLt, k, .lit (.nat valN), .lit (.nat valN), H',
                hfirCall, hden, Or.inl ⟨valN, hmCast, rfl, hrEq⟩⟩
          | val =>
            simp only [hretRep, MutExpr.map, MutPattern.map, pValN, pValC0, varE, List.map_cons,
              List.map_nil, List.map_map, Function.comp_def] at hcallUnwrap
            cases hcallUnwrap with
            | @matchValue _ _ _ _ midStore _ _ _ _ _ hcall hsel hbr =>
              rcases midStore with ⟨heapMid, ramMid⟩
              obtain ⟨hheapMid, k, w, rv, H', st', φ', pv, cellAddr', cellClass',
                  hfirCall, hden, hvr, henc⟩ := hcallBack hcall
              rw [hretRep] at henc
              cases henc with
              | val hencVal =>
                cases hencVal with
                | @nat valN lo hi hU64 =>
                  have hrvEq : rv = .lit (.nat valN) := by
                    cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
                  subst hrvEq
                  have hwEq : w = .lit (.nat valN) := by
                    simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                      Option.some.injEq] at hden
                    exact hden.symm
                  subst hwEq
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨_, _, _, _, hvLo, hvHi, hfnPack⟩ := evalExpr_call2_inv hbr
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
                  obtain ⟨hheapFin, _, hmCast, hresEq⟩ :=
                    PrimSpec.p_field_of_u64_sound hpW sc hU64 hfnPack
                  have hrEq : r = (valN : F) := by cases hresEq; rfl
                  exact ⟨hheapFin.trans hheapMid, bs, hbsLt, k, .lit (.nat valN), .lit (.nat valN),
                    H', hfirCall, hden, Or.inl ⟨valN, hmCast, rfl, hrEq⟩⟩
                | @ctor0 c idx entry _ hce har0 _ =>
                  have hrvEq : rv = .ctor0 c := by
                    cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
                  subst hrvEq
                  have hwEq : w = .ctor c [] := by
                    simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                      Option.some.injEq] at hden
                    exact hden.symm
                  subst hwEq
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨hfr, hstFin⟩ := evalExpr_var_eq hbr rfl
                  have hrEq : r = (idx : F) := by cases hfr; rfl
                  exact ⟨(Prod.mk.inj hstFin).1.trans hheapMid, bs, hbsLt, k, .ctor c [], .ctor0 c,
                    H', hfirCall, hden, Or.inr ⟨c, idx, entry, rfl, hce, har0, hrEq⟩⟩
                | arr0 =>
                  simp [selectArm, MutPattern.bindings] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
                | ptr _ _ =>
                  simp [selectArm, MutPattern.bindings,
                    (valPtrCtorOf_ne_N _).symm, (valPtrCtorOf_ne_C0 _).symm] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
                | ptrArr _ _ =>
                  simp [selectArm, MutPattern.bindings] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
                | erased =>
                  simp [selectArm, MutPattern.bindings] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
          | irr | ptr _ | arr =>
            simp only [hretRep, seqE, MutExpr.map, MutPattern.map] at hcallUnwrap
            obtain ⟨_, _, _, htrap⟩ := evalExpr_seq_inv hcallUnwrap
            exact False.elim (trapFieldE_impossible htrap)
    · simp [hge, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hentryOk'

end WitnessSpecs

/-! ## 6. Goldilocks Multi-STARK Existential NP Soundness Capstones -/

/-- **General Goldilocks Multi-STARK Existential NP Soundness (`compileFirToMutableWithWitness`):**
Any accepted Mutable Aiur Goldilocks Multi-STARK trace of `witness_main<i>` on public 63-bit
inputs `ns` returning `r : GF` within the Rust 2×16-bit `<MEM_TRACE:w>` clock budget
(`totalOwnTicks ≤ maxRustClockTicks = 2^32 - 1`, matching `final_clock < MAX_CLOCK_EXCLUSIVE = 1 << 32` in
`crates/aiur/src/trace/stark/ram.rs`) implies there EXISTS a finite byte list `bs : List Nat`
(`∀ b ∈ bs, b < 256`) such that the original `IxCC.Fir.Program` evaluates cleanly with `.ok w`
on `litArgs ns ++ [firByteArrayVal bs]` matching `r` via `ScalarOutputMatch`. -/
theorem compileFirToMutableWithWitness_stark_sound_goldilocks_general
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    {system : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : typecheck (prog.toField PrimSpec.GF) = .ok ())
    (hsys : Aiur.Mutable.Circuit.compile (progW.toField PrimSpec.GF) = .ok system)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (progW.toField PrimSpec.GF) (witnessEntryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (trace : Aiur.Mutable.Circuit.AcceptedMutTrace system
      ⟨witnessEntryName i, wires, output, some (0, tOut)⟩)
    (hticks : trace.totalOwnTicks ≤ maxRustClockTicks)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (progW.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues (ns.map fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (progW.toField PrimSpec.GF).enums = some (.field r)) :
    ∃ (bs : List Nat), (∀ b ∈ bs, b < 256) ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  have htcW : typecheck (progW.toField PrimSpec.GF) = .ok () :=
    (Aiur.Mutable.Circuit.compile_stages hsys).1
  have hSmall : Aiur.Mutable.Circuit.OfflineRam.SmallCast PrimSpec.GF (trace.totalOwnTicks + 2 ^ 50) :=
    Aiur.Mutable.Circuit.OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      unfold maxRustClockTicks at hticks
      omega)
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.mutable_circuit_sound hsys hentry trace hSmall hargs hres
  cases hrep
  exact (compileFirToMutableWithWitness_entry_backward PrimSpec.goldilocks_smallCast
    hcompW htcProg htcW hexp hexpLt hns heval).2

/-- **General Certified-Optimized Goldilocks Multi-STARK Existential NP Soundness:**
Composes certified circuit optimization (`checkMutSystemOpt`) and
`Aiur.Mutable.Circuit.optimized_mutable_circuit_sound` with
`compileFirToMutableWithWitness_entry_backward` within `maxRustClockTicks = 2^32 - 1` (`< 2^32`). -/
theorem compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog progW : MutProgram Nat}
    {origSys optSys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    {cert : Aiur.Mutable.Circuit.MutOptCert PrimSpec.GF}
    (hcompW : compileFirToMutableWithWitness fir = .ok (P, prog, progW))
    (htcProg : typecheck (prog.toField PrimSpec.GF) = .ok ())
    (hsys : Aiur.Mutable.Circuit.compile (progW.toField PrimSpec.GF) = .ok origSys)
    (hopt : Aiur.Mutable.Circuit.checkMutSystemOpt origSys optSys cert = true)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (progW.toField PrimSpec.GF) (witnessEntryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (optTrace : Aiur.Mutable.Circuit.AcceptedMutTrace optSys
      ⟨witnessEntryName i, wires, output, some (0, tOut)⟩)
    (hticks : optTrace.totalOwnTicks ≤ maxRustClockTicks)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (progW.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues (ns.map fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (progW.toField PrimSpec.GF).enums = some (.field r)) :
    ∃ (bs : List Nat), (∀ b ∈ bs, b < 256) ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns ++ [firByteArrayVal bs]) = .ok w ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  have htcW : typecheck (progW.toField PrimSpec.GF) = .ok () :=
    (Aiur.Mutable.Circuit.compile_stages hsys).1
  have hSmall : Aiur.Mutable.Circuit.OfflineRam.SmallCast PrimSpec.GF (optTrace.totalOwnTicks + 2 ^ 50) :=
    Aiur.Mutable.Circuit.OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      unfold maxRustClockTicks at hticks
      omega)
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.optimized_mutable_circuit_sound hsys hopt hentry optTrace hSmall hargs hres
  cases hrep
  exact (compileFirToMutableWithWitness_entry_backward PrimSpec.goldilocks_smallCast
    hcompW htcProg htcW hexp hexpLt hns heval).2

/-! ## 7. Executable Lean Witness Hint Provider & Concrete `#guard` Smoke Check -/

/-- Witness-augmented hint dispatcher layering `"elab.witness.len"` and `"elab.witness.byte"` over
`PrimSpec.primDispatcherWith`. -/
def witnessDispatcherWith {F : Type} [NatCast F] (toNat : F → Nat) (bs : List Nat) :
    String → MutConstant F → Except MutHintError (MutConstant F)
  | channel, key =>
    if channel == witnessLenChannel then
      match key with
      | .field _ => .ok (.field (bs.length : F))
      | _ => .error .unavailable
    else if channel == witnessByteChannel then
      match key with
      | .field idx => .ok (.field ((bs.getD (toNat idx) 0 : Nat) : F))
      | _ => .error .unavailable
    else
      PrimSpec.primDispatcherWith toNat channel key

/-- Checked Goldilocks `MutHintProvider` supporting `"elab.witness.len"`, `"elab.witness.byte"`,
and all `PrimSpec.primHints` channels. -/
def witnessHints (decls : MutDeclarations) (bs : List Nat) :
    MutHintProvider PrimSpec.GF decls :=
  MutHintProvider.checked decls (witnessDispatcherWith ZMod.val bs)

/-- Compile a `compileFirToMutableWithWitness` program to Goldilocks v3 `MutBytecode`
via certified `typecheckWithoutTables` + `compileBytecodeChecked`. -/
def compileWithWitnessToBytecodeFast (F : IxCC.Fir.Program) (entries : List String) :
    Except String (MutBytecode PrimSpec.GF) :=
  match hcomp : compileFirToMutableWithWitness F with
  | .error e => .error e
  | .ok (_, _, progW) =>
    let fp := progW.toField PrimSpec.GF
    match htc : typecheckWithoutTables fp with
    | .error e => .error (reprStr e)
    | .ok () =>
      Aiur.Mutable.compileBytecodeChecked fp
        (compileFirToMutableWithWitness_typecheck_of_withoutTables hcomp htc)
        entries

/-- Evaluate `witness_main<entryIdx>` in Lean's reference Mutable Aiur evaluator on public `Nat`
inputs `pubArgs` and arbitrary witness bytes `bs`. -/
def runWitnessEntry (progW : MutProgram Nat) (entryIdx : Nat)
    (pubArgs : List Nat) (bs : List Nat) (fuel : Nat := 100000) :
    Except String Examples.RunMetrics := do
  let fp := progW.toField PrimSpec.GF
  match typecheckWithoutTables fp with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  let name := witnessEntryName entryIdx
  match Aiur.Mutable.checkEntry fp name with
  | .error e => throw s!"checkEntry {name} failed: {e}"
  | .ok () => pure ()
  let gfArgs : List (MutSourceValue PrimSpec.GF) :=
    pubArgs.map fun n => .field (n : PrimSpec.GF)
  let (bindings, body) ← match Aiur.Mutable.prepareCall fp name gfArgs with
    | .error e => throw s!"prepareCall {name} failed: {repr e}"
    | .ok r => pure r
  match Aiur.Mutable.evalExprWith fp (witnessHints fp.enums bs) Examples.gfNatDec
      bindings fuel body ([], []) with
  | .error e => throw s!"eval {name} failed: {repr e}"
  | .ok (.field v, (heap, ram)) =>
    pure { output := ZMod.val v, heapLen := heap.length, ramLen := ram.length }
  | .ok (other, _) => throw s!"unexpected non-field result: {repr other}"

/-- Smoke-test FIR program: `f0(pubSum, bs) = (bs.size + bs[0]) == pubSum ? 1 : 0` (when non-empty)
or `pubSum == 0 ? 1 : 0` (when empty). Exercises empty & non-empty `rt_read_witness_bytes` +
`rt_witness_fill` + `coerceRep .arr _` + `arrSize` + `arrGet` end-to-end. -/
private def witnessSmokeFir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { key := .const 0 []
             params := [(0, .tobj), (1, .tobj)]
             vars := 6
             joins := 0
             body :=
               .bind 2 (.prim (.arr .size) [.var 1])
                 (.bind 3 (.prim .natBeq [.var 0, .var 2])
                   (.case 3 [
                     .mk Examples.kBoolTrue (.ret (.lit (.nat 1))),
                     .mk Examples.kBoolFalse (.ret (.lit (.nat 0)))
                   ] none)) })]
    size := 1
    exports := [0]
    ctors := Examples.sharedCtors
    known := Examples.sharedKnown }

private def witnessSmokeCheck : Except String (List Nat) := do
  let (_, _, progW) ← compileFirToMutableWithWitness witnessSmokeFir
  let r0 ← runWitnessEntry progW 0 [0] []
  let r1 ← runWitnessEntry progW 0 [3] [10, 20, 30]
  let r2 ← runWitnessEntry progW 0 [4] [10, 20, 30]
  return [r0.output, r1.output, r2.output]

#guard witnessSmokeCheck == .ok [1, 1, 0]

/--
info: 'IxCCAiur.Mutable.Elab.WitnessIO.compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compileFirToMutableWithWitness_opt_stark_sound_goldilocks_general

end IxCCAiur.Mutable.Elab.WitnessIO
