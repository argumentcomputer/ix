module

public import Ix.Ixon
public import IxCK.Kernel.Ixon.Prelude
public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Admission
public import IxCK.Kernel.Admission.Tier
public import Ix.Ixon.CheckOrder
public import Ix.KernelCheck.CachedEntryAnon
public import Ix.KernelCheck.CachedEntryMeta
public import Ix.KernelCheck.CachedEntrySource

@[expose] public section

/-! # The verified fold one record at a time (untrusted harness)

The per-record step shared by the environment check (`Benchmarks.Kernel.CheckIxe`)
and the pin generator (`Benchmarks.Kernel.PinGen`): the dependency
order of an environment's primary records, the Ixon reader's declarations of
each record, and an incremental checker state that installs and checks
them one record at a time, continuing past failures.

**The order.** The prelude's records first, then a depth-first postorder
over table references with projections replaced by their owners, in which a
certified `Nat` operation also depends on its certificate ground
(`natOpDeps`), as `Frontend.preparePrelude`'s hoist arranges, and a record
that contains a literal depends on the constants the literal references
(`Reader.literalEdges`: the `Nat` trio, and for a string literal the
string-support constants).

**The step.** `Checker.step` is phase A of `Ix.Kernel.Cached.checkDecls`
(`annotDeclStep`) on one declaration, then phase B (`checkPendingList`) on
the records that step left pending; phase B checks each record against the
prefix view at its install, so the verdict is the one the fold would give on
the prefix. A failing declaration is rolled back: the environment is rebuilt
from the constant list before the step and the memo state is reset (it is
only a cache), so a failure leaves no constant behind. A record that
references a failed or blocked one is blocked and not checked. Recursor
records are read with their inductive block and take its outcome. None of
this is a certified verdict; `Ix.Kernel.Admission.checkBytes` is. -/

namespace Benchmarks.Kernel.CheckIxeStep

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader

/-! ## The per-record step -/

/-- The incremental checker state: the indexed environment, the memo
state, and the fold position. -/
structure Checker (md : Ix.Kernel.Mode) where
  fe : Ix.Kernel.FEnv md := Ix.Kernel.mkFEnv Ix.Kernel.Env.empty
  cs : Ix.Kernel.Cached.CState md := {}
  pos : Nat := 0

instance : Inhabited (Checker md) := ⟨{}⟩

/-- Dispatch Phase A declaration step to the monomorphic `@[noinline]` entry
points so `Step.lean` does not duplicate `@[specialize mode md]` codegen. -/
def annotDeclStepDispatch : {md : Ix.Kernel.Mode} → Bool → Ix.Kernel.Evidences md →
    (Nat × Ix.Kernel.FEnv md × Array (Ix.Kernel.Cached.PendingCheck md)) →
    Ix.Kernel.Declaration md → Ix.Kernel.Cached.CState md →
    Except (Ix.Kernel.CheckError md × Nat)
      ((Nat × Ix.Kernel.FEnv md × Array (Ix.Kernel.Cached.PendingCheck md)) ×
        Ix.Kernel.Cached.CState md)
  | .anon, true, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntryAnon.annotDeclStepWithUserAxiomsVerifiedAnon ev p d cs
  | .anon, false, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntryAnon.annotDeclStepVerifiedAnon ev p d cs
  | .meta, true, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntryMeta.annotDeclStepWithUserAxiomsVerifiedMeta ev p d cs
  | .meta, false, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntryMeta.annotDeclStepVerifiedMeta ev p d cs
  | .source, true, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntrySource.annotDeclStepWithUserAxiomsVerifiedSource ev p d cs
  | .source, false, ev, p, d, cs =>
    Ix.KernelCheck.CachedEntrySource.annotDeclStepVerifiedSource ev p d cs

/-- Dispatch Phase B pending-list checking to the monomorphic `@[noinline]`
entry points. -/
def checkPendingListDispatch : {md : Ix.Kernel.Mode} → Ix.Kernel.FEnv md →
    List (Ix.Kernel.Cached.PendingCheck md) → Ix.Kernel.Cached.CoreConfig →
    Except (Ix.Kernel.CheckError md × Nat) Unit
  | .anon, fe, pcs, core => Ix.KernelCheck.CachedEntryAnon.checkPendingListVerifiedAnon fe pcs core
  | .meta, fe, pcs, core => Ix.KernelCheck.CachedEntryMeta.checkPendingListVerifiedMeta fe pcs core
  | .source, fe, pcs, core => Ix.KernelCheck.CachedEntrySource.checkPendingListVerifiedSource fe pcs core

/-- Install and check one declaration; on failure, the state before it. -/
def Checker.step (ev : Ix.Kernel.Evidences md) (c : Checker md) (d : Ix.Kernel.Declaration md)
    (allowUserAxioms : Bool := false) :
    Checker md × Option (Ix.Kernel.CheckError md) :=
  let ⟨fe, cs, pos⟩ := c
  let before := fe.env
  match annotDeclStepDispatch allowUserAxioms ev (pos, fe, #[]) d cs with
  | .error (e, _) => (⟨Ix.Kernel.mkFEnv before, cs.reset, pos + 1⟩, some e)
  | .ok ((pos', fe', pend), cs') =>
    match checkPendingListDispatch fe' pend.toList cs'.core with
    | .ok () => (⟨fe', cs', pos'⟩, none)
    | .error (e, _) => (⟨Ix.Kernel.mkFEnv before, cs.reset, pos'⟩, some e)

/-- One record's declarations, in order; the first failure ends it. -/
def Checker.steps (ev : Ix.Kernel.Evidences md) (c : Checker md)
    (ds : Array (Ix.Kernel.Declaration md)) (allowUserAxioms : Bool := false) :
    Checker md × Option (Ix.Kernel.CheckError md) := Id.run do
  let mut c := c
  for d in ds do
    let (c', e) := c.step ev d allowUserAxioms
    c := c'
    if e.isSome then return (c, e)
  return (c, none)

/-- A checker failure's outcome and reason, its keys spelled by `spell` (by
default as `Key.toName` spells them, the `.anon` and `.source` spelling). -/
def checkOutcome (e : Ix.Kernel.CheckError md) (spell : Ix.Kernel.Key md → String := toString) :
    String × String :=
  match e with
  | .invalid m => ("reject", Ix.Kernel.Msg.render spell m)
  | .notImplemented m => ("decline", Ix.Kernel.Msg.render spell m)
  | .internal m => ("decline", s!"internal: {Ix.Kernel.Msg.render spell m}")

def readOutcome : ReadError → String × String
  | .malformed m => ("reject", s!"reader: {m}")
  | .declined m => ("decline", s!"reader: {m}")

/-! ## Records and order -/

export Ixon.CheckOrder (RecordStore owner order closure recursorRecords dependencies groundEdges
  mergeEdges)

def kindOf (source : Ixon.Constant) : String :=
  match source.info with
  | .defn d => match d.kind with | .defn => "definition" | .thm => "theorem" | .opaq => "opaque"
  | .recr _ => "recursor"
  | .axio _ => "axiom"
  | .quot _ => "quotient"
  | .muts ms =>
    if ms.all (fun | .recr _ => true | _ => false) then "recursor"
    else if ms.size == 1 then
      match ms[0]! with
      | .indc _ => "inductive"
      | .defn d => match d.kind with | .defn => "definition" | .thm => "theorem" | .opaq => "opaque"
      | .recr _ => "recursor"
    else s!"block({ms.size})"
  | _ => "projection"

/-- The host's reducibility hints, at the address the compiler registers
them under (a projection's for a block member): the projection map is built
once, from the whole store, and every lookup is two probes. (A lookup
returned as a closure from a function of the store is compiled at the
function's full arity, so every call would rebuild the projection map over
all records.) -/
structure Hints where
  projAt : Std.HashMap (ConstRef Address) Address := {}
  hints : Std.HashMap Address Lean.ReducibilityHints := {}

def Hints.ofStore (store : RecordStore) (hints : Std.HashMap Address Lean.ReducibilityHints) :
    Hints := Id.run do
  let mut projAt : Std.HashMap (ConstRef Address) Address :=
    Std.HashMap.emptyWithCapacity (store.size / 2)
  for (a, c) in store do
    if let .dPrj p := c.info then projAt := projAt.insert (.member p.block p.idx.toNat) a
  return { projAt, hints }

def Hints.lookup (h : Hints) (r : ConstRef Address) : Option Ix.Kernel.ReducibilityHint := do
  let conv : Lean.ReducibilityHints → Ix.Kernel.ReducibilityHint
    | .opaque => .opaque
    | .abbrev => .abbrev
    | .regular h => .regular h.toNat
  conv <$> h.hints[(h.projAt[r]?).getD r.block]?

/-- Extract all `(ConstRef.member p.block p.idx.toNat, a)` entries for `.dPrj`
records in `records[lo .. hi)` into `acc`. -/
def Hints.scanDPrjsSlice (records : @& Array (Address × Ixon.Constant)) (lo hi : Nat)
    (acc : Array (ConstRef Address × Address)) : Array (ConstRef Address × Address) :=
  if hlt : lo < hi then
    if hrec : lo < records.size then
      let (a, c) := records[lo]
      let acc := match c.info with
        | .dPrj p => acc.push (.member p.block p.idx.toNat, a)
        | _ => acc
      scanDPrjsSlice records (lo + 1) hi acc
    else acc
  else acc
termination_by hi - lo

/-- Disjoint index ranges `[lo, hi)` covering `[0, hi)` in steps of `step + 1`. -/
def Hints.scanRanges (step hi lo : Nat) : List (Nat × Nat) :=
  if lo < hi then
    let nxt := Nat.min hi (lo + step + 1)
    (lo, nxt) :: scanRanges step hi nxt
  else []
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

/-- Insert a collected array of `.dPrj` pairs into `projAt` in-place. -/
def Hints.insertDPrjsArr (arr : @& Array (ConstRef Address × Address)) (i : Nat)
    (projAt : Std.HashMap (ConstRef Address) Address) :
    Std.HashMap (ConstRef Address) Address :=
  if h : i < arr.size then
    let (r, a) := arr[i]
    insertDPrjsArr arr (i + 1) (projAt.insert r a)
  else projAt
termination_by arr.size - i

/-- Collect `.dPrj` projection-to-address pairs from `records` in parallel chunks
via `Task.spawn` (scanning linearly over `records` instead of iterating every
bucket of a 100k+ entry `Std.HashMap`). -/
def Hints.collectDPrjsPar (workers : Nat) (records : Array (Address × Ixon.Constant)) :
    List (Array (ConstRef Address × Address)) :=
  if workers ≤ 1 || records.size ≤ 2048 then
    [scanDPrjsSlice records 0 records.size (Array.emptyWithCapacity (records.size / 4))]
  else
    let chunk := Nat.max 256 ((records.size + workers - 1) / workers)
    let tasks := (scanRanges (chunk - 1) records.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => scanDPrjsSlice records lo hi (Array.emptyWithCapacity ((hi - lo) / 4))
    tasks.map Task.get

/-- Serial reference `Hints` construction directly from an array of decoded
records: collects all `.dPrj` entries in array order and inserts them into
`Std.HashMap.emptyWithCapacity dprjs.size`. -/
def Hints.ofRecords (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) : Hints :=
  let dprjs := scanDPrjsSlice records 0 records.size (Array.emptyWithCapacity (records.size / 4))
  let projAt := insertDPrjsArr dprjs 0 (Std.HashMap.emptyWithCapacity dprjs.size)
  { projAt, hints }

/-- Parallel `Hints` construction directly from an array of decoded records:
scans `records` in parallel chunks via `Task.spawn` to collect only `.dPrj`
entries (~15% of records), pre-sizes `projAt` to exact capacity `totalPrjs`,
and inserts only the collected `.dPrj` pairs. Proved bit-for-bit equal to
`Hints.ofRecords` (`Hints.ofRecordsPar_eq`) and lookup-equal to `Hints.ofStore`
under unique `.dPrj` keys (`Hints.ofRecordsPar_lookup_eq_of_nodup`). -/
def Hints.ofRecordsPar (workers : Nat) (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) : Hints :=
  let chunks := collectDPrjsPar workers records
  let totalPrjs := chunks.foldl (fun n ch => n + ch.size) 0
  let projAt := chunks.foldl (fun m ch => insertDPrjsArr ch 0 m)
    (Std.HashMap.emptyWithCapacity totalPrjs)
  { projAt, hints }

/-- Parallel `Hints.ofStore` backed by `records`: scans `records` in parallel
via `collectDPrjsPar`, builds `projAt` at exact capacity `totalPrjs`, and
verifies `projAt.size == totalPrjs` in O(1) to certify every `.dPrj` key is
unique (falling back to `Hints.ofStore` only on duplicate `.dPrj` keys).
Proved unconditionally lookup-equal to `Hints.ofStore` whenever `store`
holds the same `Nodup` records (`Hints.ofStorePar_lookup_eq`). -/
def Hints.ofStorePar (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) : Hints :=
  let chunks := collectDPrjsPar workers records
  let totalPrjs := chunks.foldl (fun n ch => n + ch.size) 0
  let projAt := chunks.foldl (fun m ch => insertDPrjsArr ch 0 m)
    (Std.HashMap.emptyWithCapacity totalPrjs)
  if projAt.size == totalPrjs then
    { projAt, hints }
  else
    Hints.ofStore store hints

/-- Canonical `.dPrj` projection-pair list extracted from a record list. -/
def Hints.dPrjList (xs : List (Address × Ixon.Constant)) : List (ConstRef Address × Address) :=
  xs.filterMap fun (a, c) => match c.info with
    | .dPrj p => some (.member p.block p.idx.toNat, a)
    | _ => none

section HintsParProofs

private local instance : LawfulHashable Address where
  hash_eq a b h := by rw [eq_of_beq h]

private local instance : LawfulHashable (ConstRef Address) where
  hash_eq a b h := by rw [eq_of_beq h]

private theorem nodup_of_pairwise_beq_false {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Pairwise (fun a b => (a == b) = false) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, nodup_of_pairwise_beq_false h.2⟩
    have hbf := h.1 x hx
    simp at hbf

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), nodup_of_map f h.2⟩

private theorem hintsScanTake_append {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have hmid : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid]
  have hadd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hadd, List.take_add]

private theorem hintsScanRanges_flatten {α : Type} (l : List α) (step hi lo : Nat) :
    ((Hints.scanRanges step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold Hints.scanRanges
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    rw [hintsScanRanges_flatten l step hi (Nat.min hi (lo + step + 1))]
    exact hintsScanTake_append l (Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩) (Nat.min_le_left _ _)
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem hintsScanRanges_bounds (step hi : Nat) :
    ∀ lo, lo ≤ hi → ∀ p ∈ Hints.scanRanges step hi lo, p.1 ≤ p.2 ∧ p.2 ≤ hi := by
  intro lo hlo p hp
  unfold Hints.scanRanges at hp
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩, Nat.min_le_left _ _⟩
    · exact hintsScanRanges_bounds step hi (Nat.min hi (lo + step + 1)) (Nat.min_le_left _ _) p hrest
  · simp [h] at hp
termination_by lo => hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem scanDPrjsSlice_toList (records : Array (Address × Ixon.Constant))
    (lo hi : Nat) (hhi : hi ≤ records.size) (acc : Array (ConstRef Address × Address)) :
    (Hints.scanDPrjsSlice records lo hi acc).toList =
      acc.toList ++ Hints.dPrjList ((records.toList.drop lo).take (hi - lo)) := by
  unfold Hints.scanDPrjsSlice
  by_cases hlt : lo < hi
  · have hrec : lo < records.size := by omega
    simp only [hlt, hrec, ↓reduceDIte]
    have hSlice : (records.toList.drop lo).take (hi - lo) =
        records[lo] :: (records.toList.drop (lo + 1)).take (hi - (lo + 1)) := by
      have hlen : lo < records.toList.length := by simpa using hrec
      have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
      rw [List.drop_eq_getElem_cons hlen, hsub, List.take_succ_cons]
      rfl
    rw [hSlice]
    rw [scanDPrjsSlice_toList records (lo + 1) hi hhi]
    unfold Hints.dPrjList
    cases hinfo : records[lo].2.info <;> simp [hinfo]
  · simp only [hlt, ↓reduceDIte]
    have h0 : hi - lo = 0 := by omega
    simp [h0, Hints.dPrjList]
termination_by hi - lo

private theorem collectDPrjsPar_flatMap (workers : Nat)
    (records : Array (Address × Ixon.Constant)) :
    (Hints.collectDPrjsPar workers records).flatMap Array.toList =
      Hints.dPrjList records.toList := by
  unfold Hints.collectDPrjsPar
  split
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [scanDPrjsSlice_toList records 0 records.size (Nat.le_refl _)]
    simp [List.take_of_length_le (by simp : records.toList.length ≤ records.size)]
  · dsimp only
    let ranges := Hints.scanRanges (Nat.max 256 ((records.size + workers - 1) / workers) - 1) records.size 0
    have hBnd := hintsScanRanges_bounds (Nat.max 256 ((records.size + workers - 1) / workers) - 1)
      records.size 0 (Nat.zero_le _)
    have hMap : ∀ (rs : List (Nat × Nat)),
        (∀ p ∈ rs, p.1 ≤ p.2 ∧ p.2 ≤ records.size) →
        ((rs.map fun (lo, hi) => Task.spawn fun _ =>
            Hints.scanDPrjsSlice records lo hi (Array.emptyWithCapacity ((hi - lo) / 4))).map
          Task.get).flatMap Array.toList =
        Hints.dPrjList ((rs.map fun (lo, hi) => (records.toList.drop lo).take (hi - lo)).flatten) := by
      intro rs
      induction rs with
      | nil => intro _; simp [Hints.dPrjList]
      | cons p rest ih =>
        intro hb
        rcases p with ⟨lo, hi⟩
        have ⟨_, hhi⟩ := hb (lo, hi) List.mem_cons_self
        have hGet : (Task.spawn fun _ =>
            Hints.scanDPrjsSlice records lo hi (Array.emptyWithCapacity ((hi - lo) / 4))).get =
            Hints.scanDPrjsSlice records lo hi (Array.emptyWithCapacity ((hi - lo) / 4)) := rfl
        simp only [List.map_cons, List.flatMap_cons, hGet, List.flatten_cons]
        rw [scanDPrjsSlice_toList records lo hi hhi, ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
        simp [Hints.dPrjList, List.filterMap_append]
    rw [hMap ranges hBnd, hintsScanRanges_flatten, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp : records.toList.length ≤ records.size)]

private theorem chunks_size_sum_eq (chunks : List (Array (ConstRef Address × Address)))
    (init : Nat) :
    chunks.foldl (fun n ch => n + ch.size) init = init + (chunks.flatMap Array.toList).length := by
  induction chunks generalizing init with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, Array.length_toList]
    rw [ih (init + ch.size)]
    omega

private theorem insertDPrjsArr_eq_foldl (arr : Array (ConstRef Address × Address))
    (i : Nat) (m : Std.HashMap (ConstRef Address) Address) :
    Hints.insertDPrjsArr arr i m =
      (arr.toList.drop i).foldl (fun acc p => acc.insert p.1 p.2) m := by
  unfold Hints.insertDPrjsArr
  by_cases h : i < arr.size
  · simp only [h, ↓reduceDIte]
    have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl
    rw [hdrop, List.foldl_cons]
    exact insertDPrjsArr_eq_foldl arr (i + 1) (m.insert arr[i].1 arr[i].2)
  · simp only [h, ↓reduceDIte]
    have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.foldl_nil]
termination_by arr.size - i

private theorem chunks_insert_eq_foldl (chunks : List (Array (ConstRef Address × Address)))
    (m : Std.HashMap (ConstRef Address) Address) :
    chunks.foldl (fun acc ch => Hints.insertDPrjsArr ch 0 acc) m =
      (chunks.flatMap Array.toList).foldl (fun acc p => acc.insert p.1 p.2) m := by
  induction chunks generalizing m with
  | nil => rfl
  | cons ch rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
    rw [insertDPrjsArr_eq_foldl, List.drop_zero, ih]

private theorem foldl_insert_size_le_and_nodup {α β : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (m : Std.HashMap α β) :
    (xs.foldl (fun acc p => acc.insert p.1 p.2) m).size ≤ m.size + xs.length ∧
    ((xs.foldl (fun acc p => acc.insert p.1 p.2) m).size = m.size + xs.length →
      (xs.map Prod.fst).Nodup ∧ ∀ p ∈ xs, m[p.1]? = none) := by
  induction xs generalizing m with
  | nil => exact ⟨by simp, fun _ => ⟨List.nodup_nil, fun _ h => by cases h⟩⟩
  | cons x rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.map_cons]
    have ⟨hLe, hNd⟩ := ih (m.insert x.1 x.2)
    have hSzIns : (m.insert x.1 x.2).size = if x.1 ∈ m then m.size else m.size + 1 :=
      Std.HashMap.size_insert
    constructor
    · split at hSzIns <;> omega
    · intro hEq
      have hNotMem : x.1 ∉ m := by
        intro hMem
        simp only [hMem, ↓reduceIte] at hSzIns
        omega
      simp only [hNotMem, ↓reduceIte] at hSzIns
      have hRestEq : (rest.foldl (fun acc p => acc.insert p.1 p.2) (m.insert x.1 x.2)).size =
          (m.insert x.1 x.2).size + rest.length := by omega
      have ⟨hRestNd, hRestNone⟩ := hNd hRestEq
      have hxNone : m[x.1]? = none := Std.HashMap.getElem?_eq_none hNotMem
      refine ⟨List.nodup_cons.mpr ⟨?_, hRestNd⟩, ?_⟩
      · intro hIn
        rcases List.mem_map.mp hIn with ⟨p, hpMem, hpKey⟩
        have hpNone := hRestNone p hpMem
        rw [Std.HashMap.getElem?_insert, hpKey] at hpNone
        simp at hpNone
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpRest
        · exact hxNone
        · have hpNone := hRestNone p hpRest
          rw [Std.HashMap.getElem?_insert] at hpNone
          split at hpNone
          · cases hpNone
          · exact hpNone

private theorem foldl_insert_getElem?_eq_some_iff_of_nodup {α β : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (hNd : (xs.map Prod.fst).Nodup)
    (m : Std.HashMap α β) (hDisj : ∀ p ∈ xs, m[p.1]? = none) :
    ∀ k v, (xs.foldl (fun acc p => acc.insert p.1 p.2) m)[k]? = some v ↔
      (k, v) ∈ xs ∨ (k ∉ xs.map Prod.fst ∧ m[k]? = some v) := by
  induction xs generalizing m with
  | nil => intro k v; simp
  | cons x rest ih =>
    rcases x with ⟨xk, xv⟩
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases hNd with ⟨hxNotIn, hRestNd⟩
    have hDisj' : ∀ p ∈ rest, (m.insert xk xv)[p.1]? = none := by
      intro p hp
      have hne : xk ≠ p.1 := fun heq => hxNotIn (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
      have hbf : (xk == p.1) = false := beq_false_of_ne hne
      rw [Std.HashMap.getElem?_insert]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact hDisj p (List.mem_cons_of_mem _ hp)
    intro k v
    simp only [List.foldl_cons, List.mem_cons, List.map_cons, not_or]
    rw [ih hRestNd (m.insert xk xv) hDisj' k v]
    by_cases hkx : k = xk
    · subst hkx
      simp only [hxNotIn, not_false_eq_true, true_and, Std.HashMap.getElem?_insert,
        beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro (hIn | hEq)
        · exact False.elim (hxNotIn (List.mem_map.mpr ⟨(k, v), hIn, rfl⟩))
        · subst hEq; exact Or.inl (Or.inl rfl)
      · rintro ((hEq | hIn) | ⟨hNe, _⟩)
        · right; exact (Prod.mk.inj hEq).2.symm
        · exact False.elim (hxNotIn (List.mem_map.mpr ⟨(k, v), hIn, rfl⟩))
        · exact False.elim (hNe.1 trivial)
    · have hxk : (xk == k) = false := beq_false_of_ne (Ne.symm hkx)
      simp only [Std.HashMap.getElem?_insert, hxk, Bool.false_eq_true, ↓reduceIte,
        hkx, not_false_eq_true, true_and]
      constructor
      · rintro (hIn | hM)
        · exact Or.inl (Or.inr hIn)
        · exact Or.inr hM
      · rintro ((hEq | hIn) | hM)
        · exact False.elim (hkx (Prod.mk.inj hEq).1)
        · exact Or.inl hIn
        · exact Or.inr hM

private theorem foldl_insert_getElem?_perm {α β : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α]
    {l₁ l₂ : List (α × β)} (hPerm : l₁.Perm l₂) (hNd : (l₁.map Prod.fst).Nodup)
    (m₁ m₂ : Std.HashMap α β)
    (hEmpty₁ : ∀ k : α, m₁[k]? = none) (hEmpty₂ : ∀ k : α, m₂[k]? = none) :
    ∀ k : α, (l₁.foldl (fun acc p => acc.insert p.1 p.2) m₁)[k]? =
         (l₂.foldl (fun acc p => acc.insert p.1 p.2) m₂)[k]? := by
  have hNd₂ : (l₂.map Prod.fst).Nodup := (hPerm.map Prod.fst).nodup_iff.mp hNd
  intro k
  have hIff : ∀ v : β,
      (l₁.foldl (fun acc p => acc.insert p.1 p.2) m₁)[k]? = some v ↔
      (l₂.foldl (fun acc p => acc.insert p.1 p.2) m₂)[k]? = some v := by
    intro v
    rw [foldl_insert_getElem?_eq_some_iff_of_nodup l₁ hNd m₁ (fun p _ => hEmpty₁ p.1),
        foldl_insert_getElem?_eq_some_iff_of_nodup l₂ hNd₂ m₂ (fun p _ => hEmpty₂ p.1)]
    simp only [hEmpty₁ k, hEmpty₂ k, reduceCtorEq, and_false, or_false]
    exact hPerm.mem_iff
  cases h1 : (l₁.foldl (fun acc p => acc.insert p.1 p.2) m₁)[k]? with
  | none =>
    cases h2 : (l₂.foldl (fun acc p => acc.insert p.1 p.2) m₂)[k]? with
    | none => rfl
    | some v =>
      have := (hIff v).mpr h2
      rw [h1] at this; cases this
  | some v =>
    exact ((hIff v).mp h1).symm

private theorem ofStore_projAt_eq_foldl (store : RecordStore)
    (hints : Std.HashMap Address Lean.ReducibilityHints) :
    (Hints.ofStore store hints).projAt =
      (Hints.dPrjList store.toList).foldl (fun acc p => acc.insert p.1 p.2)
        (Std.HashMap.emptyWithCapacity (store.size / 2)) := by
  unfold Hints.ofStore
  dsimp only [Id.run, bind, pure]
  rw [Std.HashMap.forIn_eq_forIn_toList]
  have hloop : ∀ (xs : List (Address × Ixon.Constant))
      (m : Std.HashMap (ConstRef Address) Address),
      (forIn (m := Id) xs m fun x s =>
        match x.2.info with
        | .dPrj p => pure (ForInStep.yield (s.insert (.member p.block p.idx.toNat) x.1))
        | _ => pure (ForInStep.yield s)) =
      (Hints.dPrjList xs).foldl (fun acc p => acc.insert p.1 p.2) m := by
    intro xs
    induction xs with
    | nil => intro m; rfl
    | cons x rest ih =>
      intro m
      simp only [List.forIn_cons, Hints.dPrjList, List.filterMap_cons]
      cases hinfo : x.2.info <;> simp only [pure, List.foldl_cons] <;> exact ih _
  exact hloop store.toList (Std.HashMap.emptyWithCapacity (store.size / 2))

private theorem store_toList_perm_of_foldl (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    store.toList.Perm records.toList := by
  have hStoreNdKeys : (store.toList.map Prod.fst).Nodup :=
    nodup_of_pairwise_beq_false (List.pairwise_map.mpr Std.HashMap.distinct_keys_toList)
  have hStoreNd : store.toList.Nodup := nodup_of_map Prod.fst hStoreNdKeys
  have hRecNd : records.toList.Nodup := nodup_of_map Prod.fst hNodup
  rw [List.perm_ext_iff_of_nodup hStoreNd hRecNd]
  intro ⟨a, c⟩
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, hStore a, ← Array.foldl_toList]
  have hFold := foldl_insert_getElem?_eq_some_iff_of_nodup records.toList hNodup
    ({} : RecordStore) (fun _ _ => by simp) a c
  simp only [Std.HashMap.getElem?_empty, reduceCtorEq, and_false, or_false] at hFold
  exact hFold

end HintsParProofs

/-- Exact structural equality between `Hints.ofRecordsPar` and `Hints.ofRecords`
(identical initial capacity, identical `.dPrj` insertions in identical order,
zero hypotheses). -/
theorem Hints.ofRecordsPar_eq (workers : Nat)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) :
    Hints.ofRecordsPar workers records hints = Hints.ofRecords records hints := by
  unfold Hints.ofRecordsPar Hints.ofRecords
  dsimp only
  congr 1
  rw [chunks_insert_eq_foldl, insertDPrjsArr_eq_foldl, List.drop_zero]
  have hScan : (Hints.scanDPrjsSlice records 0 records.size
      (Array.emptyWithCapacity (records.size / 4))).toList = Hints.dPrjList records.toList := by
    rw [scanDPrjsSlice_toList records 0 records.size (Nat.le_refl _)]
    simp [List.take_of_length_le (by simp : records.toList.length ≤ records.size)]
  have hCap : (Hints.collectDPrjsPar workers records).foldl (fun n ch => n + ch.size) 0 =
      (Hints.scanDPrjsSlice records 0 records.size
        (Array.emptyWithCapacity (records.size / 4))).size := by
    rw [chunks_size_sum_eq, Nat.zero_add, collectDPrjsPar_flatMap, ← hScan, Array.length_toList]
  rw [collectDPrjsPar_flatMap, hScan, hCap]

theorem Hints.ofRecordsPar_hints_eq (workers : Nat)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) :
    (Hints.ofRecordsPar workers records hints).hints = hints := rfl

theorem Hints.ofStorePar_hints_eq (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints) :
    (Hints.ofStorePar workers store records hints).hints = hints := by
  unfold Hints.ofStorePar
  dsimp only
  split <;> rfl

/-- When `records` has `Nodup` addresses, matches `store`, and has unique `.dPrj`
keys (`(Hints.dPrjList records.toList).map Prod.fst` is `Nodup`),
`Hints.ofRecordsPar` agrees with `Hints.ofStore` on every `projAt` lookup. -/
theorem Hints.ofRecordsPar_projAt_eq_of_nodup (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints)
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup)
    (hPrjNodup : ((Hints.dPrjList records.toList).map Prod.fst).Nodup) :
    ∀ r : ConstRef Address, (Hints.ofRecordsPar workers records hints).projAt[r]? =
         (Hints.ofStore store hints).projAt[r]? := by
  unfold Hints.ofRecordsPar
  dsimp only
  rw [chunks_insert_eq_foldl, collectDPrjsPar_flatMap, ofStore_projAt_eq_foldl]
  have hPerm : (Hints.dPrjList records.toList).Perm (Hints.dPrjList store.toList) :=
    (store_toList_perm_of_foldl store records hStore hNodup).symm.filterMap _
  exact foldl_insert_getElem?_perm hPerm hPrjNodup _ _ (fun _ => by simp) (fun _ => by simp)

theorem Hints.ofRecordsPar_lookup_eq_of_nodup (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints)
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup)
    (hPrjNodup : ((Hints.dPrjList records.toList).map Prod.fst).Nodup) :
    (Hints.ofRecordsPar workers records hints).lookup =
      (Hints.ofStore store hints).lookup := by
  funext r
  unfold Hints.lookup
  rw [Hints.ofRecordsPar_projAt_eq_of_nodup workers store records hints hStore hNodup hPrjNodup r]
  rfl

theorem Hints.ofRecords_lookup_eq_of_nodup (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints)
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup)
    (hPrjNodup : ((Hints.dPrjList records.toList).map Prod.fst).Nodup) :
    (Hints.ofRecords records hints).lookup = (Hints.ofStore store hints).lookup := by
  rw [← Hints.ofRecordsPar_eq 1 records hints]
  exact Hints.ofRecordsPar_lookup_eq_of_nodup 1 store records hints hStore hNodup hPrjNodup

/-- Unconditional `projAt` lookup equality between `Hints.ofStorePar` and
`Hints.ofStore`: the O(1) `projAt.size == totalPrjs` check certifies `.dPrj`
key uniqueness without any extra hypothesis, falling back to `Hints.ofStore`
only if duplicate `.dPrj` keys exist. -/
theorem Hints.ofStorePar_projAt_eq (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints)
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    ∀ r : ConstRef Address, (Hints.ofStorePar workers store records hints).projAt[r]? =
         (Hints.ofStore store hints).projAt[r]? := by
  unfold Hints.ofStorePar
  dsimp only
  split
  · next hEqSz =>
    have hPrjNodup : ((Hints.dPrjList records.toList).map Prod.fst).Nodup := by
      have h1 := beq_iff_eq.mp hEqSz
      rw [chunks_size_sum_eq, Nat.zero_add, collectDPrjsPar_flatMap] at h1
      rw [chunks_insert_eq_foldl, collectDPrjsPar_flatMap] at h1
      let m0 : Std.HashMap (ConstRef Address) Address :=
        Std.HashMap.emptyWithCapacity (Hints.dPrjList records.toList).length
      have hEmptySz : m0.size = 0 := Std.HashMap.size_emptyWithCapacity
      exact ((foldl_insert_size_le_and_nodup (Hints.dPrjList records.toList) m0).2 (by rw [hEmptySz, Nat.zero_add]; exact h1)).1
    exact Hints.ofRecordsPar_projAt_eq_of_nodup workers store records hints hStore hNodup hPrjNodup
  · intro _; rfl

/-- Unconditional `Hints.lookup` equality between `Hints.ofStorePar` and
`Hints.ofStore` (certified by the O(1) `projAt.size == totalPrjs` check). -/
theorem Hints.ofStorePar_lookup_eq (workers : Nat) (store : RecordStore)
    (records : Array (Address × Ixon.Constant))
    (hints : Std.HashMap Address Lean.ReducibilityHints)
    (hStore : ∀ a : Address, store[a]? = (records.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[a]?)
    (hNodup : (records.toList.map Prod.fst).Nodup) :
    (Hints.ofStorePar workers store records hints).lookup =
      (Hints.ofStore store hints).lookup := by
  funext r
  unfold Hints.lookup
  rw [Hints.ofStorePar_projAt_eq workers store records hints hStore hNodup r,
      Hints.ofStorePar_hints_eq]
  rfl

/-! ## Rows -/
structure Row where
  address : Address
  names : Array String
  kind : String
  outcome : String
  reason : String
  micros : Nat
  readMicros : Nat := 0

def Row.json (row : Row) : Lean.Json := Lean.Json.mkObj [
  ("address", Lean.toJson (toString row.address)), ("names", Lean.toJson row.names),
  ("kind", Lean.toJson row.kind), ("outcome", Lean.toJson row.outcome),
  ("reason", Lean.toJson row.reason), ("micros", Lean.toJson row.micros),
  ("readMicros", Lean.toJson row.readMicros)]

/-- `row.json.compress`, written out without building the `Json` value (keys
in `Json`'s sorted order). `kernel-record-check` checks the two agree. -/
def Row.jsonLine (row : Row) : String :=
  let namesStr := String.intercalate "," (row.names.toList.map Lean.Json.renderString)
  "{\"address\":\"" ++ toString row.address ++
    "\",\"kind\":" ++ Lean.Json.renderString row.kind ++
    ",\"micros\":" ++ toString row.micros ++
    ",\"names\":[" ++ namesStr ++
    "],\"outcome\":" ++ Lean.Json.renderString row.outcome ++
    ",\"readMicros\":" ++ toString row.readMicros ++
    ",\"reason\":" ++ Lean.Json.renderString row.reason ++ "}"

/-- A field of `/proc/self/status` in kB (Linux only; 0 elsewhere). -/
def statusKb (field : String) : IO Nat := do
  let status ← (IO.FS.readFile "/proc/self/status" |>.toBaseIO)
  let some line := status.toOption.bind fun text => text.splitOn "\n" |>.find? (·.startsWith field)
    | return 0
  return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!

/-! ## The run -/

/-- Pre-sized `keysOf` for `.anon` mode that resolves each record address once. -/
def fastKeysOf (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) : Keys .anon store roles :=
  let init : Keys .anon store roles :=
    { byAddress := Std.HashMap.emptyWithCapacity records.size
      address := Std.HashMap.emptyWithCapacity records.size
      byAddress_sound := by intro a k hk; simp at hk
      address_sound := by intro r a hr; simp at hr }
  records.foldl (init := init) fun k (a, _) =>
    match h : resolve store a with
    | none => k
    | some r =>
      let k := k.withAddress r a h
      let key : CName .anon := match roles.names[r]? with
        | some k => k
        | none => .id a
      have hKey : keyOfAddress store roles a = some key := by
        dsimp only [key]
        simp only [keyOfAddress, h, bind, Option.bind, Ix.Kernel.Mode.addressId?, Option.map]
        cases roles.names[r]? <;> rfl
      k.withKey a key hKey

/-- Dependency edges from pre-computed `(address, nat, str)` literal-kind flags. -/
def literalEdgesOfFlags (roles : Std.HashMap (ConstRef Address) (CName md))
    (flags : Array (Address × Bool × Bool)) : Std.HashMap Address (Array Address) := Id.run do
  let byName : Std.HashMap (CName md) Address := roles.fold (fun m r n => m.insert n r.block) {}
  let targets (names : List (CName md)) : Array Address :=
    names.foldl (fun acc n => match byName[n]? with
      | some a => if acc.contains a then acc else acc.push a
      | none => acc) #[]
  let natTargets := targets natLitSupportNames
  let strTargets := targets strLitSupportNames
  let mut out : Std.HashMap Address (Array Address) := {}
  for (a, nat, str) in flags do
    let ts := (if str then strTargets else if nat then natTargets else #[]).filter (· != a)
    unless ts.isEmpty do out := out.insert a ts
  return out

/-- What an environment-check run reads: the store, the reader context and the order. -/
structure Setup where
  store : RecordStore
  cx : Ctx .anon
  extra : Std.HashMap Address (Array Address)
  ordered : Array Address
  /-- the role table the setup reads under -/
  table : Ix.Kernel.RoleTable := default
  /-- the table's evidence, resolved against the prelude's reading state
  (a theorem's value reads the same at every state: the projection rewrite
  applies only to projection functions) -/
  evidence : Ix.Kernel.Evidences .anon := []

/-- The store backed by the prelude's records, the reader context, and the
order (the prelude's owners first). A store of record skeletons
(`CheckIxeStream`) passes `literals`: for every record of the store, a record
with the same literal kinds (`literalKinds`), from which the literal edges
are computed instead of from the store.

The recursor index keeps, for each motive of a block, the first record it files
there (`buildIndex`), so the records are indexed in a fixed order: the store's
in address order, those `late` marks after the others (the annotator's IxVM
model records, which must not displace the environment's recursor of an
alpha-equivalent block), then the prelude's records the store lacks. -/
def setup (store : RecordStore) (blobs : Address → Option ByteArray)
    (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (literals : Option (Array (Address × Ixon.Constant)) := none)
    (literalFlags : Option (Array (Address × Bool × Bool)) := none)
    (late : Address → Bool := fun _ => false) : Setup := Id.run do
  let inputs := store.toArray.qsort (fun x y => x.1.cmpBytes y.1 == .lt)
  let mut store := store
  let mut added : Array (Address × Ixon.Constant) := #[]
  for (a, c) in pre.records do
    unless store.contains a do
      store := store.insert a c
      added := added.push (a, c)
  let records := inputs.filter (!late ·.1) ++ inputs.filter (late ·.1) ++ added
  let blobs' : Address → Option ByteArray := fun a =>
    blobs a <|> (pre.blobs.find? (·.1 == a)).map (·.2)
  -- the evidence records back the reader's store only: they are not records
  -- of the run (not ordered, not checked)
  let evidence : Std.HashMap Address Ixon.Constant := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let look : Address → Option Ixon.Constant := fun a => store[a]? <|> evidence[a]?
  let indexed := records.filter fun (_, c) => !(recursorMembers c).isEmpty
  let roles := bindingsOf look t
  let cx : Ctx .anon :=
    { store := look, blob := blobs', roles, index := buildIndex look indexed, hint,
      reconstruct := Ix.Kernel.Admission.projectionAddress Address.blake3 look,
      keys := fastKeysOf look roles records }
  let litEdges := match literalFlags with
    | some fs =>
      let allFlags := added.foldl (fun acc (a, c) =>
        let (nat, str) := literalKinds c
        if nat || str then acc.push (a, nat, str) else acc) fs
      literalEdgesOfFlags roles.names allFlags
    | none =>
      let literalRecords := match literals with
        | some ls => ls ++ added
        | none => records
      literalEdges roles.names literalRecords
  let extra := mergeEdges (groundEdges roles.names) litEdges
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := owner a c
    if acc.contains o then acc else acc.push o) #[]
  return ⟨store, cx, extra, order store extra first, t, evidenceOf cx pre.state t⟩

/-- The outcome of one check loop over `addresses` (in order): the final
step state, the outcome and first-cause counts, and every failed or blocked
record with its root. -/
structure LoopOutcome (κ : Type) where
  checker : κ
  counts : Std.HashMap String Nat := {}
  reasons : Std.HashMap String Nat := {}
  failed : Std.HashMap Address Address := {}
  /-- Tier records deferred during the loop when `skipTierExec` is true:
  `(address, kind, deps, readMicros)` in encounter order. -/
  deferredTier : Array (Address × String × Array Address × Nat) := #[]

/-- The outcome of an environment-check run with the per-record step. -/
abbrev Outcome := LoopOutcome (Checker .anon)

/-- What the check loop needs to know about a record besides its reading:
its kind, the recursor records read with it, and the record owners it
depends on (computed only for a record that reads). -/
structure RecordView where
  kind : String
  recs : Array Address
  deps : Unit → Array Address

/-- A record's view in a check setup. -/
def Setup.view (s : Setup) (address : Address) : Option RecordView := do
  let source ← s.store[address]?
  pure { kind := kindOf source, recs := recursorRecords s.cx.index address,
         deps := fun _ => dependencies s.store s.cx.index s.extra address source }

/-! ## The typing tier

The drivers' half of `Ix.Kernel.Admission.checkBytesTiered`: a tier record
(`Admission.isTierInfo`: a partial or unsafe definition or block, an unsafe
opaque or axiom) is read by the tier reader (`Admission.readTierRecord`) at
its turn and deferred; after the logical loop, the deferred records are
checked by the tier fold's step (`Tier.checkDeclC`), staged as the tier fold
stages them (`Tier.staged`: partial blocks, then unsafe opaques at the
logical view, then the rest), from the final step state's index, each at the
index the ones before it extended, a failure rolled back. A tier record that depends
on a failed record is blocked; a logical record that names a deferred tier
record is declined (`fence: …`). A typed row's outcome is `typed`, its reason
the safety (`partial`, `unsafe`); a tier failure declines, `tier (<safety>): …`. -/

/-- What a check loop needs to run the typing tier: a record's tier
declaration, read at its turn (`none`: not a tier record), and the index of
the step state's environment. -/
structure TierHook (σ κ : Type) (md : Ix.Kernel.Mode := .anon) where
  read : σ → Address → Option (Except ReadError (Ix.Kernel.Tier.TierDecl md))
  index : κ → Ix.Kernel.FEnv md
  /-- optional known set of tier record addresses; when `some`, only these
  addresses are queried via `read` -/
  tierAddresses : Option (Std.HashSet Address) := none

/-- A tier record's declaration, read against `cx` (`none`: not a tier record). -/
def readTierAt (cx : Ctx md) (address : Address) (source : Ixon.Constant) :
    Option (Except ReadError (Ix.Kernel.Tier.TierDecl md)) :=
  if Ix.Kernel.Admission.isTierInfo source.info then
    some <| match Ix.Kernel.Admission.readTierRecord cx address source with
      | .ok (some d) => .ok d
      | .ok none => .error (.malformed "a tier record without a declaration")
      | .error e => .error e
  else none

/-- One tier declaration at `fe`, with `fe₀` the logical view (the index before
any tier constant); a failure leaves the index as it was (rebuilt from its
environment, as `Checker.step` rolls back). -/
def stepTier (fe₀ fe : Ix.Kernel.FEnv md) (d : Ix.Kernel.Tier.TierDecl md)
    (core : Ix.Kernel.Cached.CoreConfig := {}) :
    Ix.Kernel.FEnv md × Option (Ix.Kernel.CheckError md) :=
  let before := fe.env
  match Ix.Kernel.Tier.checkDeclC fe₀ fe d core with
  | .ok (fe', _) => (fe', none)
  | .error e => (Ix.Kernel.mkFEnv before, some e)

/-- A tier declaration's safety. -/
def tierSafety (d : Ix.Kernel.Tier.TierDecl md) : Ix.Kernel.Tier.Safety := d.safety

/-- Deferred tier records in the tier fold's staged order (`Tier.staged`):
partial blocks, then unsafe opaques, then unsafe blocks and axioms, each in
the order they came. -/
def stageDeferred {α : Type} (decl : α → Ix.Kernel.Tier.TierDecl md) (xs : Array α) : Array α :=
  xs.filter (fun x => (decl x).stage == 0) ++ xs.filter (fun x => (decl x).stage == 1) ++
    xs.filter (fun x => (decl x).stage == 2)

/-- A tier failure's outcome and reason: always a decline (IxCK cannot tell an
ill-typed tier declaration from one that types only by unfolding a tier
definition), the checker's message under `tier (<safety>)`. -/
def tierOutcome (s : Ix.Kernel.Tier.Safety) (e : Ix.Kernel.CheckError md)
    (spell : Ix.Kernel.Key md → String := toString) : String × String :=
  ("decline", s!"tier ({s.word}): {(checkOutcome e spell).2}")

/-- The per-record step as the check loop's step: install and check the
record's declarations (`Checker.steps`). -/
def Checker.stepRecord (ev : Ix.Kernel.Evidences md) (c : Checker md) (_ : Address) (rd : Read md) :
    Checker md × Option (Ix.Kernel.CheckError md) :=
  c.steps ev rd.decls

/-- `Checker.stepRecord` with `allowUserAxioms` threaded to `Checker.steps`. -/
def Checker.stepRecordWithUserAxioms (ev : Ix.Kernel.Evidences md) (allowUserAxioms : Bool)
    (c : Checker md) (_ : Address) (rd : Read md) :
    Checker md × Option (Ix.Kernel.CheckError md) :=
  c.steps ev rd.decls allowUserAxioms

/-- Run `body` over `xs` from index `i`, threading `s`. A self tail call in
`IO`, which the compiler emits as a loop. `checkLoopWith`'s loops over the
records were `for` loops that compiled to the generic array loop with the
monad passed as a value (not specialised to `IO`), whose binds go through
closures and kept two native frames per record: Init+Std's 98,000 records
overflowed a 16 MiB stack. -/
def forArrayIO {β α : Type} (xs : Array β) (body : α → β → IO α) (i : Nat) (s : α) : IO α :=
  if h : i < xs.size then do
    let s ← body s xs[i]
    forArrayIO xs body (i + 1) s
  else pure s
termination_by xs.size - i

/-- The variables `checkLoopWith`'s record loop threads. -/
structure LoopVars (κ : Type) (md : Ix.Kernel.Mode) where
  out : LoopOutcome κ
  consumed : Std.HashSet Address := {}
  /-- the tier records, deferred in order: address, view, declaration,
  dependencies, reading time -/
  deferred : Array (Address × RecordView × Ix.Kernel.Tier.TierDecl md × Array Address × Nat) := #[]
  deferredSet : Std.HashSet Address := {}
  index : Nat := 0

/-- Check `addresses` in order, continuing past failures; each row is passed
to `emit`. The records' views and readings come from `view` and `read`; the
reading state `σ` is threaded through `commit` after every reading that
succeeds. A record that reads, depends on no failed record and is not
skipped goes to `step`, which threads the step state `κ` and returns the
record's failure, if any (`Checker.stepRecord` for the per-record check;
`CheckIxePool` installs in one pass and replays in another). `before` and
`after` run around each step (the watchdog's hooks); `onRead` sees every
reading (the persistent read cache records them); `spell` spells the keys of
a checker failure's reason (`kernel-check-ixe` passes the `.meta` renderer,
`Reader.spellWith`, over the `.ixe`'s display table). With `tier`, the tier
records are deferred and checked by the typing tier after the loop
(`TierHook`); without it, the logical reader declines them, as before. -/
def checkLoopWith {σ κ : Type} [Inhabited κ] (view : Address → Option RecordView)
    (read : σ → Address → Except ReadError (Read md)) (commit : σ → Address → Read md → σ) (init : σ)
    (step : κ → Address → Read md → κ × Option (Ix.Kernel.CheckError md)) (start : κ)
    (names : Address → Array String)
    (addresses : Array Address) (skip : Std.HashSet String)
    (emit : Row → IO Unit) (before : Address → IO Unit := fun _ => pure ())
    (after : IO Unit := pure ()) (progress : Nat → LoopOutcome κ → IO Unit := fun _ _ => pure ())
    (onRead : Address → Except ReadError (Read md) → Nat → IO Unit := fun _ _ _ => pure ())
    (spell : Ix.Kernel.Key md → String := toString)
    (tier : Option (TierHook σ κ md) := none)
    (onView : Address → RecordView → IO Unit := fun _ _ => pure ())
    (core : Ix.Kernel.Cached.CoreConfig := {})
    (skipTierExec : Bool := false) :
    IO (LoopOutcome κ) := do
  -- the reading state and the step state live in references of the loop's
  -- own, not in its threaded variables: those are held while the body runs,
  -- so `commit` and `step` would see them shared and copy what they update
  let state ← IO.mkRef init
  let stepper ← IO.mkRef start
  -- one record: the body of the record loop, its variables threaded through
  -- `forArrayIO` (a loop in the emitted C; see there)
  let recordStep : LoopVars κ md → Address → IO (LoopVars κ md) := fun vars address => do
    let mut out := vars.out
    let mut consumed := vars.consumed
    let mut deferred := vars.deferred
    let mut deferredSet := vars.deferredSet
    let mut index := vars.index
    index := index + 1
    progress index out
    if consumed.contains address then return { out, consumed, deferred, deferredSet, index }
    let some v := view address | return { out, consumed, deferred, deferredSet, index }
    let recs := v.recs
    let rowsFor (outcome reason : String) (micros readMicros : Nat) : Array Row :=
      #[⟨address, names address, v.kind, outcome, reason, micros, readMicros⟩] ++
        recs.map fun r => ⟨r, names r, "recursor", outcome, reason, micros, readMicros⟩
    for r in recs do consumed := consumed.insert r
    let r0 ← IO.monoNanosNow
    let st ← state.get
    -- a tier record: read by the tier reader and deferred
    let tr? ← IO.lazyPure fun _ => tier.bind fun th =>
      match th.tierAddresses with
      | some ta => if !ta.isEmpty && ta.contains address then th.read st address else none
      | none => th.read st address
    if let some tr := tr? then
      let readMicros := ((← IO.monoNanosNow) - r0) / 1000
      match tr with
      | .error e =>
        onView address v
        let (outcome, reason) := readOutcome e
        for row in rowsFor outcome reason 0 readMicros do
          out := { out with failed := out.failed.insert row.address row.address,
                            counts := out.counts.insert outcome (out.counts.getD outcome 0 + 1) }
          emit row
        out := { out with reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
      | .ok d =>
        let deps := v.deps ()
        let v := { v with deps := fun _ => deps }
        onView address v
        match if out.failed.isEmpty then none else deps.find? out.failed.contains with
        | some blocker =>
          let root := out.failed.getD blocker blocker
          for row in rowsFor "blocked" (toString root) 0 readMicros do
            out := { out with failed := out.failed.insert row.address root,
                              counts := out.counts.insert "blocked" (out.counts.getD "blocked" 0 + 1) }
            emit row
        | none =>
          deferred := deferred.push (address, v, d, deps, readMicros)
          deferredSet := deferredSet.insert address
      return { out, consumed, deferred, deferredSet, index }
    let reading ← IO.lazyPure fun _ => read st address
    let readMicros := ((← IO.monoNanosNow) - r0) / 1000
    onRead address reading readMicros
    match reading with
    | .error e =>
      onView address v
      let (outcome, reason) := readOutcome e
      for row in rowsFor outcome reason 0 readMicros do
        out := { out with failed := out.failed.insert row.address row.address,
                          counts := out.counts.insert outcome (out.counts.getD outcome 0 + 1) }
        emit row
      out := { out with reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
    | .ok rd =>
      -- the reader's state learns from every record it reads; what a failed
      -- record taught is read only by its dependents, which are blocked
      state.modify (commit · address rd)
      let (v, deps) :=
        if out.failed.isEmpty && deferredSet.isEmpty then (v, #[])
        else let d := v.deps (); ({ v with deps := fun _ => d }, d)
      onView address v
      match if out.failed.isEmpty then none else deps.find? out.failed.contains with
      | some blocker =>
        let root := out.failed.getD blocker blocker
        for row in rowsFor "blocked" (toString root) 0 readMicros do
          out := { out with failed := out.failed.insert row.address root,
                            counts := out.counts.insert "blocked" (out.counts.getD "blocked" 0 + 1) }
          emit row
      | none =>
        -- the fence: a logical record that names a tier record
        if let some t := if deferredSet.isEmpty then none else deps.find? deferredSet.contains then
          let reason := s!"fence: names the tier record {t}"
          for row in rowsFor "decline" reason 0 readMicros do
            out := { out with failed := out.failed.insert row.address row.address,
                              counts := out.counts.insert "decline" (out.counts.getD "decline" 0 + 1) }
            emit row
          out := { out with reasons := out.reasons.insert "fence" (out.reasons.getD "fence" 0 + 1) }
          return { out, consumed, deferred, deferredSet, index }
        if !skip.isEmpty && skip.contains (toString address) then
          let reason := "check-ixe: skipped: exceeded the watchdog's limits on an earlier run"
          for row in rowsFor "decline" reason 0 readMicros do
            out := { out with failed := out.failed.insert row.address row.address,
                              counts := out.counts.insert "decline" (out.counts.getD "decline" 0 + 1) }
            emit row
          out := { out with reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
          return { out, consumed, deferred, deferredSet, index }
        before address
        let t0 ← IO.monoNanosNow
        let checker ← stepper.modifyGet fun c => (c, default)
        let (checker, err) ← IO.lazyPure fun _ => step checker address rd
        let micros := ((← IO.monoNanosNow) - t0) / 1000
        after
        stepper.set checker
        match err with
        | none =>
          for row in rowsFor "accept" "" micros readMicros do
            out := { out with counts := out.counts.insert "accept" (out.counts.getD "accept" 0 + 1) }
            emit row
        | some e =>
          let (outcome, reason) := checkOutcome e spell
          for row in rowsFor outcome reason micros readMicros do
            out := { out with failed := out.failed.insert row.address row.address,
                              counts := out.counts.insert outcome (out.counts.getD outcome 0 + 1) }
            emit row
          out := { out with reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
    return { out, consumed, deferred, deferredSet, index }
  let vars ← forArrayIO addresses recordStep 0 { out := { checker := default } }
  let mut out := vars.out
  let deferred := vars.deferred
  let checker ← stepper.get
  -- the typing tier, staged, from the final step state's index (also the
  -- logical view of the unsafe opaques)
  if skipTierExec then
    let deferredTier := deferred.map fun (address, v, _, deps, readMicros) =>
      (address, v.kind, deps, readMicros)
    return { out with checker := checker, deferredTier }
  if let some th := tier then
    unless deferred.isEmpty do
      let logical := th.index checker
      let fe ← IO.mkRef logical
      out ← forArrayIO (stageDeferred (·.2.2.1) deferred)
        (fun out (address, v, d, deps, readMicros) => do
        let mut out := out
        let row (outcome reason : String) (micros : Nat) : Row :=
          ⟨address, names address, v.kind, outcome, reason, micros, readMicros⟩
        match if out.failed.isEmpty then none else deps.find? out.failed.contains with
        | some blocker =>
          let root := out.failed.getD blocker blocker
          out := { out with failed := out.failed.insert address root,
                            counts := out.counts.insert "blocked" (out.counts.getD "blocked" 0 + 1) }
          emit (row "blocked" (toString root) 0)
        | none =>
          let t0 ← IO.monoNanosNow
          let fe₀ ← fe.modifyGet fun x => (x, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty)
          let (fe₁, err) ← IO.lazyPure fun _ => stepTier logical fe₀ d core
          fe.set fe₁
          let micros := ((← IO.monoNanosNow) - t0) / 1000
          match err with
          | none =>
            out := { out with counts := out.counts.insert "typed" (out.counts.getD "typed" 0 + 1) }
            emit (row "typed" (tierSafety d).word micros)
          | some e =>
            let (outcome, reason) := tierOutcome (tierSafety d) e spell
            out := { out with failed := out.failed.insert address address,
                              counts := out.counts.insert outcome (out.counts.getD outcome 0 + 1),
                              reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
            emit (row outcome reason micros)
        return out) 0 out
  return { out with checker := checker }

/-- A record of a check setup, read by the reader at the state `st`. -/
def Setup.read (s : Setup) (st : State .anon) (address : Address) : Except ReadError (Read .anon) :=
  match s.store[address]? with
  | some source => readRecord s.cx st address source
  | none => .error (.malformed "record is missing")

/-- What a check loop reads from: the records' views, their readings, and
the reading state, whose initial value `init` builds on the loop's own
thread. -/
structure LoopSource (σ : Type) (md : Ix.Kernel.Mode := .anon) where
  view : Address → Option RecordView
  read : σ → Address → Except ReadError (Read md)
  commit : σ → Address → Read md → σ
  init : IO σ
  /-- the tier reader (`TierHook.read`), if the source runs the typing tier -/
  tier : Option (σ → Address → Option (Except ReadError (Ix.Kernel.Tier.TierDecl md))) := none
  /-- optional known set of tier record addresses -/
  tierAddresses : Option (Std.HashSet Address) := none

/-- A record of a check setup, read by the tier reader if it is a tier record. -/
def Setup.tierRead (s : Setup) (address : Address) :
    Option (Except ReadError (Ix.Kernel.Tier.TierDecl .anon)) :=
  match s.store[address]? with
  | some source => readTierAt s.cx address source
  | none => none

/-- A check setup as a loop source: every record read from the setup's store,
a tier record by the tier reader. -/
def Setup.source (s : Setup) : LoopSource (State .anon) :=
  let ta := s.store.fold (fun acc a c =>
    if Ix.Kernel.Admission.isTierInfo c.info then acc.insert a else acc) {}
  { view := s.view, read := s.read, commit := fun st _ rd => st.commit rd, init := pure {},
    tier := some fun _ a => s.tierRead a, tierAddresses := some ta }

/-- The per-record check's tier hook over a source's tier reader. -/
def LoopSource.tierHook (src : LoopSource σ md) : Option (TierHook σ (Checker md) md) :=
  src.tier.map fun r => { read := r, index := (·.fe), tierAddresses := src.tierAddresses }

/-- `checkLoopWith` over a check setup with the per-record step: each record
is read by the reader at the state the records before it left; with `tier`,
the tier records are checked by the typing tier after the loop. -/
def checkLoop (s : Setup) (names : Address → Array String)
    (addresses : Array Address) (skip : Std.HashSet String)
    (emit : Row → IO Unit) (before : Address → IO Unit := fun _ => pure ())
    (after : IO Unit := pure ()) (progress : Nat → Outcome → IO Unit := fun _ _ => pure ())
    (onRead : Address → Except ReadError (Read .anon) → Nat → IO Unit := fun _ _ _ => pure ())
    (tier : Bool := false) :
    IO Outcome :=
  checkLoopWith s.view s.read (fun st _ rd => st.commit rd) {} (Checker.stepRecord s.evidence) {}
    names addresses skip emit before after progress onRead
    (tier := if tier then s.source.tierHook else none)

/-- Names by owning record, for reporting only (at most three). -/
def reportNames (env : Ixon.Env) (store : RecordStore) : Std.HashMap Address (Array String) := Id.run do
  let mut names : Std.HashMap Address (Array String) := Std.HashMap.emptyWithCapacity store.size
  for (name, named) in env.named do
    let root := match store[named.addr]? with
      | some source => owner named.addr source
      | none => named.addr
    let current := names.getD root #[]
    if current.size < 3 then names := names.insert root (current.push (toString name))
  return names

end Benchmarks.Kernel.CheckIxeStep
