module

public import Ix.HostAdmission
public import Ix.KernelCheck.Stream
import Ix.KernelCheck.PhaseAPar
import all Init.Util
import all IxCK.Ixon.Types.Kinds

/-! # Single-Pass Certified Whole-Artifact Admission (`Ix.KernelCheck.WholeFast`)

Eliminates redundant multi-pass `B2M16` authentication (`3× → 1×`), redundant
`.ixe` constant decoding (`6× → 1×`), redundant sequential `readStream`
(`2× → 1×`, parallelized across workers), and unmarked Phase-B execution in
`ixck check` while constructing the **exact same kernel-verified**
`Ix.HostAdmission.Checked statement artifact limits` (with genuine
`Artifact.Receipt` / `Artifact.TierReceipt` and `statementOf` equality proof,
zero `sorry`, zero custom axioms, zero unsafe coercions). -/

public section

namespace Ix.KernelCheck.WholeFast

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader Ix.RoleBinding
open Benchmarks.Kernel.CheckIxeStep

-- Lean v4.37.1 requires a closed `Nonempty` witness for `unsafe Runtime.markPersistent`.
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

/-! ## O(1) Pointer-First Equality & Helpers -/

@[expose, inline] def byteArrayEqPtr (a b : ByteArray) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => by subst h; simp)

theorem byteArrayEqPtr_eq (a b : ByteArray) : byteArrayEqPtr a b = decide (a = b) := rfl

theorem byteArray_eq_of_eqPtr {a b : ByteArray} (h : byteArrayEqPtr a b = true) : a = b :=
  of_decide_eq_true (byteArrayEqPtr_eq a b ▸ h)

/-- Decidable equality witness for `Admission.Limits` (without modifying `IxCK`). -/
def limitsEq (a b : Limits) : Option (PLift (a = b)) :=
  match a, b with
  | ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
    if h1 : a1 = b1 then if h2 : a2 = b2 then if h3 : a3 = b3 then if h4 : a4 = b4 then
    if h5 : a5 = b5 then if h6 : a6 = b6 then if h7 : a7 = b7 then if h8 : a8 = b8 then
      some ⟨by subst h1 h2 h3 h4 h5 h6 h7 h8; rfl⟩
    else none else none else none else none else none else none else none else none

private def markPersistentAny {α : Type} (x : α) : BaseIO Unit := do
  let _ ← unsafe Runtime.markPersistent x
  pure ()

private def runPar {α : Type} (workers : Nat) (f : Unit → α) : Task α :=
  if workers > 1 then Task.spawn f else Task.pure (f ())

private theorem runPar_get {α : Type} (workers : Nat) (f : Unit → α) :
    (runPar workers f).get = f () := by
  unfold runPar
  split <;> rfl

private def chunksOfList {α : Type} (c : Nat) : List α → List (List α)
  | [] => []
  | a :: l => (a :: l.take c) :: chunksOfList c (l.drop c)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem chunksOfList_flatten {α : Type} (c : Nat) :
    ∀ (l : List α), (chunksOfList c l).flatten = l
  | [] => by simp [chunksOfList]
  | a :: l => by
    rw [chunksOfList, List.flatten_cons, chunksOfList_flatten c (l.drop c),
      List.cons_append, List.take_append_drop]
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

private theorem spawn_get_eq {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private def findSomeParList {α β : Type} (workers : Nat) (f : α → Option β) (xs : List α) : Option β :=
  if workers ≤ 1 || xs.length ≤ 512 then
    xs.findSome? f
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c => Task.spawn fun _ => c.findSome? f
    tasks.findSome? Task.get

private theorem findSome?_append_eq {α β : Type} (f : α → Option β) :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).findSome? f = (l₁.findSome? f).or (l₂.findSome? f)
  | [], _ => rfl
  | a :: rest, l₂ => by
    simp only [List.cons_append, List.findSome?_cons]
    cases f a with
    | none => exact findSome?_append_eq f rest l₂
    | some b => rfl

private theorem findSome?_flatten_eq {α β : Type} (f : α → Option β) :
    ∀ (cs : List (List α)), (cs.map (·.findSome? f)).findSome? id = cs.flatten.findSome? f
  | [] => rfl
  | c :: rest => by
    rw [List.map_cons, List.findSome?_cons, List.flatten_cons, findSome?_append_eq]
    cases hc : c.findSome? f with
    | none => exact findSome?_flatten_eq f rest
    | some b => rfl

private theorem findSomeParList_eq {α β : Type} (workers : Nat) (f : α → Option β) (xs : List α) :
    findSomeParList workers f xs = xs.findSome? f := by
  unfold findSomeParList
  split
  · rfl
  · have h1 : ((chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs).map
        fun c => Task.spawn fun _ => c.findSome? f).findSome? Task.get =
      ((chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs).map
        (·.findSome? f)).findSome? id := by
      generalize chunksOfList (Nat.max 256 ((xs.length + workers - 1) / workers) - 1) xs = cs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.map_cons, List.findSome?_cons, spawn_get_eq, id_eq]
        cases c.findSome? f <;> simp [ih]
    rw [h1, findSome?_flatten_eq, chunksOfList_flatten]

private def findSomeArrayRange {α β : Type} (f : α → Option β) (arr : Array α) (lo hi : Nat) :
    Option β :=
  if h : lo < hi then
    if hlt : lo < arr.size then
      match f arr[lo] with
      | some b => some b
      | none => findSomeArrayRange f arr (lo + 1) hi
    else none
  else none
termination_by hi - lo

private theorem findSomeArrayRange_eq {α β : Type} (f : α → Option β) (arr : Array α) (lo hi : Nat) :
    findSomeArrayRange f arr lo hi = ((arr.toList.drop lo).take (hi - lo)).findSome? f := by
  unfold findSomeArrayRange
  by_cases h : lo < hi
  · simp only [h, ↓reduceDIte]
    by_cases hlt : lo < arr.size
    · simp only [hlt, ↓reduceDIte]
      have hdrop : arr.toList.drop lo = arr[lo] :: arr.toList.drop (lo + 1) := by
        have hlen : lo < arr.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hlen]; rfl
      have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
      rw [hdrop, hsub, List.take_succ_cons, List.findSome?_cons]
      cases hf : f arr[lo] with
      | some b => rfl
      | none => exact findSomeArrayRange_eq f arr (lo + 1) hi
    · simp only [hlt, ↓reduceDIte]
      have hge : arr.toList.length ≤ lo := by simp; omega
      rw [List.drop_eq_nil_of_le hge, List.take_nil]; rfl
  · simp only [h, ↓reduceDIte]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]; rfl
termination_by hi - lo

private def rangesOf (step hi lo : Nat) : List (Nat × Nat) :=
  if lo < hi then
    let nxt := Nat.min hi (lo + step + 1)
    (lo, nxt) :: rangesOf step hi nxt
  else []
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem take_append_drop_take {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have hmid : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid]
  have hadd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hadd, List.take_add]

private theorem rangesOf_flatten {α : Type} (l : List α) (step hi lo : Nat) :
    ((rangesOf step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold rangesOf
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    rw [rangesOf_flatten l step hi (Nat.min hi (lo + step + 1))]
    exact take_append_drop_take l (Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩) (Nat.min_le_left _ _)
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private def findSomeParArray {α β : Type} (workers : Nat) (f : α → Option β) (arr : Array α) :
    Option β :=
  if workers ≤ 1 || arr.size ≤ 512 then
    findSomeArrayRange f arr 0 arr.size
  else
    let chunk := Nat.max 256 ((arr.size + workers - 1) / workers)
    let tasks := (rangesOf (chunk - 1) arr.size 0).map fun (lo, hi) =>
      Task.spawn fun _ => findSomeArrayRange f arr lo hi
    tasks.findSome? Task.get

private theorem findSomeParArray_eq {α β : Type} (workers : Nat) (f : α → Option β) (arr : Array α) :
    findSomeParArray workers f arr = arr.toList.findSome? f := by
  unfold findSomeParArray
  split
  · rw [findSomeArrayRange_eq, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp)]
  · dsimp only
    have h1 : ∀ (rs : List (Nat × Nat)),
        (rs.map fun (lo, hi) => Task.spawn fun _ => findSomeArrayRange f arr lo hi).findSome? Task.get =
        ((rs.map fun (lo, hi) => (arr.toList.drop lo).take (hi - lo)).map (·.findSome? f)).findSome? id := by
      intro rs
      induction rs with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨lo, hi⟩
        rw [List.map_cons, List.findSome?_cons, List.map_cons, List.map_cons,
          List.findSome?_cons, spawn_get_eq, id_eq, findSomeArrayRange_eq]
        cases ((arr.toList.drop lo).take (hi - lo)).findSome? f
        · exact ih
        · rfl
    rw [h1, findSome?_flatten_eq, rangesOf_flatten, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp)]

private theorem hashSet_foldl_insert_contains {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (g : β → α) :
    ∀ (xs : List β) (s₁ s₂ : Std.HashSet α),
      (∀ x, s₁.contains x = s₂.contains x) →
      ∀ x, (xs.foldl (fun s b => s.insert (g b)) s₁).contains x =
           (xs.foldl (fun s b => s.insert (g b)) s₂).contains x
  | [], _, _, h, x => h x
  | b :: rest, s₁, s₂, h, x => by
    simp only [List.foldl_cons]
    refine hashSet_foldl_insert_contains g rest (s₁.insert (g b)) (s₂.insert (g b)) ?_ x
    intro y; simp only [Std.HashSet.contains_insert, h y]

private def fenceOfPar (workers : Nat) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant)) : Option (Address × Address) :=
  let tierAddresses : Std.HashSet Address :=
    tier.foldl (fun s (_, a, _) => s.insert a) (Std.HashSet.emptyWithCapacity tier.size)
  findSomeParArray workers (fun (a, c) => (c.refs.find? tierAddresses.contains).map (a, ·)) recArr

private theorem fenceOfPar_eq (workers : Nat) (recArr : Array (Address × Ixon.Constant))
    (tier : Array (Nat × Address × Ixon.Constant)) :
    fenceOfPar workers recArr tier = fenceOf recArr.toList tier := by
  unfold fenceOfPar fenceOf
  rw [findSomeParArray_eq]
  have hCont : (tier.foldl (fun (s : Std.HashSet Address) (_, a, _) => s.insert a) (Std.HashSet.emptyWithCapacity tier.size)).contains =
      (tier.foldl (fun (s : Std.HashSet Address) (_, a, _) => s.insert a) {}).contains := by
    funext x
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hashSet_foldl_insert_contains (fun p : Nat × Address × Ixon.Constant => p.2.1)
      tier.toList (Std.HashSet.emptyWithCapacity tier.size) {} (fun y => by simp) x
  rw [hCont]

/-! ## Proof-Carrying Verified Record & Blob Caches -/

/-- A constant record that has passed `Address.admissionHash` authentication,
stored-depth scanning (`!scanFails`), canonical decoding (`Canonical.deConstant`),
and expanded-depth checking (`!expandedFails`) once. -/
structure VerifiedConst (limits : Limits) where
  addr : Address
  raw : ByteArray
  const : Ixon.Constant
  hAuth : addr = Address.admissionHash raw
  hScan : scanFails limits raw = false
  hDec : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok const
  hExp : expandedFails limits const = false

/-- A blob that has passed `Address.admissionHash` authentication once. -/
structure VerifiedBlob where
  addr : Address
  bytes : ByteArray
  hAuth : addr = Address.admissionHash bytes

/-- Pairwise verification witness linking raw `(Address × ByteArray)` records to
decoded `(Address × Ixon.Constant)` records in exact order. -/
inductive AllVerified (limits : Limits) :
    List (Address × ByteArray) → List (Address × Ixon.Constant) → Prop where
  | nil : AllVerified limits [] []
  | cons {a : Address} {b : ByteArray} {c : Ixon.Constant}
      {rest : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
      (hAuth : a = Address.admissionHash b)
      (hScan : scanFails limits b = false)
      (hDec : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b = .ok c)
      (hExp : expandedFails limits c = false)
      (tail : AllVerified limits rest cs) :
      AllVerified limits ((a, b) :: rest) ((a, c) :: cs)

private theorem AllVerified.append {limits : Limits}
    {r₁ r₂ : List (Address × ByteArray)} {c₁ c₂ : List (Address × Ixon.Constant)}
    (h₁ : AllVerified limits r₁ c₁) (h₂ : AllVerified limits r₂ c₂) :
    AllVerified limits (r₁ ++ r₂) (c₁ ++ c₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha hs hd he _ ih => exact .cons ha hs hd he ih

private theorem AllVerified.reverse {limits : Limits}
    {r : List (Address × ByteArray)} {c : List (Address × Ixon.Constant)}
    (h : AllVerified limits r c) :
    AllVerified limits r.reverse c.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha hs hd he _ ih =>
    simp only [List.reverse_cons]
    exact ih.append (.cons ha hs hd he .nil)

theorem AllVerified.firstMismatch_none {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    ∀ pos, firstMismatch Address.admissionHash pos recs = none := by
  induction h with
  | nil => intro pos; rfl
  | @cons a b _ _ _ ha _ _ _ _ ih =>
    intro pos
    unfold firstMismatch
    have hbeq : (Address.admissionHash b == a) = true := by
      rw [ha]; exact beq_self_eq_true _
    simp only [hbeq, ↓reduceIte]
    exact ih (pos + 1)

theorem AllVerified.scanDepths_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    scanDepths limits recs = .ok () := by
  induction h with
  | nil => rfl
  | cons _ hs _ _ _ ih =>
    unfold scanDepths
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem AllVerified.decodeLoop_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    ∀ pos rev, decodeLoop limits pos recs rev = .ok (rev.reverse ++ cs) := by
  induction h with
  | nil =>
    intro pos rev
    simp [decodeLoop]
  | cons _ _ hd _ _ ih =>
    intro pos rev
    simp only [decodeLoop, hd, Except.mapError, bind, Except.bind]
    rw [ih (pos + 1) (_ :: rev)]
    simp [List.reverse_cons, List.append_assoc]

theorem AllVerified.decodeRecords_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    decodeRecords limits recs = .ok cs := by
  simpa [decodeRecords] using h.decodeLoop_ok 0 []

theorem AllVerified.expandedDepths_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    expandedDepths limits cs = .ok () := by
  induction h with
  | nil => rfl
  | cons _ _ _ he _ ih =>
    unfold expandedDepths
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem AllVerified.decodeWithin_ok {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    decodeWithin limits recs = .ok cs := by
  unfold decodeWithin
  simp only [h.scanDepths_ok, h.decodeRecords_ok, h.expandedDepths_ok,
    bind, Except.bind, Except.mapError, pure, Except.pure]

theorem AllVerified.keys_eq {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    cs.map Prod.fst = recs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [List.map_cons, ih]

theorem AllVerified.length_eq {limits : Limits}
    {recs : List (Address × ByteArray)} {cs : List (Address × Ixon.Constant)}
    (h : AllVerified limits recs cs) :
    cs.length = recs.length := by
  have := congrArg List.length h.keys_eq
  simpa using this

/-- Tail-recursive lookup against `vcMap`, matching every `(a, b)` in `recs` via
O(1) pointer equality and returning the exact decoded `constants` with erased
`AllVerified` and `vcMap`-membership proofs. -/
private def matchVerifiedGo (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (origRecs : List (Address × ByteArray)) :
    (seenRev rest : List (Address × ByteArray)) →
    (csRev : List (Address × Ixon.Constant)) →
    (hSplit : seenRev.reverse ++ rest = origRecs) →
    (hAcc : AllVerified limits seenRev csRev) →
    (hIn : ∀ e ∈ csRev, vcMap[e.1]?.map (·.const) = some e.2) →
    Option { cs : List (Address × Ixon.Constant) //
      AllVerified limits origRecs cs ∧ ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2 }
  | seenRev, [], csRev, hSplit, hAcc, hIn =>
    have hEq : seenRev.reverse = origRecs := by simpa using hSplit
    some ⟨csRev.reverse, hEq ▸ hAcc.reverse, fun e he => hIn e (List.mem_reverse.mp he)⟩
  | seenRev, (a, b) :: rest, csRev, hSplit, hAcc, hIn =>
    match hget : vcMap[a]? with
    | none => none
    | some v =>
      if ha : a == v.addr then
        if hb : byteArrayEqPtr v.raw b then
          have hAddr : a = v.addr := eq_of_beq ha
          have hRaw : v.raw = b := byteArray_eq_of_eqPtr hb
          have hAuth' : a = Address.admissionHash b := hAddr ▸ hRaw ▸ v.hAuth
          have hScan' : scanFails limits b = false := hRaw ▸ v.hScan
          have hDec' : Ixon.Canonical.deConstant limits.maxRecordBytes
              limits.maxRecordUnivNodes b = .ok v.const := hRaw ▸ v.hDec
          have hSplit' : ((a, b) :: seenRev).reverse ++ rest = origRecs := by
            simpa [List.reverse_cons, List.append_assoc] using hSplit
          matchVerifiedGo limits vcMap origRecs ((a, b) :: seenRev) rest
            ((a, v.const) :: csRev) hSplit' (.cons hAuth' hScan' hDec' v.hExp hAcc)
            fun e he => by
              rcases List.mem_cons.mp he with rfl | hmem
              · simp [hget]
              · exact hIn e hmem
        else none
      else none

def matchVerified (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (recs : List (Address × ByteArray)) :
    Option { cs : List (Address × Ixon.Constant) //
      AllVerified limits recs cs ∧ ∀ e ∈ cs, vcMap[e.1]?.map (·.const) = some e.2 } :=
  matchVerifiedGo limits vcMap recs [] recs [] rfl .nil (fun _ h => nomatch h)

/-- Tail-recursive blob authentication check against `vbMap` using O(1) pointer
equality, returning an erased proof of `firstMismatch Address.admissionHash 0 blobs = none`. -/
private def matchBlobsGo (vbMap : Std.HashMap Address VerifiedBlob)
    (origBlobs : List (Address × ByteArray)) :
    (seenRev rest : List (Address × ByteArray)) →
    (hSplit : seenRev.reverse ++ rest = origBlobs) →
    (hAcc : ∀ e ∈ seenRev, e.1 = Address.admissionHash e.2) →
    Option (PLift (∀ e ∈ origBlobs, e.1 = Address.admissionHash e.2))
  | seenRev, [], hSplit, hAcc =>
    some ⟨fun e he => by
      rw [← hSplit, List.append_nil, List.mem_reverse] at he
      exact hAcc e he⟩
  | seenRev, (a, b) :: rest, hSplit, hAcc =>
    match vbMap[a]? with
    | none => none
    | some v =>
      if ha : a == v.addr then
        if hb : byteArrayEqPtr v.bytes b then
          have hAddr : a = v.addr := eq_of_beq ha
          have hBytes : v.bytes = b := byteArray_eq_of_eqPtr hb
          have hAuth' : a = Address.admissionHash b := hAddr ▸ hBytes ▸ v.hAuth
          have hSplit' : ((a, b) :: seenRev).reverse ++ rest = origBlobs := by
            simpa [List.reverse_cons, List.append_assoc] using hSplit
          matchBlobsGo vbMap origBlobs ((a, b) :: seenRev) rest hSplit' fun e he => by
            rcases List.mem_cons.mp he with rfl | hmem
            · exact hAuth'
            · exact hAcc e hmem
        else none
      else none

private theorem firstMismatch_none_of_forall {hash : ByteArray → Address}
    {entries : List (Address × ByteArray)}
    (h : ∀ e ∈ entries, e.1 = hash e.2) :
    ∀ pos, firstMismatch hash pos entries = none := by
  induction entries with
  | nil => intro pos; rfl
  | cons e rest ih =>
    intro pos
    rcases e with ⟨a, b⟩
    unfold firstMismatch
    have ha : a = hash b := h (a, b) List.mem_cons_self
    have hbeq : (hash b == a) = true := by rw [ha]; exact beq_self_eq_true _
    simp only [hbeq, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (pos + 1)

def matchBlobs (vbMap : Std.HashMap Address VerifiedBlob)
    (blobs : List (Address × ByteArray)) :
    Option (PLift (firstMismatch Address.admissionHash 0 blobs = none)) :=
  match matchBlobsGo vbMap blobs [] blobs rfl (fun _ h => nomatch h) with
  | none => none
  | some ⟨hAll⟩ => some ⟨firstMismatch_none_of_forall hAll 0⟩

theorem authenticate_ok_of_none {recs blobs : List (Address × ByteArray)}
    (hr : firstMismatch Address.admissionHash 0 recs = none)
    (hb : firstMismatch Address.admissionHash 0 blobs = none) :
    authenticate Address.admissionHash recs blobs = .ok () := by
  unfold authenticate
  simp [hr, hb]

/-- Verify one raw `(Address, ByteArray)` constant entry and construct a
`VerifiedConst limits` carrying its erased proofs. -/
def verifyOneConst (limits : Limits) (a : Address) (raw : ByteArray) :
    Option (VerifiedConst limits) :=
  if ha : Address.admissionHash raw == a then
    if hs : scanFails limits raw == false then
      match hd : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw with
      | .error _ => none
      | .ok c =>
        if he : expandedFails limits c == false then
          some {
            addr := a, raw, const := c
            hAuth := (eq_of_beq ha).symm
            hScan := eq_of_beq hs
            hDec := hd
            hExp := eq_of_beq he
          }
        else none
    else none
  else none

/-- Verify one raw `(Address, ByteArray)` blob entry and construct a `VerifiedBlob`. -/
def verifyOneBlob (a : Address) (bytes : ByteArray) : Option VerifiedBlob :=
  if ha : Address.admissionHash bytes == a then
    some { addr := a, bytes, hAuth := (eq_of_beq ha).symm }
  else none

/-- Build `vcMap` and `vbMap` in a single parallel pass over `rawRecords` and
`blobs` when the caller did not already supply pre-verified caches. -/
def buildVerifiedCaches (limits : Limits)
    (rawRecords : Array (Address × ByteArray)) (blobs : Array (Address × ByteArray))
    (workers : Nat) :
    Option (Std.HashMap Address (VerifiedConst limits) × Std.HashMap Address VerifiedBlob) := Id.run do
  let maxTasks := Nat.max 1 workers
  let vcPairs : Option (Array (Array (VerifiedConst limits))) :=
    if maxTasks == 1 || rawRecords.size ≤ 256 then
      Id.run do
        let mut out := Array.emptyWithCapacity rawRecords.size
        for (a, raw) in rawRecords do
          let some v := verifyOneConst limits a raw | return none
          out := out.push v
        return some #[out]
    else
      let chunkSize := Nat.max 256 ((rawRecords.size + maxTasks - 1) / maxTasks)
      let numChunks := (rawRecords.size + chunkSize - 1) / chunkSize
      let tasks := (Array.range numChunks).map fun c =>
        let lo := c * chunkSize
        let hi := Nat.min ((c + 1) * chunkSize) rawRecords.size
        Task.spawn fun _ => Id.run do
          let mut out := Array.emptyWithCapacity (hi - lo)
          for idx in [lo:hi] do
            let (a, raw) := rawRecords[idx]!
            let some v := verifyOneConst limits a raw | return none
            out := out.push v
          return some out
      Id.run do
        let mut all := Array.emptyWithCapacity numChunks
        for t in tasks do
          let some chunk := t.get | return none
          all := all.push chunk
        return some all
  let some vcChunks := vcPairs | return none
  let vbPairs : Option (Array (Array VerifiedBlob)) :=
    if maxTasks == 1 || blobs.size ≤ 256 then
      Id.run do
        let mut out := Array.emptyWithCapacity blobs.size
        for (a, bytes) in blobs do
          let some v := verifyOneBlob a bytes | return none
          out := out.push v
        return some #[out]
    else
      let chunkSize := Nat.max 256 ((blobs.size + maxTasks - 1) / maxTasks)
      let numChunks := (blobs.size + chunkSize - 1) / chunkSize
      let tasks := (Array.range numChunks).map fun c =>
        let lo := c * chunkSize
        let hi := Nat.min ((c + 1) * chunkSize) blobs.size
        Task.spawn fun _ => Id.run do
          let mut out := Array.emptyWithCapacity (hi - lo)
          for idx in [lo:hi] do
            let (a, bytes) := blobs[idx]!
            let some v := verifyOneBlob a bytes | return none
            out := out.push v
          return some out
      Id.run do
        let mut all := Array.emptyWithCapacity numChunks
        for t in tasks do
          let some chunk := t.get | return none
          all := all.push chunk
        return some all
  let some vbChunks := vbPairs | return none
  let mut vcMap : Std.HashMap Address (VerifiedConst limits) :=
    Std.HashMap.emptyWithCapacity rawRecords.size
  for chunk in vcChunks do
    for v in chunk do
      vcMap := vcMap.insert v.addr v
  let mut vbMap : Std.HashMap Address VerifiedBlob :=
    Std.HashMap.emptyWithCapacity blobs.size
  for chunk in vbChunks do
    for v in chunk do
      vbMap := vbMap.insert v.addr v
  return some (vcMap, vbMap)

/-! ## Soundness of `materializeOrder` against `vcMap` (Zero Constant Comparison) -/

private theorem foldl_insert_mem_prop {P : Address → Ixon.Constant → Prop} :
    ∀ (cs : List (Address × Ixon.Constant)) (m : RecordStore),
      (∀ a c, m[a]? = some c → P a c) →
      (∀ e ∈ cs, P e.1 e.2) →
      ∀ a c, (cs.foldl (fun (acc : RecordStore) (p : Address × Ixon.Constant) =>
        acc.insert p.1 p.2) m)[a]? = some c → P a c
  | [], m, hm, _, a, c, h => hm a c h
  | (k, v) :: rest, m, hm, hcs, a, c, h => by
    simp only [List.foldl_cons] at h
    refine foldl_insert_mem_prop rest (m.insert k v) ?_
      (fun e he => hcs e (List.mem_cons_of_mem _ he)) a c h
    intro a' c' ha'
    rw [Std.HashMap.getElem?_insert] at ha'
    by_cases heq : (k == a') = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at ha'
      have hka : k = a' := eq_of_beq heq
      subst hka ha'
      exact hcs (k, v) List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ha'
      exact hm a' c' ha'

private def materializeOrderBody (artifact : Ixon.Env) (store : RecordStore)
    (xs : List Address) (seen : Std.HashSet Address)
    (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant)) :
    Except Artifact.Error (Records × List (Address × Ixon.Constant)) := do
  let mut seen := seen
  let mut ordered := ord
  let mut decoded := dec
  for address in xs do
    if seen.contains address then throw (Artifact.Error.coverage s!"duplicate ordered record {address}")
    let some record := artifact.consts[address]? | throw (Artifact.Error.coverage s!"unknown ordered record {address}")
    let some constant := store[address]? | throw (Artifact.Error.coverage s!"unknown decoded record {address}")
    seen := seen.insert address
    ordered := ordered.push (address, record.rawBytes)
    decoded := decoded.push (address, constant)
  return (ordered.toList, decoded.toList)

private theorem materializeOrder_loop_sound (artifact : Ixon.Env) (store : RecordStore)
    {P : Address → Ixon.Constant → Prop}
    (hStore : ∀ a c, store[a]? = some c → P a c) :
    ∀ (xs : List Address) (seen : Std.HashSet Address)
      (ord : Array (Address × ByteArray)) (dec : Array (Address × Ixon.Constant))
      {ordered : Records} {decoded : List (Address × Ixon.Constant)},
      ord.size = dec.size →
      (∀ (i : Nat) (hi : i < ord.size) (hi' : i < dec.size),
        ord[i].1 = dec[i].1 ∧ P dec[i].1 dec[i].2) →
      (∀ (i : Nat) (hi : i < dec.size), seen.contains dec[i].1 = true) →
      (dec.toList.map Prod.fst).Nodup →
      materializeOrderBody artifact store xs seen ord dec = Except.ok (ordered, decoded) →
      ordered.length = decoded.length ∧
      (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ P decoded[i].1 decoded[i].2) ∧
      (decoded.map Prod.fst).Nodup
  | [], seen, ord, dec, ordered, decoded, hsz, hinv, _, hnd, h => by
    unfold materializeOrderBody at h
    simp only [List.forIn_nil, pure, Except.pure] at h
    injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨by simpa using hsz, fun i hi hi' => ?_, hnd⟩
    simpa using hinv i (by simpa using hi) (by simpa using hi')
  | addr :: rest, seen, ord, dec, ordered, decoded, hsz, hinv, hseenInv, hnd, h => by
    unfold materializeOrderBody at h
    simp only [List.forIn_cons] at h
    by_cases hseen : seen.contains addr
    · simp [hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hseen, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : artifact.consts[addr]? with
      | none => simp [hrec, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | some record =>
        simp only [hrec] at h
        cases hcon : store[addr]? with
        | none => simp [hcon, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | some constant =>
          simp only [hcon] at h
          have hNotMem : addr ∉ dec.toList.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨p, hp, hpeq⟩
            rw [List.mem_iff_getElem] at hp
            rcases hp with ⟨i, hi, hpget⟩
            have hi' : i < dec.size := by simpa using hi
            have hdecEq : dec[i] = p := by simpa using hpget
            have hc := hseenInv i hi'
            rw [hdecEq, hpeq] at hc
            exact hseen hc
          refine materializeOrder_loop_sound artifact store hStore rest
            (seen.insert addr) (ord.push (addr, record.rawBytes)) (dec.push (addr, constant))
            (by simp [hsz]) ?_ ?_ ?_ h
          · intro i hi hi'
            by_cases hlt : i < ord.size
            · have hlt' : i < dec.size := hsz ▸ hlt
              simpa [Array.getElem_push_lt hlt, Array.getElem_push_lt hlt'] using hinv i hlt hlt'
            · have hi_eq : i = ord.size := by simp at hi; omega
              subst hi_eq
              have h1 : (ord.push (addr, record.rawBytes))[ord.size] = (addr, record.rawBytes) :=
                Array.getElem_push_eq
              have h2 : (dec.push (addr, constant))[ord.size]'hi' = (addr, constant) := by
                simp [Array.getElem_push, hsz]
              rw [h1, h2]
              exact ⟨rfl, hStore addr constant hcon⟩
          · intro i hi
            by_cases hlt : i < dec.size
            · rw [Array.getElem_push_lt hlt, Std.HashSet.contains_insert, hseenInv i hlt, Bool.or_true]
            · have hi_eq : i = dec.size := by simp at hi; omega
              subst hi_eq
              rw [Array.getElem_push_eq, Std.HashSet.contains_insert]
              simp
          · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb
            intro heq; subst heq; exact hNotMem ha

private theorem materializeOrder_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address)
    {ordered : Records} {decoded : List (Address × Ixon.Constant)}
    (h : Artifact.materializeOrder artifact store order = .ok (ordered, decoded))
    {P : Address → Ixon.Constant → Prop}
    (hStore : ∀ a c, store[a]? = some c → P a c) :
    ordered.length = decoded.length ∧
    (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
      ordered[i].1 = decoded[i].1 ∧ P decoded[i].1 decoded[i].2) ∧
    (decoded.map Prod.fst).Nodup := by
  have hBody : materializeOrderBody artifact store order.toList {} #[] #[] = .ok (ordered, decoded) := by
    unfold Artifact.materializeOrder at h
    unfold materializeOrderBody
    dsimp only at h ⊢
    rw [Array.forIn_toList]
    exact h
  exact materializeOrder_loop_sound artifact store hStore order.toList {} #[] #[] rfl
    (fun i hi => nomatch hi) (fun i hi => nomatch hi) List.nodup_nil hBody

private theorem verified_ordered_eq {limits : Limits}
    {vcMap : Std.HashMap Address (VerifiedConst limits)}
    {ordered : Records} {decoded decoded' : List (Address × Ixon.Constant)}
    (hMat : ordered.length = decoded.length ∧
      ∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ vcMap[decoded[i].1]?.map (·.const) = some decoded[i].2)
    (hVer : AllVerified limits ordered decoded')
    (hIn' : ∀ e ∈ decoded', vcMap[e.1]?.map (·.const) = some e.2) :
    decoded' = decoded := by
  have hlen : decoded'.length = decoded.length := hVer.length_eq.trans hMat.1
  refine List.ext_getElem hlen fun i hi' hi => ?_
  have ho : i < ordered.length := hMat.1 ▸ hi
  have hkeys := hVer.keys_eq
  have hk1 : decoded'[i].1 = ordered[i].1 := by
    have := congrArg (fun l => l[i]?) hkeys
    simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem ho] at this
    exact this
  have ⟨hk2, hp2⟩ := hMat.2 i ho hi
  have hfst : decoded'[i].1 = decoded[i].1 := hk1.trans hk2
  have hp1 : vcMap[decoded'[i].1]?.map (·.const) = some decoded'[i].2 :=
    hIn' decoded'[i] (List.getElem_mem hi')
  rw [hfst] at hp1
  have hsnd : decoded'[i].2 = decoded[i].2 := Option.some.inj (hp1.symm.trans hp2)
  exact Prod.ext hfst hsnd

private def checkOrderedRawGo (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    List (Address × ByteArray) → Bool
  | [] => true
  | (a, b) :: rest =>
    match vcMap[a]? with
    | some v =>
      if (a == v.addr) && byteArrayEqPtr v.raw b then
        checkOrderedRawGo limits vcMap rest
      else false
    | none => false

private theorem checkOrderedRawGo_append (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    ∀ (l₁ l₂ : List (Address × ByteArray)),
      checkOrderedRawGo limits vcMap (l₁ ++ l₂) =
        (checkOrderedRawGo limits vcMap l₁ && checkOrderedRawGo limits vcMap l₂)
  | [], _ => by simp [checkOrderedRawGo]
  | (a, b) :: rest, l₂ => by
    simp only [List.cons_append, checkOrderedRawGo]
    cases vcMap[a]? with
    | none => simp
    | some v =>
      by_cases h : ((a == v.addr) && byteArrayEqPtr v.raw b) = true
      · simp only [h, ↓reduceIte]; exact checkOrderedRawGo_append limits vcMap rest l₂
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

private theorem checkOrderedRawGo_flatten (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) :
    ∀ (cs : List (List (Address × ByteArray))),
      cs.all (checkOrderedRawGo limits vcMap) = checkOrderedRawGo limits vcMap cs.flatten
  | [] => rfl
  | c :: rest => by
    rw [List.all_cons, List.flatten_cons, checkOrderedRawGo_append, checkOrderedRawGo_flatten limits vcMap rest]

private def checkOrderedRawPar (limits : Limits) (vcMap : Std.HashMap Address (VerifiedConst limits))
    (workers : Nat) (xs : List (Address × ByteArray)) : Bool :=
  if workers ≤ 1 || xs.length ≤ 512 then
    checkOrderedRawGo limits vcMap xs
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c =>
      Task.spawn fun _ => checkOrderedRawGo limits vcMap c
    tasks.all Task.get

private theorem checkOrderedRawPar_eq (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits)) (workers : Nat)
    (xs : List (Address × ByteArray)) :
    checkOrderedRawPar limits vcMap workers xs = checkOrderedRawGo limits vcMap xs := by
  unfold checkOrderedRawPar
  split
  · rfl
  · rw [List.all_map]
    have hf : (Task.get ∘ fun c => Task.spawn fun _ => checkOrderedRawGo limits vcMap c) =
        checkOrderedRawGo limits vcMap := by
      funext c; rfl
    rw [hf, checkOrderedRawGo_flatten, chunksOfList_flatten]

private theorem allVerified_of_checkOrderedRaw {limits : Limits}
    {vcMap : Std.HashMap Address (VerifiedConst limits)} :
    ∀ {ordered : List (Address × ByteArray)} {decoded : List (Address × Ixon.Constant)},
      checkOrderedRawGo limits vcMap ordered = true →
      ordered.length = decoded.length →
      (∀ (i : Nat) (hi : i < ordered.length) (hi' : i < decoded.length),
        ordered[i].1 = decoded[i].1 ∧ vcMap[decoded[i].1]?.map (·.const) = some decoded[i].2) →
      AllVerified limits ordered decoded
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (a, b) :: restO, (a', c) :: restD, hchk, hlen, hmat => by
    have h0 := hmat 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at h0
    obtain ⟨haa, hvc⟩ := h0
    subst haa
    unfold checkOrderedRawGo at hchk
    cases hget : vcMap[a]? with
    | none => rw [hget] at hchk; cases hchk
    | some v =>
      rw [hget] at hchk hvc
      simp only [Option.map_some, Option.some.injEq] at hvc
      subst hvc
      by_cases hcond : ((a == v.addr) && byteArrayEqPtr v.raw b) = true
      · simp only [hcond, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true] at hcond
        have hAddr : a = v.addr := eq_of_beq hcond.1
        have hRaw : v.raw = b := byteArray_eq_of_eqPtr hcond.2
        refine .cons (hAddr ▸ hRaw ▸ v.hAuth) (hRaw ▸ v.hScan) (hRaw ▸ v.hDec) v.hExp ?_
        refine allVerified_of_checkOrderedRaw hchk (Nat.succ.inj hlen) fun i hi hi' => ?_
        exact hmat (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk

/-! ## Parallel `readRecordsParIO` Proved Equal to `Ix.Kernel.Reader.readRecords` -/

/-- A pre-read record carrying an erased proof that `readRecord cx st a c = r`
for every reader state `st`, or a pre-decoded `.defn` awaiting only
state-dependent `lowerDefinition` (`st.heights` / `projRewrite`), or `.fallback`. -/
inductive PreReadEntry (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) where
  | ready (r : Except ReadError (Read .anon)) (hEq : ∀ st, readRecord cx st a c = r)
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
      (hEq : ∀ st, readRecord cx st a c =
        (do
          let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
            cv value kind safety
          pure { decls := #[decl], projRewrites := if rw then 1 else 0 }))
  | fallback

private theorem readRecord_defn_st_irrel (cx : Ctx .anon) (a : Address) (c : Ixon.Constant)
    (d : Ixon.Definition) (hc : c.info = .defn d)
    (hStateless : ∀ name typ val,
      cx.memberKey (.member a 0) = .ok name →
      (MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none)).read d.typ = .ok typ →
      (MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none)).read d.value = .ok val →
      needsState (cx.hint (.member a 0)) val d.kind = false) :
    ∀ st, readRecord cx st a c = readRecord cx {} a c := by
  intro st
  unfold readRecord
  rw [hc]
  dsimp only
  unfold readDefinition
  generalize hmr : MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr
  cases hname : cx.memberKey (.member a 0) with
  | error e => rfl
  | ok name =>
    cases htyp : mr.read d.typ with
    | error e => rfl
    | ok typ =>
      cases hval : mr.read d.value with
      | error e => rfl
      | ok val =>
        have hns := hStateless name typ val hname (hmr ▸ htyp) (hmr ▸ hval)
        simp only [bind, Except.bind]
        rw [lowerDefinition_stateless (cx.hint (.member a 0)) st {}
          (st.heights.getD · 0) (({} : State .anon).heights.getD · 0)
          ⟨name, List.range d.lvls.toNat, typ⟩ val d.kind d.safety hns]

private theorem projRewrite_empty (cv : CVal .anon) (val : CExpr .anon) :
    projRewrite ({} : State .anon) cv val = none := by
  unfold projRewrite
  cases Ix.Kernel.Frontend.lamBody val with
  | proj _ _ e =>
    cases e with
    | bvar i =>
      cases i with
      | zero => simp
      | succ _ => rfl
    | _ => rfl
  | _ => rfl

/-- Monomorphic `.anon` record reader reusing a slice-local `LitCache` and
persistent `InternCache`. -/
@[noinline] private def readRecordWithAnon (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant) :
    ReadM (Read .anon) :=
  readRecordWith cx lits ic st a c

private theorem readRecordWithAnon_eq (cx : Ctx .anon) (lits : LitCache cx.blob)
    (ic : InternCache .anon) (st : State .anon) (a : Address) (c : Ixon.Constant) :
    readRecordWithAnon cx lits ic st a c = readRecord cx st a c :=
  readRecordWith_eq cx lits ic st a c

/-- Pre-read one record in a worker thread against `cx`, `lits`, and `ic`,
returning a `PreReadEntry cx a c` with its erased state-independence proof. -/
def preReadOne (cx : Ctx .anon) (lits : LitCache cx.blob) (ic : InternCache .anon)
    (a : Address) (c : Ixon.Constant) : PreReadEntry cx a c :=
  match hc : c.info with
  | .dPrj _ | .iPrj _ | .rPrj _ | .cPrj _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .axio _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .quot _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .recr _ =>
    .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
      rw [readRecordWithAnon_eq]
      unfold readRecord
      rw [hc]
  | .defn d =>
    match hres : readRecordWithAnon cx lits ic {} a c with
    | .error e =>
      .ready (.error e) fun st => by
        rw [readRecordWithAnon_eq] at hres
        unfold readRecord at hres ⊢
        rw [hc] at hres ⊢
        dsimp only at hres ⊢
        unfold readDefinition at hres ⊢
        generalize MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres ⊢
        cases hname : cx.memberKey (.member a 0) with
        | error e' =>
          simp only [hname] at hres ⊢
          exact hres
        | ok name =>
          simp only [hname] at hres ⊢
          cases htyp : mr.read d.typ with
          | error e' =>
            simp only [htyp] at hres ⊢
            exact hres
          | ok typ =>
            simp only [htyp] at hres ⊢
            cases hval : mr.read d.value with
            | error e' =>
              simp only [hval] at hres ⊢
              exact hres
            | ok val =>
              simp only [hval] at hres ⊢
              unfold lowerDefinition at hres ⊢
              cases hs : safetyDeclineOf d.kind d.safety with
              | some why =>
                simp only [hs, declined, throw, throwThe, MonadExceptOf.throw,
                  bind, Except.bind] at hres ⊢
                exact hres
              | none =>
                simp only [hs, bind, Except.bind, pure, Except.pure] at hres
                cases hres
    | .ok rd =>
      let cvVal? : Option (CVal .anon × CExpr .anon) := match (rd.decls[0]? : Option (CDecl .anon)) with
        | some (.defnDecl cv v _) => some (cv, v)
        | some (.thmDecl cv v) => some (cv, v)
        | some (.opaqueDecl cv v) => some (cv, v)
        | _ => none
      match hcv? : cvVal? with
      | none => .fallback
      | some (cv, v) =>
        if hns : needsState (cx.hint (.member a 0)) v d.kind == false then
          .ready (.ok rd) fun st => by
            have hns' : needsState (cx.hint (.member a 0)) v d.kind = false := eq_of_beq hns
            rw [readRecordWithAnon_eq] at hres
            rw [← hres]
            refine readRecord_defn_st_irrel cx a c d hc (fun name typ val hname htyp hval => ?_) st
            unfold readRecord at hres
            rw [hc] at hres
            dsimp only at hres
            unfold readDefinition at hres
            generalize hmr : MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres
            rw [hmr] at htyp hval
            simp only [hname, htyp, hval, bind, Except.bind] at hres
            unfold lowerDefinition at hres
            rw [projRewrite_empty] at hres
            cases hs : safetyDeclineOf d.kind d.safety with
            | some why => simp [hs, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
            | none =>
              simp only [hs, Option.getD_none, pure, Except.pure, Except.ok.injEq] at hres
              subst hres
              cases hd : d.kind with
              | defn =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
              | thm =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
              | opaq =>
                simp only [cvVal?, hd] at hcv?
                cases hcv?
                rw [← hd]; exact hns'
        else
          .defn cv v d.kind d.safety fun st => by
            rw [readRecordWithAnon_eq] at hres
            unfold readRecord at hres ⊢
            rw [hc] at hres ⊢
            dsimp only at hres ⊢
            unfold readDefinition at hres ⊢
            generalize MemberReader.mk' cx c id (fun i => if i == 0 then some (cx.memberKey (.member a 0)) else none) = mr at hres ⊢
            cases hname : cx.memberKey (.member a 0) with
            | error e' => simp [hname, bind, Except.bind] at hres
            | ok name =>
              cases htyp : mr.read d.typ with
              | error e' => simp [hname, htyp, bind, Except.bind] at hres
              | ok typ =>
                cases hval : mr.read d.value with
                | error e' => simp [hname, htyp, hval, bind, Except.bind] at hres
                | ok val =>
                  simp only [hname, htyp, hval, bind, Except.bind] at hres ⊢
                  unfold lowerDefinition at hres
                  rw [projRewrite_empty] at hres
                  cases hs : safetyDeclineOf d.kind d.safety with
                  | some why => simp [hs, declined, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                  | none =>
                    simp only [hs, Option.getD_none, pure, Except.pure, Except.ok.injEq] at hres
                    subst hres
                    cases hd : d.kind with
                    | defn =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
                    | thm =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
                    | opaq =>
                      simp only [cvVal?, hd] at hcv?
                      cases hcv?
                      rfl
  | .muts ms =>
    if hInd : ms.any (fun | .indc _ => true | _ => false) then
      .fallback
    else if hRec : ms.all (fun | .recr _ => true | _ => false) then
      .ready (readRecordWithAnon cx lits ic {} a c) fun st => by
        rw [readRecordWithAnon_eq]
        unfold readRecord
        rw [hc]; dsimp only
        split
        · rename_i h1
          exfalso; apply hInd
          rw [Array.any_iff_exists] at h1 ⊢
          rcases h1 with ⟨i, hi, h0, hlt, hm⟩
          refine ⟨i, hi, h0, hlt, ?_⟩
          cases hms : ms[i] <;> simp_all
        · split
          · rfl
          · rename_i h2
            exfalso; apply h2
            rw [Array.all_iff_forall] at hRec ⊢
            intro i hi h0
            have hm := hRec i hi h0
            cases hms : ms[i] <;> simp_all
    else
      .fallback

private inductive PreReadVal where
  | ready (r : Except ReadError (Read .anon))
  | defn (cv : CVal .anon) (value : CExpr .anon) (kind : Ix.DefKind) (safety : Ix.DefinitionSafety)
  | fallback

private def PreReadVal.Matches (cx : Ctx .anon) (a : Address) (c : Ixon.Constant) : PreReadVal → Prop
  | .ready r => ∀ st, readRecord cx st a c = r
  | .defn cv value kind safety => ∀ st, readRecord cx st a c =
      (do
        let (decl, rw) ← lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0)
          cv value kind safety
        pure { decls := #[decl], projRewrites := if rw then 1 else 0 })
  | .fallback => True

private structure PreReadSlice (cx : Ctx .anon) (records : Array (Address × Ixon.Constant)) where
  lo : Nat
  entries : Array PreReadVal
  hSound : ∀ (j : Nat) (hj : j < entries.size) (hidx : lo + j < records.size),
    entries[j].Matches cx records[lo + j].1 records[lo + j].2

private structure PreReadTable (cx : Ctx .anon) (records : Array (Address × Ixon.Constant)) where
  entries : Array PreReadVal
  hSound : ∀ (k : Nat) (hk : k < records.size),
    match entries[k]? with
    | some v => v.Matches cx records[k].1 records[k].2
    | none => True

private def preReadSliceLoopIO (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant)) (lo hi : Nat) :
    (k : Nat) → (hk : lo ≤ k) →
    (lits : LitCache cx.blob) →
    (acc : Array PreReadVal) →
    (hSize : acc.size = k - lo) →
    (hAcc : ∀ (j : Nat) (hj : j < acc.size) (hidx : lo + j < records.size),
      acc[j].Matches cx records[lo + j].1 records[lo + j].2) →
    IO (PreReadSlice cx records × LitCache cx.blob)
  | k, hk, lits, acc, hSize, hAcc => do
    if hlt : k < hi then
      if hrec : k < records.size then
        let lits := LitCache.addConst cx.blob records[k].2 lits
        match preReadOne cx lits ic records[k].1 records[k].2 with
        | .ready r hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.ready r)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .defn cv v kind safety hEq =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push (.defn cv v kind safety)) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                have hidx_eq : lo + acc.size = k := by omega
                simpa [hidx_eq, PreReadVal.Matches] using hEq
        | .fallback =>
          preReadSliceLoopIO cx ic records lo hi (k + 1) (by omega) lits
            (acc.push .fallback) (by simp [hSize]; omega) fun j hj hidx => by
              by_cases hltj : j < acc.size
              · rw [Array.getElem_push_lt hltj]; exact hAcc j hltj hidx
              · have hj_eq : j = acc.size := by simp at hj; omega
                subst hj_eq
                rw [Array.getElem_push_eq]
                trivial
      else return (⟨lo, acc, hAcc⟩, lits)
    else return (⟨lo, acc, hAcc⟩, lits)
termination_by k => hi - k

private def PreReadTable.appendSlice {cx : Ctx .anon} {records : Array (Address × Ixon.Constant)}
    (t : PreReadTable cx records) (s : PreReadSlice cx records)
    (hLo : s.lo = t.entries.size) : PreReadTable cx records :=
  ⟨t.entries ++ s.entries, fun k hk => by
    by_cases hlt : k < t.entries.size
    · have hget : (t.entries ++ s.entries)[k]? = t.entries[k]? := by
        rw [Array.getElem?_append_left hlt]
      rw [hget]
      exact t.hSound k hk
    · have hge : t.entries.size ≤ k := Nat.le_of_not_lt hlt
      have hget : (t.entries ++ s.entries)[k]? = s.entries[k - t.entries.size]? := by
        rw [Array.getElem?_append_right hge]
      rw [hget]
      by_cases hj : k - t.entries.size < s.entries.size
      · rw [Array.getElem?_eq_getElem hj]
        have hidx : s.lo + (k - t.entries.size) = k := by omega
        have hidx_lt : s.lo + (k - t.entries.size) < records.size := by omega
        have hs := s.hSound (k - t.entries.size) hj hidx_lt
        simpa [hidx] using hs
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
        trivial⟩

@[inline] private def appendDecls (out ds : Array (CDecl .anon)) : Array (CDecl .anon) :=
  if h : ds.size = 1 then out.push ds[0] else out ++ ds

private theorem appendDecls_eq (out ds : Array (CDecl .anon)) :
    appendDecls out ds = out ++ ds := by
  unfold appendDecls
  split
  · rename_i h
    cases ds with
    | mk l =>
      cases l with
      | nil => simp at h
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons _ _ => simp at h
  · rfl

@[inline] private def commitFast (st : State .anon) (rd : Read .anon) : State .anon :=
  if rd.owners.isEmpty && rd.blocks.isEmpty && rd.generated == 0 && rd.projRewrites == 0 then
    if h : rd.decls.size = 1 then st.note rd.decls[0] else st.commit rd
  else st.commit rd

private theorem commitFast_eq (st : State .anon) (rd : Read .anon) :
    commitFast st rd = st.commit rd := by
  unfold commitFast
  split
  · rename_i hAll
    split
    · rename_i hSz
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAll
      obtain ⟨⟨⟨hOw, hBl⟩, hGen⟩, hPr⟩ := hAll
      cases rd with
      | mk decls gen ow bl pr disp =>
        dsimp only at hOw hBl hGen hPr hSz ⊢
        subst hOw; subst hBl; subst hGen; subst hPr
        cases decls with
        | mk l =>
          cases l with
          | nil => simp at hSz
          | cons d ds =>
            cases ds with
            | nil =>
              unfold State.commit
              simp [Array.zipIdx]
            | cons _ _ => simp at hSz
    · rfl
  · rfl

/-- Tail-recursive commit loop consuming pre-read entries and proving exact
equality with `Ix.Kernel.Reader.readRecords`. -/
private def readRecordsCommitLoop (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (seen : Std.HashSet Address)
    (st : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    if seen.contains a then
      .error (.malformed s!"duplicate record address {a}", i)
    else
      let seen := seen.insert a
      match pre[i]? with
      | some (.ready r) =>
        match r with
        | .ok rd =>
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (commitFast st rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
      | some (.defn cv v kind safety) =>
        match lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0) cv v kind safety with
        | .ok (decl, rw) =>
          let rd : Read .anon := { decls := #[decl], projRewrites := if rw then 1 else 0 }
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (st.commit rd) (out.push decl)
        | .error e => .error (e, i)
      | _ =>
        match readRecordWithIntern cx ic st a c with
        | .ok rd =>
          readRecordsCommitLoop cx ic records pre hPre (i + 1) seen (commitFast st rd) (appendDecls out rd.decls)
        | .error e => .error (e, i)
  else
    .ok (st, out)
termination_by records.size - i

private theorem readRecordsCommitLoop_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (hi : i ≤ records.size)
    (seen seenSpec : Std.HashSet Address)
    (hSeen : ∀ a, seen.contains a = seenSpec.contains a)
    (st : State .anon) (out : Array (CDecl .anon)) :
    readRecordsCommitLoop cx ic records pre hPre i seen st out =
      (do
        let mut seen := seenSpec
        let mut st := st
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) := by
  unfold readRecordsCommitLoop
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.forIn_cons]
    have hSC : seen.contains records[i].1 = seenSpec.contains records[i].1 := hSeen records[i].1
    have hSeen' : ∀ a, (seen.insert records[i].1).contains a = (seenSpec.insert records[i].1).contains a := by
      intro a
      simp only [Std.HashSet.contains_insert, hSeen a]
    by_cases hseen : seenSpec.contains records[i].1
    · simp [hSC, hseen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [hSC, hseen, Bool.false_eq_true, ↓reduceIte]
      have hp := hPre i hlt
      cases hpi : pre[i]? with
      | none =>
        dsimp only
        rw [readRecordWithIntern_eq]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
            (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
            (st.commit rd) (out ++ rd.decls)
      | some entry =>
        cases entry with
        | fallback =>
          dsimp only
          rw [readRecordWithIntern_eq]
          cases hrr : readRecord cx st records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [commitFast_eq, appendDecls_eq]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit rd) (out ++ rd.decls)
        | ready r =>
          rw [hpi] at hp
          have hr : r = readRecord cx st records[i].1 records[i].2 := (hp st).symm
          rw [hr]
          cases hrr : readRecord cx st records[i].1 records[i].2 with
          | error e => rfl
          | ok rd =>
            dsimp only
            rw [commitFast_eq, appendDecls_eq]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit rd) (out ++ rd.decls)
        | defn cv v kind safety =>
          rw [hpi] at hp
          have hr := hp st
          dsimp only [PreReadVal.Matches] at hr ⊢
          rw [hr]
          cases hld : lowerDefinition (cx.hint (.member records[i].1 0)) st (st.heights.getD · 0)
              cv v kind safety with
          | error e => rfl
          | ok dr =>
            rcases dr with ⟨decl, rwFlag⟩
            simp only [bind, Except.bind, pure, Except.pure]
            have hpush : out.push decl = out ++ #[decl] := by simp
            rw [hpush]
            exact readRecordsCommitLoop_eq cx ic records pre hPre (i + 1) hlt
              (seen.insert records[i].1) (seenSpec.insert records[i].1) hSeen'
              (st.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 })
              (out ++ #[decl])
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
termination_by records.size - i

private theorem readRecordsCommitLoop_zero_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (st : State .anon) :
    readRecordsCommitLoop cx ic records pre hPre 0
      (Std.HashSet.emptyWithCapacity records.size) st (Array.emptyWithCapacity records.size) =
      readRecords cx st records := by
  have hSeen : ∀ a : Address, (Std.HashSet.emptyWithCapacity records.size).contains a =
      ({} : Std.HashSet Address).contains a := by
    intro a; simp
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut, readRecordsCommitLoop_eq cx ic records pre hPre 0 (Nat.zero_le _)
    (Std.HashSet.emptyWithCapacity records.size) {} hSeen st #[]]
  unfold readRecords
  simp only [List.drop_zero, Array.forIn_toList]
  congr 1; congr 1; funext x __s
  by_cases hs : __s.1.contains x.1.1
  · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl

/-- Zero-HashSet tail-recursive commit loop when `(records.toList.map Prod.fst).Nodup`
is already established (e.g. from `materializeOrder_sound` + `partitionTier_fst_nodup`),
eliminating 100k `Std.HashSet Address` lookups, inserts, and bucket allocations. -/
private def readRecordsCommitLoopNoSeen (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (st : State .anon) (out : Array (CDecl .anon)) :
    Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) :=
  if hlt : i < records.size then
    let (a, c) := records[i]
    match pre[i]? with
    | some (.ready r) =>
      match r with
      | .ok rd =>
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (commitFast st rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
    | some (.defn cv v kind safety) =>
      match lowerDefinition (cx.hint (.member a 0)) st (st.heights.getD · 0) cv v kind safety with
      | .ok (decl, rw) =>
        let rd : Read .anon := { decls := #[decl], projRewrites := if rw then 1 else 0 }
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (st.commit rd) (out.push decl)
      | .error e => .error (e, i)
    | _ =>
      match readRecordWithIntern cx ic st a c with
      | .ok rd =>
        readRecordsCommitLoopNoSeen cx ic records pre hPre (i + 1) (commitFast st rd) (appendDecls out rd.decls)
      | .error e => .error (e, i)
  else
    .ok (st, out)
termination_by records.size - i

private theorem readRecordsCommitLoopNoSeen_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (i : Nat) (hi : i ≤ records.size)
    (seenSpec : Std.HashSet Address)
    (hSeenSpec : ∀ (k : Nat) (hk : k < records.size), i ≤ k → seenSpec.contains records[k].1 = false)
    (hNodup : ((records.toList.drop i).map Prod.fst).Nodup)
    (st : State .anon) (out : Array (CDecl .anon)) :
    readRecordsCommitLoopNoSeen cx ic records pre hPre i st out =
      (do
        let mut seen := seenSpec
        let mut st := st
        let mut out := out
        for ((a, c), idx) in (records.zipIdx.toList.drop i) do
          if seen.contains a then throw (.malformed s!"duplicate record address {a}", idx)
          seen := seen.insert a
          match readRecord cx st a c with
          | .ok r =>
            st := st.commit r
            out := out ++ r.decls
          | .error e => throw (e, idx)
        return (st, out)) := by
  unfold readRecordsCommitLoopNoSeen
  by_cases hlt : i < records.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i =
        ((records[i].1, records[i].2), i) :: records.zipIdx.toList.drop (i + 1) := by
      have hlen : i < records.zipIdx.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.forIn_cons]
    have hseen : seenSpec.contains records[i].1 = false := hSeenSpec i hlt (Nat.le_refl _)
    simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    have hdropRec : records.toList.drop i = records[i] :: records.toList.drop (i + 1) := by
      have hlen : i < records.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlen]; rfl
    rw [hdropRec, List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hNotInTail, hNodup'⟩ := hNodup
    have hSeenSpec' : ∀ (k : Nat) (hk : k < records.size), i + 1 ≤ k →
        (seenSpec.insert records[i].1).contains records[k].1 = false := by
      intro k hk hik
      rw [Std.HashSet.contains_insert, hSeenSpec k hk (by omega), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      apply hNotInTail
      rw [heq]
      have hmem : records[k] ∈ records.toList.drop (i + 1) := by
        have hk' : k - (i + 1) < (records.toList.drop (i + 1)).length := by simp; omega
        have hget : (records.toList.drop (i + 1))[k - (i + 1)] = records[k] := by
          simp only [List.getElem_drop]
          have hidx : i + 1 + (k - (i + 1)) = k := by omega
          simp [hidx]
        rw [← hget]
        exact List.getElem_mem hk'
      exact List.mem_map.mpr ⟨records[k], hmem, rfl⟩
    have hp := hPre i hlt
    cases hpi : pre[i]? with
    | none =>
      dsimp only
      rw [readRecordWithIntern_eq]
      cases hrr : readRecord cx st records[i].1 records[i].2 with
      | error e => rfl
      | ok rd =>
        dsimp only
        rw [commitFast_eq, appendDecls_eq]
        exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
          (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
    | some entry =>
      cases entry with
      | fallback =>
        dsimp only
        rw [readRecordWithIntern_eq]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
      | ready r =>
        rw [hpi] at hp
        have hr : r = readRecord cx st records[i].1 records[i].2 := (hp st).symm
        rw [hr]
        cases hrr : readRecord cx st records[i].1 records[i].2 with
        | error e => rfl
        | ok rd =>
          dsimp only
          rw [commitFast_eq, appendDecls_eq]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup' (st.commit rd) (out ++ rd.decls)
      | defn cv v kind safety =>
        rw [hpi] at hp
        have hr := hp st
        dsimp only [PreReadVal.Matches] at hr ⊢
        rw [hr]
        cases hld : lowerDefinition (cx.hint (.member records[i].1 0)) st (st.heights.getD · 0)
            cv v kind safety with
        | error e => rfl
        | ok dr =>
          rcases dr with ⟨decl, rwFlag⟩
          simp only [bind, Except.bind, pure, Except.pure]
          have hpush : out.push decl = out ++ #[decl] := by simp
          rw [hpush]
          exact readRecordsCommitLoopNoSeen_eq cx ic records pre hPre (i + 1) hlt
            (seenSpec.insert records[i].1) hSeenSpec' hNodup'
            (st.commit { decls := #[decl], projRewrites := if rwFlag then 1 else 0 })
            (out ++ #[decl])
  · simp only [hlt, ↓reduceDIte]
    have hdrop : records.zipIdx.toList.drop i = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
termination_by records.size - i

private theorem readRecordsCommitLoopNoSeen_zero_eq (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant))
    (pre : Array PreReadVal)
    (hPre : ∀ (k : Nat) (hk : k < records.size),
      match pre[k]? with
      | some v => v.Matches cx records[k].1 records[k].2
      | none => True)
    (hNodup : (records.toList.map Prod.fst).Nodup)
    (st : State .anon) :
    readRecordsCommitLoopNoSeen cx ic records pre hPre 0 st (Array.emptyWithCapacity records.size) =
      readRecords cx st records := by
  have hOut : (Array.emptyWithCapacity records.size : Array (CDecl .anon)) = #[] := rfl
  rw [hOut, readRecordsCommitLoopNoSeen_eq cx ic records pre hPre 0 (Nat.zero_le _) {}
    (fun _ _ _ => by simp) (by simpa using hNodup) st #[]]
  unfold readRecords
  simp only [List.drop_zero, Array.forIn_toList]
  congr 1; congr 1; funext x __s
  by_cases hs : __s.1.contains x.1.1
  · simp [hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases readRecord cx __s.2.1 x.1.1 x.1.2 <;> rfl

private theorem partitionTier_sublist_loop (owners : Std.HashSet Address) :
    ∀ (xs : List ((Address × Ixon.Constant) × Nat))
      (log : Array (Address × Ixon.Constant)) (tier : Array (Nat × Address × Ixon.Constant)),
      ((forIn (m := Id) xs (log, tier) fun ((a, c), i) (logical, tier) =>
          let isTier := isTierInfo c.info || match c.info with
            | .dPrj p => owners.contains p.block
            | _ => false
          if isTier then ForInStep.yield (logical, tier.push (i, a, c))
          else ForInStep.yield (logical.push (a, c), tier)).1.toList).Sublist
        (log.toList ++ xs.map Prod.fst)
  | [], log, _ => by
    rw [List.forIn_nil]
    simp [pure]
  | ((a, c), i) :: rest, log, tier => by
    have hstep := partitionTier_sublist_loop owners rest
    rw [List.forIn_cons]
    dsimp only [bind, pure, Id.run]
    by_cases ht : (isTierInfo c.info || match c.info with | .dPrj p => owners.contains p.block | _ => false) = true
    · simp only [ht, ↓reduceIte]
      have hs := hstep log (tier.push (i, a, c))
      simp only [List.map_cons]
      exact hs.trans (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hs := hstep (log.push (a, c)) tier
      simpa [Array.toList_push, List.append_assoc] using hs

private theorem map_fst_zipIdx_aux {α : Type} :
    ∀ (xs : List α) (n : Nat), (xs.zipIdx n).map Prod.fst = xs
  | [], _ => rfl
  | _ :: rest, n => by simp [List.zipIdx, map_fst_zipIdx_aux rest (n + 1)]

private theorem partitionTier_fst_nodup {xs : List (Address × Ixon.Constant)}
    (h : (xs.map Prod.fst).Nodup) :
    ((partitionTier xs).1.map Prod.fst).Nodup := by
  have hSub : (partitionTier xs).1.Sublist xs := by
    unfold partitionTier
    dsimp only [Id.run, bind, pure]
    generalize (forIn (m := Id) xs ({} : Std.HashSet Address) _) = owners
    have hs := partitionTier_sublist_loop owners xs.zipIdx #[] #[]
    rw [Array.toList_empty, List.nil_append, map_fst_zipIdx_aux] at hs
    exact hs
  exact h.sublist (hSub.map Prod.fst)

private def preReadWorkerLoopIO (cx : Ctx .anon) (ic : InternCache .anon)
    (records : Array (Address × Ixon.Constant)) (chunkSize : Nat)
    (nextRef : IO.Ref Nat) (persist : Bool) :
    Nat → LitCache cx.blob → Array (PreReadSlice cx records) →
    IO (Array (PreReadSlice cx records))
  | 0, _, acc => pure acc
  | fuel + 1, lits, acc => do
    let total := records.size
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ total then ((total, total), total)
      else
        let hi := Nat.min total (cur + chunkSize)
        ((cur, hi), hi)
    if lo < hi then
      let (sl, lits') ← preReadSliceLoopIO cx ic records lo hi lo (Nat.le_refl _) lits
        (Array.emptyWithCapacity (hi - lo)) (by simp) (fun _ h => nomatch h)
      -- Every `CDecl` / `Read` / `Expr` in `sl` is freshly built on this worker
      -- thread (plus references to already-persistent `cx`/`ic`/`records` and
      -- thread-private `lits'`), so marking `sl` persistent here in parallel is
      -- data-race free, eliminates `lean_mark_mt` on task return, and eliminates
      -- serial `markPersistentAny ds` in Phase A!
      if persist then
        markPersistentAny sl
      preReadWorkerLoopIO cx ic records chunkSize nextRef persist fuel lits' (acc.push sl)
    else
      pure acc

/-- Parallel `readRecords`: pre-reads all stateless records across `workers`
dedicated work-stealing tasks (reusing warm per-worker `LitCache`s) with `cx`
and `ic` marked persistent single-threaded before spawning workers (zero
concurrent `markPersistent` calls inside worker threads), then commits in exact
record order, returning an erased proof of exact equality with
`Ix.Kernel.Reader.readRecords`. -/
def readRecordsParIO (cx : Ctx .anon) (st : State .anon)
    (records : Array (Address × Ixon.Constant)) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (hNodup? : Option (PLift (records.toList.map Prod.fst).Nodup) := none) :
    IO { res : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      res = readRecords cx st records } := do
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || records.size ≤ 256 then
    let res := readRecords cx st records
    return ⟨res, rfl⟩
  let t0 ← IO.monoMsNow
  let ic := InternCache.seedRoles .anon
  if persist then
    markPersistentAny cx
    markPersistentAny records
    markPersistentAny ic
  let t1 ← IO.monoMsNow
  let nextRef ← IO.mkRef 0
  let targetChunks := maxTasks * 8
  let chunkSize := Nat.max 64 (Nat.min 256 ((records.size + targetChunks - 1) / targetChunks))
  let fuel := (records.size + chunkSize - 1) / chunkSize + 2
  let mut tasks := Array.emptyWithCapacity maxTasks
  for _ in [0:maxTasks] do
    let t ← IO.asTask (prio := .dedicated) do
      let tw0 ← IO.monoMsNow
      let arr ← preReadWorkerLoopIO cx ic records chunkSize nextRef persist fuel {} #[]
      if persist then
        markPersistentAny arr
      pure (arr, tw0, (← IO.monoMsNow) - tw0)
    tasks := tasks.push t
  let tSpawn ← IO.monoMsNow
  let mut slices : Array (PreReadSlice cx records) := Array.emptyWithCapacity (targetChunks + 4)
  let mut minW := 1000000000
  let mut maxW := 0
  let mut maxStartDelay := 0
  for t in tasks do
    let (arr, tw0, dur) ← IO.ofExcept (← IO.wait t)
    if dur < minW then minW := dur
    if dur > maxW then maxW := dur
    if tw0 > t1 then
      let d := tw0 - t1
      if d > maxStartDelay then maxStartDelay := d
    for s in arr do
      slices := slices.push s
  let tWait ← IO.monoMsNow
  slices := slices.qsort fun a b => a.lo < b.lo
  let mut tbl : PreReadTable cx records := ⟨Array.emptyWithCapacity records.size, fun _ _ => by simp⟩
  for s in slices do
    if hLo : s.lo = tbl.entries.size then
      tbl := tbl.appendSlice s hLo
  let t2 ← IO.monoMsNow
  let ⟨res, hRes⟩ : { r : Except (ReadError × Nat) (State .anon × Array (CDecl .anon)) //
      r = readRecords cx st records } :=
    match hNodup? with
    | some ⟨hnd⟩ =>
      ⟨readRecordsCommitLoopNoSeen cx ic records tbl.entries tbl.hSound 0 st
         (Array.emptyWithCapacity records.size),
       readRecordsCommitLoopNoSeen_zero_eq cx ic records tbl.entries tbl.hSound hnd st⟩
    | none =>
      ⟨readRecordsCommitLoop cx ic records tbl.entries tbl.hSound 0
         (Std.HashSet.emptyWithCapacity records.size) st (Array.emptyWithCapacity records.size),
       readRecordsCommitLoop_zero_eq cx ic records tbl.entries tbl.hSound st⟩
  let t3 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   readRecords: markP={t1 - t0}ms spawn={tSpawn - t1}ms wait={tWait - tSpawn}ms(w={minW}..{maxW}ms startDelay={maxStartDelay}ms) merge={t2 - tWait}ms commit={t3 - t2}ms"
  return ⟨res, hRes⟩

/-- Split `keysOf` into two independent `HashMap` folds so `byAddress` and
`address` build concurrently while remaining bit-for-bit identical to `keysOf`. -/
private def keysByAddressFold (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap Address (CName .anon) :=
  records.foldl (init := {}) fun mp (a, _) =>
    match keyOfAddress store roles a with
    | some key => if mp.contains a then mp else mp.insert a key
    | none => mp

private def keysAddressFold (store : Store)
    (records : Array (Address × Ixon.Constant)) : Std.HashMap (ConstRef Address) Address :=
  records.foldl (init := {}) fun mp (a, _) =>
    match resolve store a with
    | some r => if mp.contains r then mp else mp.insert r a
    | none => mp

private def keysOfStep (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) : Keys .anon store roles :=
  let (a, _) := p
  let k := match h : resolve store a with
    | some r => k.withAddress r a h
    | none => k
  match h : keyOfAddress store roles a with
  | some key => k.withKey a key h
  | none => k

private theorem withKey_byAddress (k : Keys .anon store roles) (a : Address) (key : CName .anon)
    (h : keyOfAddress store roles a = some key) :
    (k.withKey a key h).byAddress =
      if k.byAddress.contains a then k.byAddress else k.byAddress.insert a key := by
  unfold Keys.withKey; split <;> rfl

private theorem withKey_address (k : Keys .anon store roles) (a : Address) (key : CName .anon)
    (h : keyOfAddress store roles a = some key) :
    (k.withKey a key h).address = k.address := by
  unfold Keys.withKey; split <;> rfl

private theorem withAddress_byAddress (k : Keys .anon store roles) (r : ConstRef Address)
    (a : Address) (h : resolve store a = some r) :
    (k.withAddress r a h).byAddress = k.byAddress := by
  unfold Keys.withAddress; split <;> rfl

private theorem withAddress_address (k : Keys .anon store roles) (r : ConstRef Address)
    (a : Address) (h : resolve store a = some r) :
    (k.withAddress r a h).address =
      if k.address.contains r then k.address else k.address.insert r a := by
  unfold Keys.withAddress; split <;> rfl

private theorem keysOfStep_byAddress (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) :
    (keysOfStep store roles k p).byAddress =
      match keyOfAddress store roles p.1 with
      | some key => if k.byAddress.contains p.1 then k.byAddress else k.byAddress.insert p.1 key
      | none => k.byAddress := by
  rcases p with ⟨a, _⟩
  unfold keysOfStep
  dsimp only
  have h1 :
      (match h : resolve store a with
       | some r => k.withAddress r a h
       | none => k).byAddress = k.byAddress := by
    split
    · exact withAddress_byAddress ..
    · rfl
  split
  · next key hk =>
    rw [withKey_byAddress, h1, hk]
  · next hk =>
    rw [h1, hk]

private theorem keysOfStep_address (store : Store) (roles : Bindings .anon)
    (k : Keys .anon store roles) (p : Address × Ixon.Constant) :
    (keysOfStep store roles k p).address =
      match resolve store p.1 with
      | some r => if k.address.contains r then k.address else k.address.insert r p.1
      | none => k.address := by
  rcases p with ⟨a, _⟩
  unfold keysOfStep
  dsimp only
  have h1 :
      (match h : resolve store a with
       | some r => k.withAddress r a h
       | none => k).address =
      match resolve store a with
      | some r => if k.address.contains r then k.address else k.address.insert r a
      | none => k.address := by
    split
    · next r hr => rw [withAddress_address, hr]
    · next hr => rw [hr]
  split
  · rw [withKey_address]; exact h1
  · exact h1

private theorem keysOf_fields_list (store : Store) (roles : Bindings .anon) :
    ∀ (xs : List (Address × Ixon.Constant)) (k : Keys .anon store roles)
      (byA : Std.HashMap Address (CName .anon))
      (addr : Std.HashMap (ConstRef Address) Address),
      k.byAddress = byA → k.address = addr →
      (xs.foldl (keysOfStep store roles) k).byAddress =
      xs.foldl (init := byA) (fun mp (a, _) =>
        match keyOfAddress store roles a with
        | some key => if mp.contains a then mp else mp.insert a key
        | none => mp) ∧
      (xs.foldl (keysOfStep store roles) k).address =
      xs.foldl (init := addr) (fun mp (a, _) =>
        match resolve store a with
        | some r => if mp.contains r then mp else mp.insert r a
        | none => mp)
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | (a, c) :: xs, k, byA, addr, h1, h2 => by
    dsimp only [List.foldl]
    exact keysOf_fields_list store roles xs (keysOfStep store roles k (a, c)) _ _
      (by rw [keysOfStep_byAddress, h1])
      (by rw [keysOfStep_address, h2])

private theorem keysOf_fields (store : Store) (roles : Bindings .anon)
    (records : Array (Address × Ixon.Constant)) :
    (keysOf store roles records).byAddress = keysByAddressFold store roles records ∧
    (keysOf store roles records).address = keysAddressFold store records := by
  have hStep : keysOf store roles records = records.foldl (keysOfStep store roles) {} := by
    unfold keysOf; congr 1; funext k ⟨a, c⟩
    have hExt : ∀ {k₁ k₂ : Keys .anon store roles},
        k₁.byAddress = k₂.byAddress → k₁.address = k₂.address → k₁ = k₂ := by
      intro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
    apply hExt
    · rw [keysOfStep_byAddress]; dsimp only
      split
      · next key hk =>
        rw [withKey_byAddress, hk]
        split <;> simp [withAddress_byAddress]
      · next hk =>
        rw [hk]; split <;> simp [withAddress_byAddress]
    · rw [keysOfStep_address]; dsimp only
      split
      · rw [withKey_address]
        split
        · next r hr => rw [withAddress_address, hr]
        · next hr => rw [hr]
      · split
        · next r hr => rw [withAddress_address, hr]
        · next hr => rw [hr]
  rw [hStep]
  unfold keysByAddressFold keysAddressFold
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  exact keysOf_fields_list store roles records.toList {} {} {} rfl rfl

private def indexedRecordsWith (store : Store) (known : Std.HashSet Address)
    (records fallback : Array (Address × Ixon.Constant)) : Array (Address × Ixon.Constant) :=
  records.filter (fun (a, c) => inputIndexed store known fallback a c) ++
    fallback.filter fun (a, c) => !known.contains a && fallbackIndexed store known a c

/-- Parallel `streamContext` builder proved bit-for-bit equal to
`Ix.Kernel.Admission.streamContext`: eliminates the duplicate `known` HashSet
build and overlaps `recordMap`/`known`/`blobMap` (Stage 1) and
`buildIndex`/`keysByAddress`/`keysAddress` (Stage 2), marking thread-private
maps persistent in parallel when `persist = true`. -/
private def streamContextParIO {α : Type} (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (recArr : Array (Address × Ixon.Constant))
    (hArr : recArr = constants.toArray)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (onStage1 : Unit → α) :
    IO ({ cx : Ctx .anon //
          cx = streamContext Address.admissionHash t pre constants blobs hint } ×
        { x : α // x = onStage1 () }) := do
  let fallback := pre.records ++ pre.evidence
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || recArr.size ≤ 256 then
    let extra := onStage1 ()
    let m := recordMap recArr
    let fm := recordMap fallback
    let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
    let blobMap : Std.HashMap Address ByteArray :=
      (blobs ++ pre.blobs).foldl (fun mp (a, b) => if mp.contains a then mp else mp.insert a b) {}
    let known : Std.HashSet Address := recArr.foldl (fun s (a, _) => s.insert a) {}
    let fbExtra := fallback.filter (fun (a, _) => !known.contains a)
    let all := if fbExtra.isEmpty then recArr else recArr ++ fbExtra
    have hAllEq : all = recArr ++ fbExtra := by
      dsimp only [all]; split
      · next h => rw [Array.isEmpty_iff.mp h, Array.append_empty]
      · rfl
    let roles := bindingsOf store t
    let index := buildIndex store (indexedRecordsWith store known recArr fallback)
    let keys := keysOf store roles all
    let cx : Ctx .anon := {
      store, blob := (blobMap[·]?), roles, index, hint,
      reconstruct := projectionAddress Address.admissionHash store, keys
    }
    have hCx : cx = streamContext Address.admissionHash t pre constants blobs hint := by
      have h1 : cx = {
        store, blob := (blobMap[·]?), roles, index, hint,
        reconstruct := projectionAddress Address.admissionHash store,
        keys := keysOf store roles (recArr ++ fbExtra)
      } := by dsimp only [cx, keys]; rw [hAllEq]
      rw [h1]; subst hArr; rfl
    return (⟨cx, hCx⟩, ⟨extra, rfl⟩)
  else
    let ts0 ← IO.monoMsNow
    -- Stage 1: build `m`, `known`, `fm`+`blobMap` concurrently with `onStage1`
    -- (e.g., `fenceOfPar` + `preUniqTask`) on `.dedicated` threads so they never
    -- queue behind `fenceOfPar`'s `.default` worker tasks. `recArr` is already persistent!
    let mTask ← IO.asTask (prio := .dedicated) do
      let m := recordMap recArr
      if persist then markPersistentAny m
      pure (⟨m, rfl⟩ : { x // x = recordMap recArr })
    let knownTask ← IO.asTask (prio := .dedicated) do
      let known : Std.HashSet Address := recArr.foldl (fun s (a, _) => s.insert a) {}
      if persist then markPersistentAny known
      pure (⟨known, rfl⟩ : { x // x = recArr.foldl (fun s (a, _) => s.insert a) {} })
    let fbTask ← IO.asTask (prio := .dedicated) do
      let fm := recordMap fallback
      let blobMap : Std.HashMap Address ByteArray :=
        (blobs ++ pre.blobs).foldl (fun mp (a, b) => if mp.contains a then mp else mp.insert a b) {}
      if persist then
        markPersistentAny fm
        markPersistentAny blobMap
      pure (⟨(fm, blobMap), rfl⟩ : { x // x = (recordMap fallback,
        (blobs ++ pre.blobs).foldl (fun mp (a, b) => if mp.contains a then mp else mp.insert a b) {}) })
    let extra := onStage1 ()
    let ⟨m, hm⟩ ← IO.ofExcept (← IO.wait mTask)
    let ⟨known, hknown⟩ ← IO.ofExcept (← IO.wait knownTask)
    let ⟨(fm, blobMap), hfb⟩ ← IO.ofExcept (← IO.wait fbTask)
    let ts1 ← IO.monoMsNow
    have hfm : fm = recordMap fallback := congrArg Prod.fst hfb
    have hblob : blobMap = (blobs ++ pre.blobs).foldl (fun mp (a, b) => if mp.contains a then mp else mp.insert a b) {} :=
      congrArg Prod.snd hfb
    let store : Store := fun a => m[a]? <|> (fm[a]? <|> none)
    let fbExtra := fallback.filter (fun (a, _) => !known.contains a)
    let all := if fbExtra.isEmpty then recArr else recArr ++ fbExtra
    have hAllEq : all = recArr ++ fbExtra := by
      dsimp only [all]; split
      · next h => rw [Array.isEmpty_iff.mp h, Array.append_empty]
      · rfl
    let roles := bindingsOf store t
    if persist then
      markPersistentAny store
      if !fbExtra.isEmpty then markPersistentAny all
      markPersistentAny roles
    let ts2 ← IO.monoMsNow
    -- Stage 2: run `buildIndex`, `keysByAddressFold`, and `keysAddressFold` concurrently!
    let idxTask ← IO.asTask (prio := .dedicated) do
      let index := buildIndex store (indexedRecordsWith store known recArr fallback)
      if persist then markPersistentAny index
      pure (⟨index, rfl⟩ : { x // x = buildIndex store (indexedRecordsWith store known recArr fallback) })
    let byATask ← IO.asTask (prio := .dedicated) do
      let byA := keysByAddressFold store roles all
      if persist then markPersistentAny byA
      pure (⟨byA, rfl⟩ : { x // x = keysByAddressFold store roles all })
    let addrTask ← IO.asTask (prio := .dedicated) do
      let addr := keysAddressFold store all
      if persist then markPersistentAny addr
      pure (⟨addr, rfl⟩ : { x // x = keysAddressFold store all })
    let ⟨index, hidx⟩ ← IO.ofExcept (← IO.wait idxTask)
    let ⟨byA, hbyA⟩ ← IO.ofExcept (← IO.wait byATask)
    let ⟨addr, haddr⟩ ← IO.ofExcept (← IO.wait addrTask)
    let ts3 ← IO.monoMsNow
    if phaseLog then
      IO.eprintln s!"[whole-fast]   streamCxPar: s1+fence={ts1 - ts0}ms mid={ts2 - ts1}ms s2={ts3 - ts2}ms"
    have hKf := keysOf_fields store roles all
    let keys : Keys .anon store roles := {
      byAddress := byA
      address := addr
      byAddress_sound := hbyA ▸ hKf.1 ▸ (keysOf store roles all).byAddress_sound
      address_sound := haddr ▸ hKf.2 ▸ (keysOf store roles all).address_sound
    }
    have hKeysEq : keys = keysOf store roles all := by
      cases h : keysOf store roles all
      simp only [keys]
      congr 1
      · exact hbyA.trans (hKf.1.symm.trans (by rw [h]))
      · exact haddr.trans (hKf.2.symm.trans (by rw [h]))
    let cx : Ctx .anon := {
      store, blob := (blobMap[·]?), roles, index, hint,
      reconstruct := projectionAddress Address.admissionHash store, keys
    }
    have hCx : cx = streamContext Address.admissionHash t pre constants blobs hint := by
      have hCx1 : cx = {
        store, blob := (blobMap[·]?), roles, index, hint,
        reconstruct := projectionAddress Address.admissionHash store,
        keys := keysOf store roles (recArr ++ fbExtra)
      } := by
        dsimp only [cx]; rw [hKeysEq, hAllEq]
      rw [hCx1]
      subst hArr; subst hm; subst hknown; subst hfm; subst hblob; subst hidx
      rfl
    if persist then
      markPersistentAny cx
    return (⟨cx, hCx⟩, ⟨extra, rfl⟩)

/-- Parallel `readStream` proved equal to `Ix.Kernel.Admission.readStream`. -/
def readStreamParIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (cxPre? : Option ({ cx : Ctx .anon //
      cx = streamContext Address.admissionHash t pre constants blobs hint } ×
      { a : Array (Address × Ixon.Constant) // a = constants.toArray }) := none)
    (hNodup? : Option (PLift (constants.map Prod.fst).Nodup) := none) :
    IO { res : Except Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) //
      res = readStream Address.admissionHash t pre constants blobs hint } := do
  let t0 ← IO.monoMsNow
  let (⟨cx, hCx⟩, ⟨recArr, hArr⟩) ←
    match cxPre? with
    | some pair => pure pair
    | none =>
      let recArr := constants.toArray
      if persist && workers > 1 then markPersistentAny recArr
      let (cxP, _) ← streamContextParIO t pre constants recArr rfl blobs hint workers persist phaseLog (fun _ => ())
      pure (cxP, ⟨recArr, rfl⟩)
  let t1 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   streamContext={t1 - t0}ms"
  let hNodupArr? : Option (PLift (recArr.toList.map Prod.fst).Nodup) :=
    hNodup?.map fun ⟨hnd⟩ => ⟨by simpa [hArr] using hnd⟩
  let ⟨r, hr⟩ ← readRecordsParIO cx pre.state recArr workers persist phaseLog hNodupArr?
  let finish (x : Except (ReadError × Nat) (State .anon × Array (CDecl .anon))) :
      Except Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) :=
    match x with
    | .ok (st, decls) =>
      if State.keepsPrelude pre.state st then .ok (evidenceOf cx st t, decls)
      else .error .preludeCopy
    | .error (e, i) => .error (.read i e)
  have hEq : finish r = readStream Address.admissionHash t pre constants blobs hint := by
    dsimp only [finish]
    rw [hr, hCx, hArr]
    rfl
  return ⟨finish r, hEq⟩

/-! ## Certified `checkDeclsIO` (Wave-Parallel Phase A + `markPersistent` + Reverse-Guided Phase B) -/

/-- Monomorphic Phase-B single-check entrypoint for `.anon` so Lean specializes
`mode := .verified` and `md := .anon` directly into `checkPendingFast`/`CoreC`. -/
@[noinline] def checkPendingAnon (fe : FEnv .anon)
    (pc : Ix.Kernel.Cached.PendingCheck .anon) (core : Ix.Kernel.Cached.CoreConfig) :
    Except (CheckError .anon) (Unit × Ix.Kernel.Cached.CState .anon) :=
  Ix.Kernel.Cached.checkPending .verified (md := .anon) fe pc { core }

/-- Monomorphic Phase-B single-record checker returning proof-carrying `RecordResult`. -/
@[inline] def checkRecordResultAnon {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {core : Ix.Kernel.Cached.CoreConfig}
    (e : Ix.Kernel.Cached.InstalledEnv .verified ev ds core)
    (k : Nat) (hk : k < e.pend.size) : Ix.Kernel.Cached.RecordResult .verified e :=
  match h : checkPendingAnon e.fe e.pend[k] core with
  | .ok ((), _) =>
    .ok ⟨k, Ix.Kernel.Cached.groupChecked_of_run .verified e hk h⟩
  | .error err => .error (err, e.pend[k].pos)

private def phaseBWorker {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {core : Ix.Kernel.Cached.CoreConfig}
    (e : Ix.Kernel.Cached.InstalledEnv .verified ev ds core)
    (nextRef : IO.Ref Nat) :
    Nat → Array (Nat × Ix.Kernel.Cached.RecordResult .verified e) →
    IO (Array (Nat × Ix.Kernel.Cached.RecordResult .verified e))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    -- Reverse-guided 1-job atomic work stealing: heavy later theories run first
    -- and fine-grained 1-job claiming eliminates straggler tail variance.
    let idx? ← nextRef.modifyGet fun cur =>
      if cur == 0 then (none, 0)
      else (some (cur - 1), cur - 1)
    match idx? with
    | none => pure acc
    | some k =>
      let acc :=
        if hk : k < e.pend.size then
          acc.push (k, checkRecordResultAnon e k hk)
        else acc
      phaseBWorker e nextRef fuel acc

/-- Output of `checkDeclsIO`, carrying the canonical `FEnv` (reused directly by
`checkTierParIO` with zero `mkFEnv` rebuild!) plus `NodupNames` and the
kernel-verified `checkDecls` equality proof. -/
structure CheckDeclsResult (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) where
  fe : FEnv .anon
  hCanon : fe = mkFEnv fe.env
  hNodup : (fe.env.consts.map (·.name)).Nodup
  hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok fe.env

/-- Certified `checkDecls` in IO: Wave-Parallel Phase A (`PhaseAPar.installParIO`),
fast `markPersistent` on `e.fe.idx`, reverse-guided atomic work-stealing Phase B,
and `fullyChecked_checkDecls` assembling the kernel-checked equality proof. -/
def checkDeclsIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false) (onPhaseBStart : IO Unit := pure ()) :
    IO (Except (CheckError .anon × Nat) (CheckDeclsResult ev ds cfg)) := do
  let maxTasks := Nat.max 1 workers
  let parRes ← match ← Ix.KernelCheck.PhaseAPar.installParIO ev ds cfg.core maxTasks persist phaseLog with
    | .error err => return .error err
    | .ok r => pure r
  let eRes := parRes.installed
  let tMP0 ← IO.monoMsNow
  if persist && maxTasks > 1 && eRes.pend.size > 64 then
    markPersistentAny eRes.fe.idx
    markPersistentAny eRes.pend
  let tMP := (← IO.monoMsNow) - tMP0
  onPhaseBStart
  -- Overlap `checkUnits ds` with Phase B (preserving exact error precedence:
  -- `collectChecks` error still takes priority over `checkUnits` error).
  let unitsTask := runPar maxTasks fun _ => Ix.Kernel.checkUnits ds
  let tB0 ← IO.monoMsNow
  let (tab, minW, maxW) ← if maxTasks == 1 || eRes.pend.size ≤ 64 then do
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.emptyWithCapacity eRes.pend.size
      for k in [0:eRes.pend.size] do
        if hk : k < eRes.pend.size then
          tab := tab.push (some (checkRecordResultAnon eRes k hk))
      pure (tab, 0, 0)
    else do
      let nextRef ← IO.mkRef eRes.pend.size
      let mut tasks := Array.emptyWithCapacity maxTasks
      for _ in [0:maxTasks] do
        tasks := tasks.push (← IO.asTask (prio := .dedicated) do
          let tw0 ← IO.monoMsNow
          let res ← phaseBWorker eRes nextRef (eRes.pend.size + 1) #[]
          pure (res, (← IO.monoMsNow) - tw0))
      let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eRes)) :=
        Array.replicate eRes.pend.size none
      let mut minW := 1000000000
      let mut maxW := 0
      for t in tasks do
        let (arr, dur) ← IO.ofExcept (← IO.wait t)
        if dur < minW then minW := dur
        if dur > maxW then maxW := dur
        for (k, r) in arr do
          tab := tab.set! k (some r)
      pure (tab, minW, maxW)
  let tB := (← IO.monoMsNow) - tB0
  let tC0 ← IO.monoMsNow
  match Ix.Kernel.Cached.collectChecks .verified eRes tab 0 (fun _ h => nomatch h) with
  | .error err =>
    let _ := unitsTask.get
    return .error err
  | .ok ⟨hAll⟩ =>
    match huT : unitsTask.get with
    | .error err => return .error err
    | .ok () =>
      have hu : Ix.Kernel.checkUnits ds = .ok () :=
        (runPar_get maxTasks _).symm.trans huT
      let tC := (← IO.monoMsNow) - tC0
      if phaseLog then
        IO.eprintln s!"[whole-fast] markP {tMP}ms; phase B {tB}ms (collect+units {tC}ms, {maxTasks}w, worker min={minW}ms max={maxW}ms)"
      let fc := Ix.Kernel.Cached.FullyChecked.assemble .verified eRes hAll
      have hDecls : Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok eRes.fe.env := by
        cases cfg with
        | mk w c =>
          exact Ix.Kernel.Cached.fullyChecked_checkDecls .verified fc hu w
      return .ok ⟨eRes.fe, parRes.hCanon, parRes.hNodup, hDecls⟩

/-! ## Single-Pass Certified `prepareRecordsFastIO` -/

/-- Pre-spawned sorted raw records & blobs for `prepareRecordsFastCore`, allowing
`FastLoad.loadVerifiedSplit` to overlap `rawRecords.qsort` with §4/§5 skip and
prefix checks while preserving exact propositional equality. -/
structure PreSortedEnv (artifact : Ixon.Env) where
  rawTask : Task (Array (Address × ByteArray))
  hRaw : rawTask.get = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  blobsTask : Task (List (Address × ByteArray))
  hBlobs : blobsTask.get = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList

def spawnPreSortedEnv (artifact : Ixon.Env) (workers : Nat) : PreSortedEnv artifact :=
  { rawTask := runPar workers fun _ =>
      (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
        fun x y => x.1.cmpBytes y.1 == .lt
    hRaw := runPar_get workers _
    blobsTask := runPar workers fun _ =>
      (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
    hBlobs := runPar_get workers _ }

/-- Parallel `Ixon.CheckOrder.wholeEnv` reusing the already-built `input` store
and overlapping `buildIndex`, `literalEdges`+`groundEdges`, and `keys.qsort`,
proved bit-for-bit equal to `Ixon.CheckOrder.wholeEnv t pre constants.toArray`. -/
private def wholeEnvParIO (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (input : RecordStore)
    (hInput : input = constants.toArray.foldl (fun m (a, c) => m.insert a c) {})
    (workers : Nat) (persist : Bool) (phaseLog : Bool) :
    IO { ord : Array Address // ord = Ixon.CheckOrder.wholeEnv t pre constants.toArray } := do
  let t0 ← IO.monoMsNow
  let store := Id.run do
    let mut store := input
    for (a, c) in pre.records do
      unless store.contains a do store := store.insert a c
    return store
  let evidence : RecordStore := pre.evidence.foldl
    (fun m (a, c) => if store.contains a then m else m.insert a c) {}
  let records := store.toArray
  let look : Store := fun a => store[a]? <|> evidence[a]?
  let roles : Bindings .anon := bindingsOf look t
  let first := pre.records.foldl (fun acc (a, c) =>
    let o := Ixon.CheckOrder.owner a c
    if acc.contains o then acc else acc.push o) #[]
  if persist && workers > 1 then
    markPersistentAny store
    markPersistentAny evidence
    markPersistentAny records
    markPersistentAny look
    markPersistentAny roles
  let t1 ← IO.monoMsNow
  let indexTask := runPar workers fun _ => buildIndex look records
  let extraTask := runPar workers fun _ =>
    Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
      (literalEdges roles.names records)
  let keysTask := runPar workers fun _ => Id.run do
    let mut keys : Array Address := Array.mkEmpty store.size
    for (a, _) in store do keys := keys.push a
    return keys.qsort (fun a b => a.cmpBytes b == .lt)
  let extra := extraTask.get
  let keysSorted := keysTask.get
  let t2 ← IO.monoMsNow
  let ordered := Ixon.CheckOrder.postorder store extra (first ++ keysSorted) store.size
  let t3 ← IO.monoMsNow
  let index := indexTask.get
  let t4 ← IO.monoMsNow
  let res := Id.run do
    let mut seen : Std.HashSet Address := {}
    let mut out : Array Address := #[]
    for address in ordered do
      if seen.contains address then continue
      seen := seen.insert address
      out := out.push address
      for r in Ixon.CheckOrder.recursorRecords index address do
        unless seen.contains r || !store.contains r do
          seen := seen.insert r
          out := out.push r
    let mut projections : Array Address := #[]
    for (a, c) in records do
      let o := Ixon.CheckOrder.owner a c
      if o != a && seen.contains o && !seen.contains a then projections := projections.push a
    projections := projections.qsort (fun x y => x.cmpBytes y == .lt)
    return (out ++ projections).filter input.contains
  let t5 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[whole-fast]   wholeEnvPar: setup={t1 - t0}ms extra+keys={t2 - t1}ms postorder={t3 - t2}ms idxWait={t4 - t3}ms finish={t5 - t4}ms"
  have hEq : res = Ixon.CheckOrder.wholeEnv t pre constants.toArray := by
    have hIdx : index = buildIndex look records := runPar_get workers _
    have hExt : extra = Ixon.CheckOrder.mergeEdges (Ixon.CheckOrder.groundEdges roles.names)
        (literalEdges roles.names records) := runPar_get workers _
    have hKeys : keysSorted = Id.run (do
        let mut keys : Array Address := Array.mkEmpty store.size
        for (a, _) in store do keys := keys.push a
        return keys.qsort (fun a b => a.cmpBytes b == .lt)) := runPar_get workers _
    have hOrd : ordered = Ixon.CheckOrder.order store extra first := by
      unfold Ixon.CheckOrder.order
      dsimp only [ordered]
      rw [hKeys]
      rfl
    dsimp only [res]
    rw [hOrd, hIdx, hExt]
    unfold Ixon.CheckOrder.wholeEnv
    dsimp only [store, evidence, records, look, roles, first]
    subst hInput
    rfl
  return ⟨res, hEq⟩

/-- Result of single-pass `prepareRecordsFastIO`, carrying erased proofs of
`Artifact.prepareRecords`, `AllVerified` on the ordered records, blob
authentication, `admitBinding`, and `Nodup` on decoded addresses. -/
structure FastPrepared (artifact : Ixon.Env) (limits : Limits) where
  input : Artifact.PreparedRecords
  hPrep : Artifact.prepareRecords artifact limits = .ok input
  hOrd : AllVerified limits input.prepared.records input.constants
  hBlobs : firstMismatch Address.admissionHash 0 input.prepared.blobs = none
  hAdmit : admitBinding Address.admissionHash input.prepared.binding = .ok input.prepared.table
  hNodup : (input.constants.map Prod.fst).Nodup

private def prepareRecordsFastCore (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat) (persist : Bool)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Artifact.Error (Option (FastPrepared artifact limits))) := do
  let t0 ← IO.monoMsNow
  match hrb : artifact.roleBinding with
  | none => return .error .missingBinding
  | some raw =>
    let binding : Ix.Kernel.Admission.Binding := ⟨raw.address, raw.bytes⟩
    let ⟨rawRecords, hRawEq, blobs, hBlobsEq⟩ :
        (rawR : Array (Address × ByteArray)) ×
        PLift (rawR = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
          fun x y => x.1.cmpBytes y.1 == .lt) ×
        (bl : List (Address × ByteArray)) ×
        PLift (bl = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList) :=
      match preSorted? with
      | some ps => ⟨ps.rawTask.get, ⟨ps.hRaw⟩, ps.blobsTask.get, ⟨ps.hBlobs⟩⟩
      | none =>
        let blobsTask := runPar workers fun _ =>
          (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
        let rawR := (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
          fun x y => x.1.cmpBytes y.1 == .lt
        ⟨rawR, ⟨rfl⟩, blobsTask.get, ⟨runPar_get workers _⟩⟩
    have hRawEq' : rawRecords = (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
        fun x y => x.1.cmpBytes y.1 == .lt := hRawEq.down
    have hBlobsEq' : blobs = (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList :=
      hBlobsEq.down
    -- Overlap `preflight` + `uniqueKeys` + `matchBlobs` (~55ms) with `matchVerified`
    -- + `store+prelude` + `wholeEnvParIO`, preserving exact error precedence!
    let preTask := runPar workers fun _ =>
      (preflight limits rawRecords.toList blobs,
       uniqueKeys rawRecords.toList blobs,
       matchBlobs vbMap blobs)
    have hPreTask : preTask.get =
        (preflight limits rawRecords.toList blobs,
         uniqueKeys rawRecords.toList blobs,
         matchBlobs vbMap blobs) := runPar_get workers _
    let t1 ← IO.monoMsNow
    match matchVerified limits vcMap rawRecords.toList with
    | none =>
      match hpreT : preTask.get.1 with
      | .error e => return .error (.bytes e)
      | .ok () =>
        match huniqT : preTask.get.2.1 with
        | .error e => return .error (.bytes e)
        | .ok () => return .ok none
    | some ⟨constants, hRawVer, hRawIn⟩ =>
      have hDecW : decodeWithin limits rawRecords.toList = .ok constants :=
        hRawVer.decodeWithin_ok
      match hadm : admitBinding Address.admissionHash binding with
      | .error e =>
        match preTask.get.1 with
        | .error e' => return .error (.bytes e')
        | .ok () =>
          match preTask.get.2.1 with
          | .error e' => return .error (.bytes e')
          | .ok () => return .error (.binding e)
      | .ok table =>
        match hlvl : admitLevels constants with
        | .error e =>
          match preTask.get.1 with
          | .error e' => return .error (.bytes e')
          | .ok () =>
            match preTask.get.2.1 with
            | .error e' => return .error (.bytes e')
            | .ok () => return .error (.admission e)
        | .ok () =>
          let t2 ← IO.monoMsNow
          let store : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
          match hcb : Artifact.checkBindings table store with
          | .error e =>
            match preTask.get.1 with
            | .error e' => return .error (.bytes e')
            | .ok () =>
              match preTask.get.2.1 with
              | .error e' => return .error (.bytes e')
              | .ok () => return .error e
          | .ok () =>
            match hpr : Ix.RoleBinding.preludeRecords table (store[·]?) Ix.Kernel.preludeShape with
            | .error e =>
              match preTask.get.1 with
              | .error e' => return .error (.bytes e')
              | .ok () =>
                match preTask.get.2.1 with
                | .error e' => return .error (.bytes e')
                | .ok () => return .error (.prelude e)
            | .ok preRecords =>
              match hrp : readPrelude table preRecords #[] blobs with
              | .error e =>
                match preTask.get.1 with
                | .error e' => return .error (.bytes e')
                | .ok () =>
                  match preTask.get.2.1 with
                  | .error e' => return .error (.bytes e')
                  | .ok () => return .error (.prelude e)
              | .ok pre =>
                match hcps : checkPreludeShape pre with
                | .error e =>
                  match preTask.get.1 with
                  | .error e' => return .error (.bytes e')
                  | .ok () =>
                    match preTask.get.2.1 with
                    | .error e' => return .error (.bytes e')
                    | .ok () => return .error (.prelude e)
                | .ok () =>
                  match hcfr : checkFallbackRecursors pre with
                  | .error e =>
                    match preTask.get.1 with
                    | .error e' => return .error (.bytes e')
                    | .ok () =>
                      match preTask.get.2.1 with
                      | .error e' => return .error (.bytes e')
                      | .ok () => return .error (.prelude e)
                  | .ok () =>
                    match hcpp : Artifact.checkPreludePinned table preRecords with
                    | .error e =>
                      match preTask.get.1 with
                      | .error e' => return .error (.bytes e')
                      | .ok () =>
                        match preTask.get.2.1 with
                        | .error e' => return .error (.bytes e')
                        | .ok () => return .error e
                    | .ok () =>
                      let t3 ← IO.monoMsNow
                      have hStoreInput : store = constants.toArray.foldl (fun m (a, c) => m.insert a c) {} := by
                        rw [← Array.foldl_toList]
                      let ⟨order, hOrderEq⟩ ← wholeEnvParIO table pre constants store hStoreInput
                        workers persist phaseLog
                      let t4 ← IO.monoMsNow
                      -- Join `preTask` now (already finished while `wholeEnvParIO` ran!).
                      match hpreT : preTask.get.1 with
                      | .error e => return .error (.bytes e)
                      | .ok () =>
                        have hpre : preflight limits rawRecords.toList blobs = .ok () := by
                          rw [hPreTask] at hpreT; exact hpreT
                        match huniqT : preTask.get.2.1 with
                        | .error e => return .error (.bytes e)
                        | .ok () =>
                          have huniq : uniqueKeys rawRecords.toList blobs = .ok () := by
                            rw [hPreTask] at huniqT; exact huniqT
                          match hmbT : preTask.get.2.2 with
                          | none => return .ok none
                          | some ⟨hBlobs⟩ =>
                            have hAuth : authenticate Address.admissionHash rawRecords.toList blobs = .ok () :=
                              authenticate_ok_of_none (hRawVer.firstMismatch_none 0) hBlobs
                            if hsz : (order.size == rawRecords.size) = true then
                              match hmat : Artifact.materializeOrder artifact store order with
                              | .error e => return .error e
                              | .ok (ordered, decoded) =>
                                let t5 ← IO.monoMsNow
                                if phaseLog then
                                  IO.eprintln s!"[whole-fast] prep: sort+pre={t1 - t0}ms \
match={t2 - t1}ms store+prelude={t3 - t2}ms wholeEnv={t4 - t3}ms mat={t5 - t4}ms"
                                let hints := Hints.ofStore store artifact.anonHints
                                let input : Artifact.PreparedRecords := {
                                  prepared := { binding, table, pre, records := ordered, blobs, hints }
                                  constants := decoded
                                }
                                have hPrep : Artifact.prepareRecords artifact limits = .ok input := by
                                  unfold Artifact.prepareRecords Artifact.prepareRecordsFor
                                  dsimp only [binding, store, hints, input] at *
                                  rw [← hRawEq', ← hBlobsEq']
                                  simp only [hrb, hpre, huniq, hAuth, hadm, hDecW, hlvl, hcb, hpr,
                                    hrp, hcps, hcfr, hcpp, ← hOrderEq, hsz, hmat,
                                    bind, Except.bind, Except.mapError, pure, Except.pure,
                                    ite_true]
                                if hchk : checkOrderedRawPar limits vcMap workers ordered = true then
                                  let t6 ← IO.monoMsNow
                                  if phaseLog then
                                    IO.eprintln s!"[whole-fast]   match2={t6 - t5}ms"
                                  have hStoreP : ∀ a c, store[a]? = some c →
                                      vcMap[a]?.map (VerifiedConst.const) = some c :=
                                    foldl_insert_mem_prop constants {}
                                      (fun _ _ h => by simp at h) hRawIn
                                  have hMatSound := materializeOrder_sound artifact store order hmat hStoreP
                                  have hChkGo : checkOrderedRawGo limits vcMap ordered = true :=
                                    (checkOrderedRawPar_eq limits vcMap workers ordered).symm.trans hchk
                                  have hOrd : AllVerified limits ordered decoded :=
                                    allVerified_of_checkOrderedRaw hChkGo hMatSound.1 hMatSound.2.1
                                  return .ok (some ⟨input, hPrep, hOrd, hBlobs, hadm, hMatSound.2.2⟩)
                                else return .ok none
                            else
                              return .error (.coverage "record order does not cover the artifact")

def prepareRecordsFastIO (artifact : Ixon.Env) (limits : Limits)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat := limits.workers.getD 32)
    (persist : Bool := workers > 1)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Artifact.Error (FastPrepared artifact limits)) := do
  match ← prepareRecordsFastCore artifact limits vcMap vbMap workers persist phaseLog preSorted? with
  | .error e => return .error e
  | .ok (some fp) => return .ok fp
  | .ok none =>
    let rawRecords := artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)
    let blobs := artifact.blobs.toArray
    match buildVerifiedCaches limits rawRecords blobs workers with
    | some (vc', vb') =>
      match ← prepareRecordsFastCore artifact limits vc' vb' workers persist phaseLog preSorted? with
      | .error e => return .error e
      | .ok (some fp) => return .ok fp
      | .ok none =>
        match Artifact.prepareRecordsPar artifact limits with
        | .error e => return .error e
        | .ok _ => return .error (.coverage "verified cache miss after rebuild")
    | none =>
      match Artifact.prepareRecordsPar artifact limits with
      | .error e => return .error e
      | .ok _ => return .error (.coverage "verified cache build failed")

/-! ## Single-Pass Certified Tiered & Logical Admission -/

/-- Single-pass certified tiered admission: runs `partitionTier`, `fenceOf`,
`readStreamParIO`, `checkDeclsIO`, `readTier`, and `checkTierC` ONCE each,
producing a genuine `Artifact.TierReceipt artifact limits` plus its partition
and equality `receipt.prepared = fp.input.prepared`. -/
def checkTieredFastIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (ptPre? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier fp.input.constants } := none)
    (onBeforePhaseA : IO Unit := pure ()) :
    IO (Except Artifact.TierError
      ({ receipt : Artifact.TierReceipt artifact limits //
          receipt.prepared = fp.input.prepared } ×
        { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } ×
        FEnv .anon)) := do
  let p := fp.input.prepared
  let t0 ← IO.monoMsNow
  let ⟨(logical, tier), hpart⟩ :
      { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
        pt = partitionTier fp.input.constants } :=
    match ptPre? with
    | some pt => pt
    | none => ⟨partitionTier fp.input.constants, rfl⟩
  have hpart' : partitionTier fp.input.constants = (logical, tier) := hpart.symm
  if hlen : (logical.length + tier.size == fp.input.constants.length) = true then
      -- Mark `recArr` persistent once, then overlap `streamContextParIO` Stage 1
      -- (`recordMap`, `known`, `fm+blobMap`) with `fenceOfPar` and `preUniqTask`,
      -- followed by Stage 2 (`buildIndex` || `keysByAddress` || `keysAddress`)!
      let recArr := logical.toArray
      if persist && workers > 1 then
        markPersistentAny recArr
      let preUniqTask := runPar workers fun _ =>
        (preflight limits p.records p.blobs, uniqueKeys p.records p.blobs)
      let (cxPre, ⟨fenceRes, hFenceEq⟩) ← streamContextParIO p.table p.pre logical recArr rfl p.blobs p.hints.lookup
        workers persist phaseLog (fun _ => fenceOfPar workers recArr tier)
      match hfencePar : fenceRes with
      | some (a, dep) =>
        let _ := preUniqTask.get
        return .error (.admission (.fence a dep))
      | none =>
        have hfence : fenceOf logical tier = none := by
          have h1 : fenceOf recArr.toList tier = none :=
            (fenceOfPar_eq workers recArr tier).symm.trans (hFenceEq.symm.trans hfencePar)
          simpa [recArr] using h1
        have hLogicalNodup : (logical.map Prod.fst).Nodup := by
          have h0 := partitionTier_fst_nodup fp.hNodup
          simpa [hpart'] using h0
        let t1 ← IO.monoMsNow
        let ⟨readRes, hReadEq⟩ ← readStreamParIO p.table p.pre logical p.blobs p.hints.lookup
          workers persist phaseLog (some (cxPre, ⟨recArr, rfl⟩)) (some ⟨hLogicalNodup⟩)
        let t2 ← IO.monoMsNow
        match hrr : readRes with
        | .error e =>
          let _ := preUniqTask.get
          return .error (.preparation (.admission e))
        | .ok (ev, decls) =>
          have hRead : readStream Address.admissionHash p.table p.pre logical p.blobs p.hints.lookup =
              .ok (ev, decls) := hReadEq.symm.trans hrr
          let prepDecls := Ix.Kernel.Frontend.preparePrelude p.pre.ix decls
          match hev : Artifact.checkEvidence p.table ev prepDecls with
          | .error e =>
            let _ := preUniqTask.get
            return .error (.preparation e)
          | .ok () =>
            have hPrepTiered : Artifact.prepareTiered artifact limits = .ok p := by
              unfold Artifact.prepareTiered Artifact.prepareTieredFor
              change (do
                let input ← (Artifact.prepareRecords artifact limits).mapError Artifact.TierError.preparation
                let p₀ := input.prepared
                let (l₀, t₀) := partitionTier input.constants
                unless l₀.length + t₀.size == input.constants.length do
                  throw (Artifact.TierError.preparation (.coverage "tier partition does not cover every input record"))
                if let some (address, dependency) := fenceOf l₀ t₀ then
                  throw (Artifact.TierError.admission (.fence address dependency))
                let (evidence, declarations) ← (readStream Address.admissionHash p₀.table p₀.pre
                  l₀ p₀.blobs p₀.hints.lookup).mapError (Artifact.TierError.preparation ∘ Artifact.Error.admission)
                (Artifact.checkEvidence p₀.table evidence
                  (Ix.Kernel.Frontend.preparePrelude p₀.pre.ix declarations)).mapError Artifact.TierError.preparation
                return p₀) = .ok p
              rw [fp.hPrep]
              dsimp only [p, prepDecls] at hRead hev ⊢
              simp only [bind, Except.bind, Except.mapError, hpart', hlen, hfence,
                hRead, hev, pure, Except.pure, ite_true]
            let t2b ← IO.monoMsNow
            match p.admitPins pins with
            | .error e =>
              let _ := preUniqTask.get
              return .error (.preparation e)
            | .ok () =>
              have hPreUniq : preUniqTask.get = (preflight limits p.records p.blobs, uniqueKeys p.records p.blobs) :=
                runPar_get workers _
              match hpreBT : preUniqTask.get.1 with
              | .error e => return .error (.admission (.entry (Admission.Error.ofBytes e)))
              | .ok () =>
                have hpreB : preflight limits p.records p.blobs = .ok () := by
                  rw [hPreUniq] at hpreBT; exact hpreBT
                match huniqBT : preUniqTask.get.2 with
                | .error e => return .error (.admission (.entry (Admission.Error.ofBytes e)))
                | .ok () =>
                  have huniqB : uniqueKeys p.records p.blobs = .ok () := by
                    rw [hPreUniq] at huniqBT; exact huniqBT
                  let t' := p.table
                  have hadmB : admitBinding Address.admissionHash p.binding = .ok t' := fp.hAdmit
                  have htEq : t' = p.table := rfl
                  match hpfB : p.preludeFor t' with
                  | .error e => return .error (.admission (.entry (.prelude e)))
                  | .ok pre' =>
                    have hpreEq : pre' = p.pre := by
                      unfold Artifact.Prepared.preludeFor at hpfB
                      by_cases htb : (t'.toBytes == p.binding.bytes) = true
                      · simp [htb, pure, Except.pure] at hpfB; exact hpfB.symm
                      · simp [htb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpfB
                    let t2c ← IO.monoMsNow
                    if phaseLog then
                      IO.eprintln s!"[whole-fast] part+fence={t1 - t0}ms readStream={t2 - t1}ms ({decls.size} decls) checkEv={t2b - t2}ms pre+uniq={t2c - t2b}ms"
                    -- Spawn deferred statement Merkle tasks NOW (right as Phase A starts)
                    -- so they execute on idle cores during serial `commitWindow` instead of
                    -- contending with `streamContextParIO` / `fenceOfPar` / `readRecordsParIO`!
                    onBeforePhaseA
                    -- Spawn tier reading only AFTER `checkDeclsIO` finishes Phase A
                    -- and single-threaded `markPersistentAny eRes.fe.idx`/`eRes.pend`,
                    -- overlapping Phase B without ever racing with `markPersistentAny`.
                    let tierFn : Unit → Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon)) :=
                      fun _ =>
                        let tierCx := streamContext Address.admissionHash p.table p.pre
                          fp.input.constants p.blobs p.hints.lookup
                        readTier tierCx tier
                    let tierTaskRef : IO.Ref (Option
                        { t : Task (Except (Nat × ReadError) (Array (Nat × Tier.TierDecl .anon))) //
                          t.get = tierFn () }) ← IO.mkRef none
                    let onPhaseBStart : IO Unit := do
                      tierTaskRef.set (some ⟨runPar workers tierFn, runPar_get workers tierFn⟩)
                    match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog onPhaseBStart with
                    | .error (e, idx) =>
                      if let some ⟨t, _⟩ ← tierTaskRef.get then
                        let _ := t.get
                      return .error (.admission (.entry (.kernel e idx)))
                    | .ok cRes =>
                      let logicalEnv := cRes.fe.env
                      let hDecls := cRes.hDecls
                      let t3 ← IO.monoMsNow
                      let ⟨tierTask, hTierTask⟩ ← match ← tierTaskRef.get with
                        | some pair => pure pair
                        | none => pure ⟨runPar workers tierFn, runPar_get workers tierFn⟩
                      match hrtTask : tierTask.get with
                      | .error (i, e) => return .error (.admission (.read i e))
                      | .ok tds =>
                        have hrt : readTier (streamContext Address.admissionHash p.table p.pre
                            fp.input.constants p.blobs p.hints.lookup) tier = .ok tds :=
                          hTierTask.symm.trans hrtTask
                        let t4 ← IO.monoMsNow
                        match ← Ix.KernelCheck.PhaseAPar.checkTierParIO cRes.fe cRes.hCanon
                            cRes.hNodup (tds.toList.map (·.2)) limits.fold.core workers persist phaseLog with
                        | .error (e, k) =>
                          return .error (.admission (.tier e ((tds[k]?.map (·.1)).getD k)))
                        | .ok ⟨(_, ts), hctPar⟩ =>
                          have hct : Ix.Kernel.Tier.checkTierC (Ix.Kernel.mkFEnv logicalEnv)
                              (tds.toList.map (·.2)) limits.fold.core = .ok (_, ts) := by
                            simpa [logicalEnv, ← cRes.hCanon] using hctPar
                          let t5 ← IO.monoMsNow
                          if phaseLog then
                            IO.eprintln s!"[whole-fast] readTierWait={t4 - t3}ms checkTierPar={t5 - t4}ms ({ts.length} tier)"
                          have hAuthB : authenticate Address.admissionHash p.records p.blobs = .ok () :=
                            authenticate_ok_of_none (fp.hOrd.firstMismatch_none 0) fp.hBlobs
                          have hDecB : decodeWithin limits p.records = .ok fp.input.constants :=
                            fp.hOrd.decodeWithin_ok
                          have hChecked : checkBytesTieredUsing p.preludeFor Address.admissionHash
                              p.binding limits p.records p.blobs p.hints.lookup = .ok (logicalEnv, ts) := by
                            unfold checkBytesTieredUsing
                            simp only [hpreB, huniqB, hAuthB, hadmB, hpfB, hDecB,
                              bind, Except.bind, Except.mapError]
                            rw [htEq, hpreEq]
                            unfold checkConstantsTiered
                            rw [hpart']
                            dsimp only
                            rw [hfence]
                            dsimp only
                            have hCW : checkConstantsWith Address.admissionHash p.table p.pre logical
                                p.blobs p.hints.lookup limits.fold = .ok logicalEnv := by
                              unfold checkConstantsWith
                              rw [hRead]
                              simp only [bind, Except.bind, Except.mapError]
                              exact congrArg (Except.mapError _) hDecls
                            rw [hCW]
                            dsimp only [Except.mapError, bind, Except.bind]
                            rw [hrt]
                            dsimp only [Except.mapError, bind, Except.bind]
                            rw [hct]
                            rfl
                          return .ok (⟨⟨p, logicalEnv, ts, hPrepTiered, hChecked⟩, rfl⟩,
                            ⟨(logical, tier), hpart⟩, cRes.fe)
    else
      return .error (.preparation (.coverage "tier partition does not cover every input record"))

/-- Single-pass certified logical (non-tiered) admission: runs `readStreamParIO`
and `checkDeclsIO` ONCE, producing a genuine `Artifact.Receipt artifact limits`. -/
def checkLogicalFastIO (artifact : Ixon.Env) (limits : Limits)
    (fp : FastPrepared artifact limits) (pins : RolePins)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
    IO (Except Artifact.Error
      ({ receipt : Artifact.Receipt artifact limits //
          receipt.prepared = fp.input.prepared } × FEnv .anon)) := do
  let p := fp.input.prepared
  let t0 ← IO.monoMsNow
  match hpreB : preflight limits p.records p.blobs with
  | .error e => return .error (.admission (Admission.Error.ofBytes e))
  | .ok () =>
    match huniqB : uniqueKeys p.records p.blobs with
    | .error e => return .error (.admission (Admission.Error.ofBytes e))
    | .ok () =>
      match hadmB : admitBinding Address.admissionHash p.binding with
      | .error e => return .error (.admission (.binding e))
      | .ok t' =>
        have htEq : t' = p.table :=
          Except.ok.inj (hadmB.symm.trans fp.hAdmit)
        let ⟨readRes, hReadEq⟩ ← readStreamParIO p.table p.pre fp.input.constants p.blobs p.hints.lookup
          workers persist phaseLog none (some ⟨fp.hNodup⟩)
        let t1 ← IO.monoMsNow
        match hrr : readRes with
        | .error e => return .error (.admission e)
        | .ok (ev, decls) =>
          have hRead : readStream Address.admissionHash p.table p.pre fp.input.constants
              p.blobs p.hints.lookup = .ok (ev, decls) := hReadEq.symm.trans hrr
          let prepDecls := Ix.Kernel.Frontend.preparePrelude p.pre.ix decls
          have hAuthB : authenticate Address.admissionHash p.records p.blobs = .ok () :=
            authenticate_ok_of_none (fp.hOrd.firstMismatch_none 0) fp.hBlobs
          have hDecB : decodeWithin limits p.records = .ok fp.input.constants :=
            fp.hOrd.decodeWithin_ok
          have hPW : prepareWith Address.admissionHash p.binding p.pre limits p.records p.blobs
              p.hints.lookup = .ok (ev, prepDecls) := by
            unfold prepareWith
            simp only [hpreB, huniqB, hAuthB, hadmB, hDecB, bind, Except.bind, Except.mapError]
            rw [htEq, hRead]
            rfl
          match hev : Artifact.checkEvidence p.table ev prepDecls with
          | .error e => return .error e
          | .ok () =>
            have hPrep : Artifact.prepare artifact limits = .ok p := by
              unfold Artifact.prepare Artifact.prepareFor
              change (do
                let input ← Artifact.prepareRecords artifact limits
                let p₀ := input.prepared
                let (evidence, declarations) ← (prepareWith Address.admissionHash p₀.binding p₀.pre limits
                  p₀.records p₀.blobs p₀.hints.lookup).mapError .admission
                Artifact.checkEvidence p₀.table evidence declarations
                return p₀) = .ok p
              rw [fp.hPrep]
              dsimp only [p] at hPW hev ⊢
              simp only [hPW, hev, bind, Except.bind, Except.mapError, pure, Except.pure]
            match p.admitPins pins with
            | .error e => return .error e
            | .ok () =>
              if phaseLog then
                IO.eprintln s!"[whole-fast] readStream={t1 - t0}ms ({decls.size} decls)"
              match ← checkDeclsIO ev prepDecls limits.fold workers persist phaseLog with
              | .error (e, idx) => return .error (.admission (.kernel e idx))
              | .ok cRes =>
                let target := cRes.fe.env
                have hDecls := cRes.hDecls
                have hChecked : checkBytesWith Address.admissionHash p.binding p.pre limits
                    p.records p.blobs p.hints.lookup = .ok target := by
                  unfold checkBytesWith
                  simp only [hPW, bind, Except.bind, Except.mapError, hDecls, target]
                return .ok (⟨⟨p, target, hPrep, hChecked⟩, rfl⟩, cRes.fe)

/-! ## Parallel `Merkle.root` Proved Equal to `Ix.HostAdmission.Merkle.root` -/

private def mapParList {α β : Type} (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 || xs.length ≤ 512 then
    xs.map f
  else
    let chunk := Nat.max 256 ((xs.length + workers - 1) / workers)
    let tasks := (chunksOfList (chunk - 1) xs).map fun c => Task.spawn fun _ => c.map f
    (tasks.map Task.get).flatten

private theorem map_flatten_eq {α β : Type} (f : α → β) :
    ∀ (cs : List (List α)), (cs.map fun c => c.map f).flatten = cs.flatten.map f
  | [] => rfl
  | c :: rest => by rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, map_flatten_eq f rest]

private theorem mapParList_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapParList workers f xs = xs.map f := by
  unfold mapParList
  split
  · rfl
  · simp only [List.map_map, Function.comp_def, spawn_get_eq]
    rw [map_flatten_eq, chunksOfList_flatten]

private theorem nextSpec_append_even : ∀ (l₁ l₂ : List Address),
    l₁.length % 2 = 0 →
    Ix.HostAdmission.Merkle.nextSpec (l₁ ++ l₂) =
      Ix.HostAdmission.Merkle.nextSpec l₁ ++ Ix.HostAdmission.Merkle.nextSpec l₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, l₂, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, Ix.HostAdmission.Merkle.nextSpec, nextSpec_append_even rest l₂ h']

private def chunksEven {α : Type} (pairs : Nat) : List α → List (List α)
  | [] => []
  | a :: l =>
    let k := 2 * (pairs + 1)
    (a :: l).take k :: chunksEven pairs ((a :: l).drop k)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem nextSpec_chunksEven (pairs : Nat) :
    ∀ (xs : List Address),
      ((chunksEven pairs xs).map Ix.HostAdmission.Merkle.next).flatten =
        Ix.HostAdmission.Merkle.nextSpec xs
  | [] => by simp [chunksEven, Ix.HostAdmission.Merkle.nextSpec]
  | a :: l => by
    rw [chunksEven, List.map_cons, List.flatten_cons, Ix.HostAdmission.Merkle.next_eq,
      nextSpec_chunksEven pairs ((a :: l).drop (2 * (pairs + 1)))]
    by_cases hlen : 2 * (pairs + 1) ≤ (a :: l).length
    · have he : ((a :: l).take (2 * (pairs + 1))).length % 2 = 0 := by
        rw [List.length_take, Nat.min_eq_left hlen]; omega
      rw [← nextSpec_append_even _ _ he, List.take_append_drop]
    · have hge : (a :: l).length ≤ 2 * (pairs + 1) := Nat.le_of_not_le hlen
      rw [List.take_of_length_le hge, List.drop_of_length_le hge]
      simp [Ix.HostAdmission.Merkle.nextSpec]
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private def nextPar (workers : Nat) (xs : List Address) : List Address :=
  if workers ≤ 1 || xs.length ≤ 512 then
    Ix.HostAdmission.Merkle.next xs
  else
    let pairs := Nat.max 128 ((xs.length / 2 + workers - 1) / workers)
    let tasks := (chunksEven (pairs - 1) xs).map fun c =>
      Task.spawn fun _ => Ix.HostAdmission.Merkle.next c
    (tasks.map Task.get).flatten

private theorem nextPar_eq (workers : Nat) (xs : List Address) :
    nextPar workers xs = Ix.HostAdmission.Merkle.next xs := by
  unfold nextPar
  split
  · rfl
  · simp only [List.map_map, Function.comp_def, spawn_get_eq]
    rw [nextSpec_chunksEven, Ix.HostAdmission.Merkle.next_eq]

private def treePar (workers : Nat) : List Address → Option Address
  | [] => none
  | [a] => some a
  | a :: b :: rest =>
    have hlt : (nextPar workers (a :: b :: rest)).length < (a :: b :: rest).length := by
      rw [nextPar_eq]; exact Ix.HostAdmission.Merkle.next_length_lt a b rest
    treePar workers (nextPar workers (a :: b :: rest))
termination_by xs => xs.length

private theorem treePar_eq (workers : Nat) (xs : List Address) :
    treePar workers xs = Ix.HostAdmission.Merkle.tree xs := by
  induction xs using Ix.HostAdmission.Merkle.tree.induct with
  | case1 => simp [treePar, Ix.HostAdmission.Merkle.tree]
  | case2 a => simp [treePar, Ix.HostAdmission.Merkle.tree]
  | case3 a b rest ih =>
    rw [treePar, Ix.HostAdmission.Merkle.tree, nextPar_eq]
    exact ih

private def merkleRootPar (workers : Nat) (addresses : Array Address) :
    Except String (Option Address) := do
  for address in addresses do
    unless address.hash.size == 64 do throw "host root: address width is not 64 bytes"
  let sorted := addresses.qsort fun a b => @BEq.beq Ordering instBEqOfDecidableEq (a.cmpBytes b) .lt
  let unique := sorted.foldl (fun (out : List Address) a =>
    if out.head? == some a then out else a :: out) [] |>.reverse
  return treePar workers (mapParList workers Ix.HostAdmission.Merkle.leaf unique)

private theorem merkleRootPar_eq (workers : Nat) (addresses : Array Address) :
    merkleRootPar workers addresses = Ix.HostAdmission.Merkle.root addresses := by
  unfold merkleRootPar Ix.HostAdmission.Merkle.root
  simp only [treePar_eq, mapParList_eq]

/-! ## Zero-Decode Parallel `statementOfFastIO` & `certifyFastIO` -/

private theorem require_eq_ok {P : Prop} [Decidable P] (msg : String) (h : P) :
    Ix.HostAdmission.require P msg = .ok ⟨h⟩ := by
  unfold Ix.HostAdmission.require
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem forIn_option_eq_ok {α ε : Type} (o : Option α)
    (f : α → PUnit → Except ε (ForInStep PUnit))
    (hf : ∀ a, o = some a → f a () = pure (ForInStep.yield ())) :
    forIn o () f = Except.ok () := by
  cases o with
  | none => rfl
  | some a =>
    simp [forIn, forIn', hf a rfl]
    rfl

private theorem componentsOf_logical_ok (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.Receipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (all : Std.HashSet Address) (root spec : Address)
    (hclosed : artifact.assumptions.isEmpty = true)
    (hall : Ix.HostAdmission.unique (receipt.prepared.records.map (·.1)) = .ok all)
    (hmw : ∀ m, artifact.main = some m → (m.hash.size == 64) = true)
    (hmem : Ix.HostAdmission.MainMember artifact.main (receipt.prepared.records.map (·.1)))
    (hroot : Ix.HostAdmission.Merkle.root (receipt.prepared.records.map (·.1)).toArray = .ok (some root))
    (hspec : Ix.SpecDigest.specDigest = .ok spec)
    (hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants)
    (hKeys : constants.map (·.1) = receipt.prepared.records.map (·.1))
    (htier : (constants.any fun (_, c) => isTierInfo c.info) = false) :
    Ix.HostAdmission.statementOf artifact limits (.logical receipt) =
      .ok { kind := .logical, hostSpecDigest := spec,
            bindingHash := receipt.prepared.binding.address,
            contentRoot := root, main := artifact.main } := by
  let r : Ix.HostAdmission.Run artifact limits := .logical receipt
  have hrc : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" = .ok ⟨hclosed⟩ := by
    unfold Ix.HostAdmission.require; simp [hclosed]
  have hall' : Ix.HostAdmission.unique (r.prepared.records.map (·.1)) = .ok all := hall
  have hrm : Ix.HostAdmission.require
      (Ix.HostAdmission.MainMember artifact.main (r.prepared.records.map (·.1)))
      "host statement: main is not an actual input record" = .ok ⟨hmem⟩ :=
    require_eq_ok _ hmem
  have hroot' : Ix.HostAdmission.Merkle.root (r.prepared.records.map (·.1)).toArray = .ok (some root) := hroot
  have hDecPar' : Artifact.decodeRecordsPar limits r.prepared.records = .ok constants := hDecPar
  have hrk : Ix.HostAdmission.require
      (constants.map (·.1) = r.prepared.records.map (·.1))
      "host statement: decoded records changed input coverage" = .ok ⟨hKeys⟩ :=
    require_eq_ok _ hKeys
  change Ix.HostAdmission.statementOf artifact limits r = _
  unfold Ix.HostAdmission.statementOf Ix.HostAdmission.componentsOf
  rw [hrc]; dsimp only [bind, Except.bind]
  rw [hall']; dsimp only [bind, Except.bind]
  rw [forIn_option_eq_ok artifact.main _ (fun m hm => by simp [hmw m hm])]
  dsimp only [bind, Except.bind]
  rw [hrm]; dsimp only [bind, Except.bind]
  split
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i root1 hroot1
    have : root1 = root := Option.some.inj (Except.ok.inj (hroot1.symm.trans hroot'))
    subst this
    split
    · rename_i he; rw [hspec] at he; cases he
    · rename_i spec1 hspec1
      have : spec1 = spec := Except.ok.inj (hspec1.symm.trans hspec)
      subst this
      split
      · rename_i he; rw [hDecPar'] at he; cases he
      · rename_i cs1 hcs1
        have : cs1 = constants := Except.ok.inj (hcs1.symm.trans hDecPar')
        subst this
        rw [hrk]; dsimp only [bind, Except.bind]
        dsimp only [r]
        split
        · rfl
        · rename_i hnt; exact absurd htier hnt

private theorem componentsOf_tiered_ok (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (all partition : Std.HashSet Address) (root spec : Address)
    (l t : Option Address)
    (hclosed : artifact.assumptions.isEmpty = true)
    (hall : Ix.HostAdmission.unique (receipt.prepared.records.map (·.1)) = .ok all)
    (hmw : ∀ m, artifact.main = some m → (m.hash.size == 64) = true)
    (hmem : Ix.HostAdmission.MainMember artifact.main (receipt.prepared.records.map (·.1)))
    (hroot : Ix.HostAdmission.Merkle.root (receipt.prepared.records.map (·.1)).toArray = .ok (some root))
    (hspec : Ix.SpecDigest.specDigest = .ok spec)
    (hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants)
    (hKeys : constants.map (·.1) = receipt.prepared.records.map (·.1))
    (htier : (constants.any fun (_, c) => isTierInfo c.info) = true)
    (hpartU : Ix.HostAdmission.unique
      (((partitionTier constants).1.map (·.1)) ++ ((partitionTier constants).2.map fun (_, a, _) => a).toList) =
      .ok partition)
    (hcov : (partition.size == all.size && (receipt.prepared.records.map (·.1)).all partition.contains) = true)
    (hleft : Ix.HostAdmission.Merkle.root ((partitionTier constants).1.map (·.1)).toArray = .ok l)
    (hright : Ix.HostAdmission.Merkle.root ((partitionTier constants).2.map fun (_, a, _) => a) = .ok t) :
    Ix.HostAdmission.statementOf artifact limits (.tiered receipt) =
      .ok { kind := .tiered l t, hostSpecDigest := spec,
            bindingHash := receipt.prepared.binding.address,
            contentRoot := root, main := artifact.main } := by
  let r : Ix.HostAdmission.Run artifact limits := .tiered receipt
  have hrc : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" = .ok ⟨hclosed⟩ := by
    unfold Ix.HostAdmission.require; simp [hclosed]
  have hall' : Ix.HostAdmission.unique (r.prepared.records.map (·.1)) = .ok all := hall
  have hrm : Ix.HostAdmission.require
      (Ix.HostAdmission.MainMember artifact.main (r.prepared.records.map (·.1)))
      "host statement: main is not an actual input record" = .ok ⟨hmem⟩ :=
    require_eq_ok _ hmem
  have hroot' : Ix.HostAdmission.Merkle.root (r.prepared.records.map (·.1)).toArray = .ok (some root) := hroot
  have hDecPar' : Artifact.decodeRecordsPar limits r.prepared.records = .ok constants := hDecPar
  have hrk : Ix.HostAdmission.require
      (constants.map (·.1) = r.prepared.records.map (·.1))
      "host statement: decoded records changed input coverage" = .ok ⟨hKeys⟩ :=
    require_eq_ok _ hKeys
  have hrt : Ix.HostAdmission.require
      ((constants.any fun (_, c) => isTierInfo c.info) = true)
      "host statement: tier mode has no tier input" = .ok ⟨htier⟩ :=
    require_eq_ok _ htier
  have hcov' : (partition.size == all.size && (r.prepared.records.map (·.1)).all partition.contains) = true := hcov
  change Ix.HostAdmission.statementOf artifact limits r = _
  unfold Ix.HostAdmission.statementOf Ix.HostAdmission.componentsOf
  rw [hrc]; dsimp only [bind, Except.bind]
  rw [hall']; dsimp only [bind, Except.bind]
  rw [forIn_option_eq_ok artifact.main _ (fun m hm => by simp [hmw m hm])]
  dsimp only [bind, Except.bind]
  rw [hrm]; dsimp only [bind, Except.bind]
  split
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i he; rw [hroot'] at he; cases he
  · rename_i root1 hroot1
    have : root1 = root := Option.some.inj (Except.ok.inj (hroot1.symm.trans hroot'))
    subst this
    split
    · rename_i he; rw [hspec] at he; cases he
    · rename_i spec1 hspec1
      have : spec1 = spec := Except.ok.inj (hspec1.symm.trans hspec)
      subst this
      split
      · rename_i he; rw [hDecPar'] at he; cases he
      · rename_i cs1 hcs1
        have : cs1 = constants := Except.ok.inj (hcs1.symm.trans hDecPar')
        subst this
        rw [hrk]; dsimp only [bind, Except.bind]
        dsimp only [r]
        rw [hrt]; dsimp only [bind, Except.bind]
        rw [hpartU]; dsimp only [bind, Except.bind]
        split
        · split
          · simp_all
          · simp_all
          · rename_i l1 t1 hl1 hr1
            have : l1 = l := Except.ok.inj (hl1.symm.trans hleft)
            have : t1 = t := Except.ok.inj (hr1.symm.trans hright)
            subst this; subst ‹l1 = l›
            rfl
        · rename_i hnc; exact absurd hcov' hnc

private def statementOfLogicalFastIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.Receipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (workers : Nat) (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.logical receipt) = .ok statement }) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      let rootTask := runPar workers fun _ => merkleRootPar workers addresses.toArray
      match hall : Ix.HostAdmission.unique addresses with
      | .error e => return .error e
      | .ok all =>
        match hmem : Ix.HostAdmission.require (Ix.HostAdmission.MainMember artifact.main addresses)
            "host statement: main is not an actual input record" with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = addresses := hOrd.keys_eq
          match hroot : rootTask.get with
          | .error e => return .error (.encoding e)
          | .ok none => return .error (.identity "host statement: no content root for an empty input")
          | .ok (some root) =>
            have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) := by
              rw [runPar_get, merkleRootPar_eq] at hroot; exact hroot
            match hspec : specTask.get with
            | .error e => return .error (.encoding e)
            | .ok spec =>
              have specEq : Ix.SpecDigest.specDigest = .ok spec := by
                rw [runPar_get] at hspec; exact hspec
              if htier : hasTier = false then
                let stmt : Ix.HostAdmission.Statement := {
                  kind := .logical, hostSpecDigest := spec
                  bindingHash := receipt.prepared.binding.address
                  contentRoot := root, main := artifact.main
                }
                have hStmt : Ix.HostAdmission.statementOf artifact limits (.logical receipt) = .ok stmt :=
                  componentsOf_logical_ok artifact limits receipt constants all root spec
                    closed hall hmw member rootEq specEq hDecPar hKeys htier
                if phaseLog then
                  IO.eprintln s!"[whole-fast] statementOf (logical) {(← IO.monoMsNow) - t0}ms"
                return .ok ⟨stmt, hStmt⟩
              else
                return .error (.identity "host statement: logical mode has tier input")

private def statementOfTieredFastIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (parts? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants })
    (workers : Nat) (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok statement }) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      let rootTask := runPar workers fun _ => merkleRootPar workers addresses.toArray
      match hall : Ix.HostAdmission.unique addresses with
      | .error e => return .error e
      | .ok all =>
        match hmem : Ix.HostAdmission.require (Ix.HostAdmission.MainMember artifact.main addresses)
            "host statement: main is not an actual input record" with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = addresses := hOrd.keys_eq
          match hreqTier : Ix.HostAdmission.require (hasTier = true)
              "host statement: tier mode has no tier input" with
          | .error e => return .error e
          | .ok ⟨tierProof⟩ =>
            let ⟨parts, hPartsEq⟩ : { pt // pt = partitionTier constants } :=
              match parts? with
              | some pt => pt
              | none => ⟨partitionTier constants, rfl⟩
            let logical := parts.1.map (·.1)
            let typed := parts.2.map fun (_, a, _) => a
            let leftTask := runPar workers fun _ => merkleRootPar workers logical.toArray
            let rightTask := runPar workers fun _ => merkleRootPar workers typed
            match hpartU : Ix.HostAdmission.unique (logical ++ typed.toList) with
            | .error e => return .error e
            | .ok partition =>
              if hcov : (partition.size == all.size && addresses.all partition.contains) = true then
                match hroot : rootTask.get with
                | .error e => return .error (.encoding e)
                | .ok none => return .error (.identity "host statement: no content root for an empty input")
                | .ok (some root) =>
                  have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) := by
                    rw [runPar_get, merkleRootPar_eq] at hroot; exact hroot
                  match hspec : specTask.get with
                  | .error e => return .error (.encoding e)
                  | .ok spec =>
                    have specEq : Ix.SpecDigest.specDigest = .ok spec := by
                      rw [runPar_get] at hspec; exact hspec
                    match hleft : leftTask.get, hright : rightTask.get with
                    | .error e, _ | _, .error e => return .error (.encoding e)
                    | .ok l, .ok t =>
                      have leftEq : Ix.HostAdmission.Merkle.root logical.toArray = .ok l := by
                        rw [runPar_get, merkleRootPar_eq] at hleft; exact hleft
                      have rightEq : Ix.HostAdmission.Merkle.root typed = .ok t := by
                        rw [runPar_get, merkleRootPar_eq] at hright; exact hright
                      let stmt : Ix.HostAdmission.Statement := {
                        kind := .tiered l t, hostSpecDigest := spec
                        bindingHash := receipt.prepared.binding.address
                        contentRoot := root, main := artifact.main
                      }
                      have hStmt : Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok stmt :=
                        componentsOf_tiered_ok artifact limits receipt constants all partition root spec l t
                          closed hall hmw member rootEq specEq hDecPar hKeys tierProof
                          (hPartsEq ▸ hpartU) hcov (hPartsEq ▸ leftEq) (hPartsEq ▸ rightEq)
                      if phaseLog then
                        IO.eprintln s!"[whole-fast] statementOf (tiered) {(← IO.monoMsNow) - t0}ms"
                      return .ok ⟨stmt, hStmt⟩
              else
                return .error (.identity "host statement: partition does not cover the complete input")

/-- Compute `Ix.HostAdmission.statementOf` with ZERO re-decoding of records (reusing
`hOrd.decodeRecords_ok` and `hOrd.keys_eq`) and parallel `Merkle.root` tasks,
returning an erased proof of exact equality with `Ix.HostAdmission.statementOf`. -/
def statementOfFastIO (artifact : Ixon.Env) (limits : Limits)
    (run : Ix.HostAdmission.Run artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits run.prepared.records constants)
    (parts? : Option { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants } := none)
    (workers : Nat := 1) (phaseLog : Bool := false) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits run = .ok statement }) :=
  match run, hOrd with
  | .logical receipt, hOrd => statementOfLogicalFastIO artifact limits receipt constants hOrd workers phaseLog
  | .tiered receipt, hOrd => statementOfTieredFastIO artifact limits receipt constants hOrd parts? workers phaseLog

/-- Result of single-pass certified whole-artifact admission: the exact same
`Ix.HostAdmission.Checked statement artifact limits` as `HostAdmission.certify`,
plus the precomputed tier notice `(axioms, main?)` in `< 1 ms`. -/
structure CertifyFastResult (artifact : Ixon.Env) (limits : Limits) where
  statement : Ix.HostAdmission.Statement
  checked : Ix.HostAdmission.Checked statement artifact limits
  tierAxioms : Array Address
  tierMain : Option Address
  logicalFe : Option (FEnv .anon) := none

/-- Compute `(tierAxioms, tierMain)` directly from `partitionTier`'s tier array
in `< 1 ms` without re-decoding the entire `.ixe`! -/
def tierNoticeOfPartition (main? : Option Address)
    (tier : Array (Nat × Address × Ixon.Constant)) : Array Address × Option Address := Id.run do
  let mut axioms : Array Address := #[]
  let mut tierMain : Option Address := none
  for (_, a, c) in tier do
    if let .axio _ := c.info then axioms := axioms.push a
    if main? == some a then tierMain := some a
  return (axioms.qsort (compare · · == .lt), tierMain)

/-- Precomputed statement Merkle roots & uniqueness checks spawned BEFORE Phase A
so `statementOf` joins in `0 ms` after `checkTieredFastIO`/`checkLogicalFastIO`. -/
private structure TieredStmtPre (addresses : List Address)
    (logical : List Address) (typed : Array Address) where
  allTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address))
  hAll : allTask.get = Ix.HostAdmission.unique addresses
  partTask : Task (Except Ix.HostAdmission.Error (Std.HashSet Address))
  hPart : partTask.get = Ix.HostAdmission.unique (logical ++ typed.toList)
  rootTask : Task (Except String (Option Address))
  hRoot : rootTask.get = Ix.HostAdmission.Merkle.root addresses.toArray
  leftTask : Task (Except String (Option Address))
  hLeft : leftTask.get = Ix.HostAdmission.Merkle.root logical.toArray
  rightTask : Task (Except String (Option Address))
  hRight : rightTask.get = Ix.HostAdmission.Merkle.root typed
  specTask : Task (Except String Address)
  hSpec : specTask.get = Ix.SpecDigest.specDigest

private def spawnTieredStmtPre (addresses logical : List Address) (typed : Array Address)
    (workers : Nat) : TieredStmtPre addresses logical typed :=
  -- Keep background Merkle parallelism modest (`≤ 2` per tree) so `stmtPre`
  -- never oversubscribes the machine during `readRecordsParIO` / Phase A,
  -- while still finishing in ~150ms well before Phase B completes.
  let mWorkers := Nat.min 2 (Nat.max 1 (workers / 8))
  let allTask := runPar workers fun _ => Ix.HostAdmission.unique addresses
  let partTask := runPar workers fun _ => Ix.HostAdmission.unique (logical ++ typed.toList)
  let rootTask := runPar workers fun _ => merkleRootPar mWorkers addresses.toArray
  let leftTask := runPar workers fun _ => merkleRootPar mWorkers logical.toArray
  let rightTask := runPar workers fun _ => merkleRootPar mWorkers typed
  let specTask := runPar workers fun _ => Ix.SpecDigest.specDigest
  { allTask, hAll := runPar_get workers _
    partTask, hPart := runPar_get workers _
    rootTask, hRoot := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    leftTask, hLeft := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    rightTask, hRight := (runPar_get workers _).trans (merkleRootPar_eq mWorkers _)
    specTask, hSpec := runPar_get workers _ }

private def statementOfTieredPreIO (artifact : Ixon.Env) (limits : Limits)
    (receipt : Artifact.TierReceipt artifact limits)
    (constants : List (Address × Ixon.Constant))
    (hOrd : AllVerified limits receipt.prepared.records constants)
    (pt : { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
      pt = partitionTier constants })
    (pre : TieredStmtPre (receipt.prepared.records.map (·.1))
      (pt.1.1.map (·.1)) (pt.1.2.map fun (_, a, _) => a))
    (phaseLog : Bool) :
    IO (Except Ix.HostAdmission.Error
      { statement : Ix.HostAdmission.Statement //
        Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok statement }) := do
  let t0 ← IO.monoMsNow
  match hclosed : Ix.HostAdmission.require (artifact.assumptions.isEmpty = true)
      "host statement: external artifact assumptions are unsupported" with
  | .error e => return .error e
  | .ok ⟨closed⟩ =>
    let mainCheck : Except Ix.HostAdmission.Error (PLift (∀ m, artifact.main = some m → (m.hash.size == 64) = true)) :=
      match hm : artifact.main with
      | none => .ok ⟨fun _ h => nomatch h⟩
      | some m =>
        if h64 : (m.hash.size == 64) = true then
          .ok ⟨fun m' h => by cases h; exact h64⟩
        else
          .error (.identity "host statement: main address width is not 64 bytes")
    match mainCheck with
    | .error e => return .error e
    | .ok ⟨hmw⟩ =>
      let hasTier := constants.any fun (_, c) => isTierInfo c.info
      let addresses := receipt.prepared.records.map (·.1)
      match hallT : pre.allTask.get with
      | .error e => return .error e
      | .ok all =>
        have hall : Ix.HostAdmission.unique addresses = .ok all := pre.hAll.symm.trans hallT
        match hmem : Ix.HostAdmission.require (Ix.HostAdmission.MainMember artifact.main addresses)
            "host statement: main is not an actual input record" with
        | .error e => return .error e
        | .ok ⟨member⟩ =>
          have hDecPar : Artifact.decodeRecordsPar limits receipt.prepared.records = .ok constants :=
            (Artifact.decodeRecordsPar_eq limits receipt.prepared.records).trans hOrd.decodeRecords_ok
          have hKeys : constants.map (·.1) = addresses := hOrd.keys_eq
          match hreqTier : Ix.HostAdmission.require (hasTier = true)
              "host statement: tier mode has no tier input" with
          | .error e => return .error e
          | .ok ⟨tierProof⟩ =>
            match hpartT : pre.partTask.get with
            | .error e => return .error e
            | .ok partition =>
              have hpartU : Ix.HostAdmission.unique
                  ((pt.1.1.map (·.1)) ++ (pt.1.2.map fun (_, a, _) => a).toList) = .ok partition :=
                pre.hPart.symm.trans hpartT
              if hcov : (partition.size == all.size && addresses.all partition.contains) = true then
                match hrootT : pre.rootTask.get with
                | .error e => return .error (.encoding e)
                | .ok none => return .error (.identity "host statement: no content root for an empty input")
                | .ok (some root) =>
                  have rootEq : Ix.HostAdmission.Merkle.root addresses.toArray = .ok (some root) :=
                    pre.hRoot.symm.trans hrootT
                  match hspecT : pre.specTask.get with
                  | .error e => return .error (.encoding e)
                  | .ok spec =>
                    have specEq : Ix.SpecDigest.specDigest = .ok spec :=
                      pre.hSpec.symm.trans hspecT
                    match hleftT : pre.leftTask.get, hrightT : pre.rightTask.get with
                    | .error e, _ | _, .error e => return .error (.encoding e)
                    | .ok l, .ok t =>
                      have leftEq : Ix.HostAdmission.Merkle.root (pt.1.1.map (·.1)).toArray = .ok l :=
                        pre.hLeft.symm.trans hleftT
                      have rightEq : Ix.HostAdmission.Merkle.root (pt.1.2.map fun (_, a, _) => a) = .ok t :=
                        pre.hRight.symm.trans hrightT
                      let stmt : Ix.HostAdmission.Statement := {
                        kind := .tiered l t, hostSpecDigest := spec
                        bindingHash := receipt.prepared.binding.address
                        contentRoot := root, main := artifact.main
                      }
                      have hStmt : Ix.HostAdmission.statementOf artifact limits (.tiered receipt) = .ok stmt :=
                        componentsOf_tiered_ok artifact limits receipt constants all partition root spec l t
                          closed hall hmw member rootEq specEq hDecPar hKeys tierProof
                          (pt.2 ▸ hpartU) hcov (pt.2 ▸ leftEq) (pt.2 ▸ rightEq)
                      if phaseLog then
                        IO.eprintln s!"[whole-fast] statementOf (tiered, pre-spawned) {(← IO.monoMsNow) - t0}ms"
                      return .ok ⟨stmt, hStmt⟩
              else
                return .error (.identity "host statement: partition does not cover the complete input")

/-- Single-pass IO counterpart of `Ix.HostAdmission.certify`, reusing pre-verified
constant/blob caches (`vcMap`, `vbMap`) and executing `readStream` once in parallel,
Wave-Parallel Phase A + `markPersistent` + Reverse-Guided Phase B, parallel
`checkTierParIO`, and pre-spawned zero-wait `statementOf`. -/
def certifyFastIO (artifact : Ixon.Env) (limits : Limits)
    (pins : RolePins := .committed)
    (vcMap : Std.HashMap Address (VerifiedConst limits))
    (vbMap : Std.HashMap Address VerifiedBlob)
    (workers : Nat := limits.workers.getD 32)
    (persist : Bool := workers > 1)
    (phaseLog : Bool := false)
    (preSorted? : Option (PreSortedEnv artifact) := none) :
    IO (Except Ix.HostAdmission.Error (CertifyFastResult artifact limits)) := do
  let tC0 ← IO.monoMsNow
  unless artifact.assumptions.isEmpty do
    return .error (.identity "host statement: external artifact assumptions are unsupported")
  match ← prepareRecordsFastIO artifact limits vcMap vbMap workers persist phaseLog preSorted? with
  | .error e => return .error (.preparation e)
  | .ok fp =>
    let tMP0 ← IO.monoMsNow
    if phaseLog then
      IO.eprintln s!"[whole-fast]   after prepareRecordsFastIO: total={tMP0 - tC0}ms"
    -- Quiescent single-owner phase: `vcMap`/`vbMap` are no longer live and no
    -- background tasks inside `certifyFastIO` have been spawned yet. Mark
    -- `fp.input.prepared` persistent once here so every `Address`/blob/table/prelude
    -- object shared with `stmtPre`, `readStreamParIO`, and `tierReadTask` already
    -- has `m_rc == 0` before any parallel task starts.
    if persist && workers > 1 then
      markPersistentAny fp.input.prepared
    if fp.input.hasTier then
      -- Pre-spawn statement Merkle & uniqueness tasks ONLY over already-persistent
      -- address lists so they never race with `markPersistentAny` in `checkTieredFastIO`.
      let ptPre : { pt : List (Address × Ixon.Constant) × Array (Nat × Address × Ixon.Constant) //
          pt = partitionTier fp.input.constants } := ⟨partitionTier fp.input.constants, rfl⟩
      let addrsPre := fp.input.prepared.records.map (·.1)
      let logicalPre := ptPre.1.1.map (·.1)
      let typedPre := ptPre.1.2.map fun (_, a, _) => a
      if persist && workers > 1 then
        markPersistentAny addrsPre
        markPersistentAny logicalPre
        markPersistentAny typedPre
      let stmtPreRef : IO.Ref (Option (TieredStmtPre addrsPre logicalPre typedPre)) ← IO.mkRef none
      let onBeforePhaseA : IO Unit := do
        let sp ← IO.lazyPure fun _ => spawnTieredStmtPre addrsPre logicalPre typedPre workers
        stmtPreRef.set (some sp)
      if phaseLog then
        IO.eprintln s!"[whole-fast] markP(prep)+ptPre={(← IO.monoMsNow) - tMP0}ms"
      let joinStmtPre : IO Unit := do
        if let some stmtPre ← stmtPreRef.get then
          let _ := stmtPre.allTask.get
          let _ := stmtPre.partTask.get
          let _ := stmtPre.rootTask.get
          let _ := stmtPre.leftTask.get
          let _ := stmtPre.rightTask.get
          let _ := stmtPre.specTask.get
          pure ()
      match ← checkTieredFastIO artifact limits fp pins workers persist phaseLog (some ptPre) onBeforePhaseA with
      | .error e =>
        joinStmtPre
        return .error (.tiered e)
      | .ok (⟨receipt, hPrepEq⟩, _pt, logicalFe) =>
        let tAfterTiered ← IO.monoMsNow
        if phaseLog then
          IO.eprintln s!"[whole-fast]   after checkTieredFastIO: elapsed={tAfterTiered - tC0}ms"
        let stmtPre ← match ← stmtPreRef.get with
          | some sp => pure sp
          | none => pure (spawnTieredStmtPre addrsPre logicalPre typedPre workers)
        have hOrd' : AllVerified limits receipt.prepared.records fp.input.constants :=
          hPrepEq ▸ fp.hOrd
        have hPreEq : receipt.prepared.records.map (·.1) = fp.input.prepared.records.map (·.1) :=
          congrArg (fun p => p.records.map (·.1)) hPrepEq
        let stmtPre' : TieredStmtPre (receipt.prepared.records.map (·.1))
            (ptPre.1.1.map (·.1)) (ptPre.1.2.map fun (_, a, _) => a) := hPreEq ▸ stmtPre
        match ← statementOfTieredPreIO artifact limits receipt fp.input.constants hOrd'
            ptPre stmtPre' phaseLog with
        | .error e =>
          joinStmtPre
          return .error e
        | .ok ⟨statement, hStmt⟩ =>
          let (tierAxioms, tierMain) := tierNoticeOfPartition artifact.main ptPre.1.2
          if phaseLog then
            IO.eprintln s!"[whole-fast]   certifyFastIO pre-return: elapsed={(← IO.monoMsNow) - tC0}ms"
          return .ok { statement, checked := ⟨.tiered receipt, hStmt⟩, tierAxioms, tierMain,
                       logicalFe := some logicalFe }
    else
      match ← checkLogicalFastIO artifact limits fp pins workers persist phaseLog with
      | .error e =>
        return .error (.preparation e)
      | .ok (⟨receipt, hPrepEq⟩, logicalFe) =>
        have hOrd' : AllVerified limits (Ix.HostAdmission.Run.logical receipt).prepared.records fp.input.constants := by
          dsimp only [Ix.HostAdmission.Run.prepared]; rw [hPrepEq]; exact fp.hOrd
        match ← statementOfFastIO artifact limits (.logical receipt) fp.input.constants hOrd'
            none workers phaseLog with
        | .error e =>
          return .error e
        | .ok ⟨statement, hStmt⟩ =>
          return .ok { statement, checked := ⟨.logical receipt, hStmt⟩, tierAxioms := #[], tierMain := none,
                       logicalFe := some logicalFe }

end Ix.KernelCheck.WholeFast
