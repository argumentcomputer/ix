module

public import Ix.RoleBinding.Publication
public import Ix.Ixon.Authenticated
public import Ix.KernelCheck.Step
public import Ix.KernelCheck.CachedEntryAnon
public import IxCK.Kernel.Admission.UserAxioms
public import Ix.RoleBinding.RecordDecoding

/-! # Certified checking of an artifact's own binding and records

This entry supplies no committed/default table, prelude, evidence or external
assumed records. It checks the complete supplied constant set with the existing
authenticated entry. Its receipt links preparation and checking to the same
artifact. Host claim subjects/assumption roots and Source value preservation are
separate obligations; no result here supplies those claims.
-/

@[expose] public section

namespace Ix.RoleBinding.Artifact

open Ix.Kernel (Role ConstRef)
open Ix.Kernel.Reader
open Benchmarks.Kernel.CheckIxeStep (RecordStore Hints)

inductive Error where
  | missingBinding
  | binding (error : Ix.Kernel.Admission.BindingError)
  | bytes (error : Ix.Kernel.Admission.ByteError)
  | prelude (message : String)
  | coverage (message : String)
  | admission (error : Ix.Kernel.Admission.Error)

instance : ToString Error where
  toString
    | .missingBinding => "artifact: missing role binding"
    | .binding e => s!"artifact: {Ix.Kernel.Admission.Error.binding e}"
    | .bytes e => s!"artifact: {Ix.Kernel.Admission.Error.ofBytes e}"
    | .prelude e => s!"artifact prelude: {e}"
    | .coverage e => s!"artifact coverage: {e}"
    | .admission e => s!"artifact: {e}"

structure Prepared where
  binding : Ix.Kernel.Admission.Binding
  table : Ix.Kernel.RoleTable
  pre : Prelude .anon
  records : Ix.Kernel.Admission.Records
  blobs : Ix.Kernel.Ingress.Blobs
  hints : Hints

/-- Authenticated records in the exact order supplied to either entry. The
logical and tiered consumers share this byte/binding/prelude boundary. -/
structure PreparedRecords where
  prepared : Prepared
  constants : List (Address × Ixon.Constant)

/-- Every table entry must designate an actual member. Table well-formedness
alone permits unused absent roles, and does not establish this coverage. -/
def checkBindings (table : Ix.Kernel.RoleTable) (store : RecordStore) : Except Error Unit := do
  let mut seen : Std.HashMap (ConstRef Address) Role := {}
  for (role, address) in table.bound do
    let some record := store[address]? | throw (.coverage s!"missing record for {repr role}: {address}")
    let some ref := resolveSource (store[·]?) address record
      | throw (.coverage s!"unresolved member for {repr role}: {address}")
    if let some other := seen[ref]? then
      throw (.coverage s!"{repr role} and {repr other} designate the same member")
    seen := seen.insert ref role
  for (role, entries) in table.evidence do
    for entry in entries do
      if let .proof address := entry then
        unless store.contains address do
          throw (.coverage s!"missing proof record for {repr role}: {address}")

/-- Require all evidence to resolve in the actual prepared reading, even if
an unused operation would otherwise never demand it. Operation evidence gates
run on definitions, so every bound operation must appear as a definition. -/
def checkEvidence (table : Ix.Kernel.RoleTable) (evidence : Ix.Kernel.Evidences .anon)
    (declarations : Array (Ix.Kernel.Declaration .anon)) : Except Error Unit := do
  if table.evidence.isEmpty then return ()
  let mut defnRoles : Std.HashSet Ix.Kernel.Role := Std.HashSet.emptyWithCapacity 64
  for d in declarations do
    if let .defnDecl cv _ _ := d then
      if let .role r := cv.name then
        defnRoles := defnRoles.insert r
  for (role, entries) in table.evidence do
    let actual := ((evidence.find? (·.1 == role)).map (·.2)).getD []
    unless actual.length == entries.size do
      throw (.coverage s!"not every proof for {repr role} resolves")
    for (expected, observed) in entries.toList.zip actual do
      unless (match expected, observed with | .defeq, .defeq | .proof _, .proof _ => true | _, _ => false) do
        throw (.coverage s!"evidence kind differs for {repr role}")
    unless defnRoles.contains role do
      throw (.coverage s!"bound operation {repr role} is not a definition")

/-- Preserve the requested order and the artifact's actual byte/decoded owners.
The guards and their precedence are shared by default and explicit orders. -/
def materializeOrder (artifact : Ixon.Env) (store : RecordStore) (order : Array Address) :
    Except Error (Ix.Kernel.Admission.Records × List (Address × Ixon.Constant)) := do
  let mut seen : Std.HashSet Address := {}
  let mut ordered : Array (Address × ByteArray) := #[]
  let mut decoded : Array (Address × Ixon.Constant) := #[]
  for address in order do
    if seen.contains address then throw (.coverage s!"duplicate ordered record {address}")
    let some record := artifact.consts[address]? | throw (.coverage s!"unknown ordered record {address}")
    let some constant := store[address]? | throw (.coverage s!"unknown decoded record {address}")
    seen := seen.insert address
    ordered := ordered.push (address, record.rawBytes)
    decoded := decoded.push (address, constant)
  return (ordered.toList,decoded.toList)

section MaterializePar

private inductive MaterializedChunk (artifact : Ixon.Env) (store : RecordStore) :
    List Address → List (Address × ByteArray) → List (Address × Ixon.Constant) → Prop where
  | nil : MaterializedChunk artifact store [] [] []
  | cons {a : Address} {rec : Ixon.LazyConstant} {c : Ixon.Constant}
      {rest : List Address} {ords : List (Address × ByteArray)} {decs : List (Address × Ixon.Constant)}
      (hRec : artifact.consts[a]? = some rec)
      (hCon : store[a]? = some c)
      (tail : MaterializedChunk artifact store rest ords decs) :
      MaterializedChunk artifact store (a :: rest) ((a, rec.rawBytes) :: ords) ((a, c) :: decs)

private theorem MaterializedChunk.append {artifact : Ixon.Env} {store : RecordStore}
    {xs₁ xs₂ : List Address} {o₁ o₂ : List (Address × ByteArray)} {d₁ d₂ : List (Address × Ixon.Constant)}
    (h₁ : MaterializedChunk artifact store xs₁ o₁ d₁)
    (h₂ : MaterializedChunk artifact store xs₂ o₂ d₂) :
    MaterializedChunk artifact store (xs₁ ++ xs₂) (o₁ ++ o₂) (d₁ ++ d₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hRec hCon _ ih => exact .cons hRec hCon ih

private theorem materializeOrder_loop_of_chunk (artifact : Ixon.Env) (store : RecordStore) :
    ∀ {xs : List Address} {ords : List (Address × ByteArray)} {decs : List (Address × Ixon.Constant)},
      MaterializedChunk artifact store xs ords decs →
      xs.Nodup →
      ∀ (seen : Std.HashSet Address)
        (accOrd : Array (Address × ByteArray)) (accDec : Array (Address × Ixon.Constant)),
        (∀ a ∈ xs, seen.contains a = false) →
        ((do
          let mut seen := seen
          let mut ordered := accOrd
          let mut decoded := accDec
          for address in xs do
            if seen.contains address then throw (Error.coverage s!"duplicate ordered record {address}")
            let some record := artifact.consts[address]? | throw (Error.coverage s!"unknown ordered record {address}")
            let some constant := store[address]? | throw (Error.coverage s!"unknown decoded record {address}")
            seen := seen.insert address
            ordered := ordered.push (address, record.rawBytes)
            decoded := decoded.push (address, constant)
          return (ordered.toList, decoded.toList)) :
            Except Error (Ix.Kernel.Admission.Records × List (Address × Ixon.Constant))) =
        Except.ok (accOrd.toList ++ ords, accDec.toList ++ decs)
  | [], [], [], .nil, _, seen, accOrd, accDec, _ => by
    simp [List.forIn_nil, bind, Except.bind, pure, Except.pure]
  | a :: rest, _, _, @MaterializedChunk.cons _ _ _ rec c _ _ _ hRec hCon hTail, hNd, seen, accOrd, accDec, hFresh => by
    rw [List.nodup_cons] at hNd
    obtain ⟨hNotIn, hNdRest⟩ := hNd
    have hSaw : seen.contains a = false := hFresh a List.mem_cons_self
    simp only [List.forIn_cons, hSaw, Bool.false_eq_true, ↓reduceIte, hRec, hCon,
      bind, Except.bind, pure, Except.pure]
    have hFresh' : ∀ x ∈ rest, (seen.insert a).contains x = false := by
      intro x hx
      rw [Std.HashSet.contains_insert, hFresh x (List.mem_cons_of_mem _ hx), Bool.or_false]
      apply beq_false_of_ne
      intro heq
      exact hNotIn (heq ▸ hx)
    have ih := materializeOrder_loop_of_chunk artifact store hTail hNdRest
      (seen.insert a) (accOrd.push (a, rec.rawBytes)) (accDec.push (a, c)) hFresh'
    simpa [Array.toList_push, List.append_assoc, bind, Except.bind, pure, Except.pure] using ih

private theorem materializeOrder_of_nodup_chunk {artifact : Ixon.Env} {store : RecordStore}
    {order : Array Address} {ords : List (Address × ByteArray)} {decs : List (Address × Ixon.Constant)}
    (hNd : order.toList.Nodup) (hChunk : MaterializedChunk artifact store order.toList ords decs) :
    materializeOrder artifact store order = .ok (ords, decs) := by
  unfold materializeOrder
  dsimp only
  rw [← Array.forIn_toList]
  have h := materializeOrder_loop_of_chunk artifact store hChunk hNd {} #[] #[] (fun _ _ => by simp)
  simp only [List.nil_append] at h
  exact h

private theorem count_le_one_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ a, l.count a ≤ 1
  | [], _, _ => by simp
  | x :: xs, hNd, a => by
    rw [List.nodup_cons] at hNd
    rw [List.count_cons]
    by_cases hEq : x = a
    · subst hEq
      have hZero : xs.count x = 0 := List.count_eq_zero.mpr hNd.1
      simp [hZero]
    · have hBeqF : (x == a) = false := beq_false_of_ne hEq
      simp only [hBeqF]
      exact Nat.le_trans (by simp) (count_le_one_of_nodup hNd.2 a)

private theorem nodup_of_count_le_one {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, (∀ a, l.count a ≤ 1) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons]
    refine ⟨fun hMem => ?_, nodup_of_count_le_one fun a => ?_⟩
    · have hx := h x
      rw [List.count_cons] at hx
      simp only [beq_self_eq_true, ↓reduceIte] at hx
      have hPos : 0 < xs.count x := List.count_pos_iff.mpr hMem
      omega
    · have ha := h a
      rw [List.count_cons] at ha
      omega

@[inline] def addrBucket16 (a : @& Address) : Nat :=
  (if h : 0 < a.hash.size then a.hash[0].toNat else 0) >>> 4

theorem addrBucket16_lt (a : Address) : addrBucket16 a < 16 := by
  unfold addrBucket16
  split
  · next h =>
    have hlt : a.hash[0].toNat < 256 := a.hash[0].toNat_lt
    omega
  · decide

def partitionBuckets16Loop (xs : Array Address) (i : Nat)
    (buckets : Array (Array Address)) : Array (Array Address) :=
  if hi : i < xs.size then
    let a₀ := xs[i]
    partitionBuckets16Loop xs (i + 1) (buckets.modify (addrBucket16 a₀) (·.push a₀))
  else buckets
termination_by xs.size - i

private theorem partitionBuckets16Loop_size (xs : Array Address) :
    ∀ (i : Nat) (buckets : Array (Array Address)),
      (partitionBuckets16Loop xs i buckets).size = buckets.size
  | i, buckets => by
    unfold partitionBuckets16Loop
    by_cases hi : i < xs.size
    · simp only [hi, ↓reduceDIte]
      rw [partitionBuckets16Loop_size xs (i + 1), Array.size_modify]
    · simp only [hi, ↓reduceDIte]
termination_by i => xs.size - i

private theorem partitionBuckets16Loop_count (xs : Array Address) :
    ∀ (i : Nat) (buckets : Array (Array Address)) (hSz : buckets.size = 16),
      (∀ a : Address, (xs.toList.take i).count a ≤
        (buckets[addrBucket16 a]'(hSz ▸ addrBucket16_lt a)).toList.count a) →
      ∀ a : Address, xs.toList.count a ≤
        ((partitionBuckets16Loop xs i buckets)[addrBucket16 a]'(by
          rw [partitionBuckets16Loop_size, hSz]; exact addrBucket16_lt a)).toList.count a
  | i, buckets, hSz, hCnt => by
    unfold partitionBuckets16Loop
    by_cases hi : i < xs.size
    · simp only [hi, ↓reduceDIte]
      let a₀ := xs[i]
      let b₀ := addrBucket16 a₀
      let buckets' := buckets.modify b₀ (·.push a₀)
      have hSz' : buckets'.size = 16 := by simp [buckets', hSz]
      have hTake : xs.toList.take (i + 1) = xs.toList.take i ++ [a₀] := by
        have hlen : i < xs.toList.length := by simpa using hi
        rw [List.take_succ_eq_append_getElem hlen]; rfl
      refine partitionBuckets16Loop_count xs (i + 1) buckets' hSz' fun a => ?_
      rw [hTake, List.count_append]
      have hbLt : addrBucket16 a < 16 := addrBucket16_lt a
      have hPrev := hCnt a
      by_cases hEq : a₀ = a
      · have hBeq : b₀ = addrBucket16 a := by simp [b₀, hEq]
        have hGet : buckets'[addrBucket16 a]'(hSz' ▸ hbLt) =
            (buckets[addrBucket16 a]'(hSz ▸ hbLt)).push a₀ := by
          simp only [buckets', ← hBeq]
          rw [Array.getElem_modify_self]
        rw [hGet, Array.toList_push, List.count_append]
        omega
      · have hCnt0 : ([a₀] : List Address).count a = 0 := by
          rw [List.count_singleton]
          have hBeqF : (a₀ == a) = false := beq_false_of_ne hEq
          simp [hBeqF]
        rw [hCnt0, Nat.add_zero]
        by_cases hBeq : b₀ = addrBucket16 a
        · have hGet : buckets'[addrBucket16 a]'(hSz' ▸ hbLt) =
              (buckets[addrBucket16 a]'(hSz ▸ hbLt)).push a₀ := by
            simp only [buckets', ← hBeq]
            rw [Array.getElem_modify_self]
          rw [hGet, Array.toList_push, List.count_append, hCnt0, Nat.add_zero]
          exact hPrev
        · have hGet : buckets'[addrBucket16 a]'(hSz' ▸ hbLt) =
              buckets[addrBucket16 a]'(hSz ▸ hbLt) := by
            simp only [buckets']
            rw [Array.getElem_modify_of_ne (by omega)]
          rw [hGet]
          exact hPrev
    · simp only [hi, ↓reduceDIte]
      have hAll : xs.toList.take i = xs.toList :=
        List.take_of_length_le (by simp; omega)
      intro a
      simpa [hAll] using hCnt a
termination_by i => xs.size - i

def checkBucketNodupLoop (arr : Array Address) (i : Nat)
    (seen : Std.HashSet Address) : Bool :=
  if hi : i < arr.size then
    let a := arr[i]
    if seen.contains a then false
    else checkBucketNodupLoop arr (i + 1) (seen.insert a)
  else true
termination_by arr.size - i

private theorem checkBucketNodupLoop_sound (arr : Array Address) :
    ∀ (i : Nat) (seen : Std.HashSet Address),
      (∀ a, seen.contains a = true ↔ a ∈ arr.toList.take i) →
      (arr.toList.take i).Nodup →
      checkBucketNodupLoop arr i seen = true →
      arr.toList.Nodup
  | i, seen, hSeen, hNd, hOk => by
    unfold checkBucketNodupLoop at hOk
    by_cases hi : i < arr.size
    · simp only [hi, ↓reduceDIte] at hOk
      by_cases hcont : seen.contains arr[i] = true
      · simp [hcont] at hOk
      · simp only [hcont] at hOk
        have hNotMem : arr[i] ∉ arr.toList.take i := fun hm => hcont ((hSeen arr[i]).mpr hm)
        have hTake : arr.toList.take (i + 1) = arr.toList.take i ++ [arr[i]] := by
          have hlen : i < arr.toList.length := by simpa using hi
          rw [List.take_succ_eq_append_getElem hlen]; rfl
        refine checkBucketNodupLoop_sound arr (i + 1) (seen.insert arr[i]) ?_ ?_ hOk
        · intro x
          rw [hTake, List.mem_append, List.mem_singleton, Std.HashSet.contains_insert,
            Bool.or_eq_true, beq_iff_eq, hSeen x]
          constructor
          · rintro (rfl | h)
            · exact Or.inr rfl
            · exact Or.inl h
          · rintro (h | rfl)
            · exact Or.inr h
            · exact Or.inl rfl
        · rw [hTake, List.nodup_append]
          refine ⟨hNd, by simp, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          intro hxy
          subst hxy
          exact hNotMem hx
    · have hAll : arr.toList.take i = arr.toList :=
        List.take_of_length_le (by simp; omega)
      exact hAll ▸ hNd
termination_by i => arr.size - i

def checkBucketNodup (arr : Array Address) : Bool :=
  checkBucketNodupLoop arr 0 (Std.HashSet.emptyWithCapacity arr.size)

private theorem checkBucketNodup_sound (arr : Array Address)
    (h : checkBucketNodup arr = true) : arr.toList.Nodup :=
  checkBucketNodupLoop_sound arr 0 (Std.HashSet.emptyWithCapacity arr.size)
    (fun _ => by simp) List.nodup_nil h

def initBuckets16 (cap : Nat) : Array (Array Address) :=
  Array.ofFn (n := 16) fun _ => Array.emptyWithCapacity cap

def materializeChunkBack (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) (lo hi : Nat) :
    Nat → List (Address × ByteArray) → List (Address × Ixon.Constant) →
    Option (List (Address × ByteArray) × List (Address × Ixon.Constant))
  | k, ords, decs =>
    if hlt : lo < k then
      let k' := k - 1
      if hk' : k' < order.size then
        let a := order[k']
        match artifact.consts[a]? with
        | none => none
        | some rec =>
          match store[a]? with
          | none => none
          | some c =>
            materializeChunkBack artifact store order lo hi k'
              ((a, rec.rawBytes) :: ords) ((a, c) :: decs)
      else none
    else some (ords, decs)
termination_by k => k - lo

private theorem materializeChunkBack_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) (lo hi : Nat) (hhi : hi ≤ order.size) :
    ∀ (k : Nat), lo ≤ k → k ≤ hi →
      ∀ (ords : List (Address × ByteArray)) (decs : List (Address × Ixon.Constant))
        (ordsOut : List (Address × ByteArray)) (decsOut : List (Address × Ixon.Constant)),
        MaterializedChunk artifact store ((order.toList.drop k).take (hi - k)) ords decs →
        materializeChunkBack artifact store order lo hi k ords decs = some (ordsOut, decsOut) →
        MaterializedChunk artifact store ((order.toList.drop lo).take (hi - lo)) ordsOut decsOut
  | k, hlo, hk, ords, decs, ordsOut, decsOut, hAcc, hOk => by
    unfold materializeChunkBack at hOk
    by_cases hlt : lo < k
    · simp only [hlt, ↓reduceDIte] at hOk
      have hk' : k - 1 < order.size := by omega
      simp only [hk', ↓reduceDIte] at hOk
      cases hRec : artifact.consts[order[k - 1]]? with
      | none => rw [hRec] at hOk; cases hOk
      | some rec =>
        rw [hRec] at hOk
        cases hCon : store[order[k - 1]]? with
        | none => rw [hCon] at hOk; cases hOk
        | some c =>
          rw [hCon] at hOk
          have hSlice : (order.toList.drop (k - 1)).take (hi - (k - 1)) =
              order[k - 1] :: (order.toList.drop k).take (hi - k) := by
            have hlen : k - 1 < order.toList.length := by simpa using hk'
            have hsub : hi - (k - 1) = (hi - k) + 1 := by omega
            have hk1 : k - 1 + 1 = k := by omega
            rw [List.drop_eq_getElem_cons hlen, hsub, List.take_succ_cons, hk1]
            rfl
          have hStep : MaterializedChunk artifact store
              ((order.toList.drop (k - 1)).take (hi - (k - 1)))
              ((order[k - 1], rec.rawBytes) :: ords) ((order[k - 1], c) :: decs) := by
            rw [hSlice]
            exact MaterializedChunk.cons hRec hCon hAcc
          exact materializeChunkBack_sound artifact store order lo hi hhi (k - 1)
            (by omega) (by omega) ((order[k - 1], rec.rawBytes) :: ords) ((order[k - 1], c) :: decs)
            ordsOut decsOut hStep hOk
    · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      have heq : k = lo := by omega
      exact heq ▸ hAcc
termination_by k => k - lo

def matRangesOf (step hi lo : Nat) : List (Nat × Nat) :=
  if lo < hi then
    let nxt := Nat.min hi (lo + step + 1)
    (lo, nxt) :: matRangesOf step hi nxt
  else []
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem matTake_append_drop_take {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have hmid : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hmid]
  have hadd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hadd, List.take_add]

private theorem matRangesOf_flatten {α : Type} (l : List α) (step hi lo : Nat) :
    ((matRangesOf step hi lo).map fun (a, b) => (l.drop a).take (b - a)).flatten =
      (l.drop lo).take (hi - lo) := by
  unfold matRangesOf
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.map_cons, List.flatten_cons]
    rw [matRangesOf_flatten l step hi (Nat.min hi (lo + step + 1))]
    exact matTake_append_drop_take l (Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩) (Nat.min_le_left _ _)
  · simp only [h, ↓reduceIte, List.map_nil, List.flatten_nil]
    have h0 : hi - lo = 0 := by omega
    rw [h0, List.take_zero]
termination_by hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

private theorem matRangesOf_bounds (step hi : Nat) :
    ∀ lo, lo ≤ hi → ∀ p ∈ matRangesOf step hi lo, p.1 ≤ p.2 ∧ p.2 ≤ hi := by
  intro lo hlo p hp
  unfold matRangesOf at hp
  by_cases h : lo < hi
  · simp only [h, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨Nat.le_min.mpr ⟨Nat.le_of_lt h, by omega⟩, Nat.min_le_left _ _⟩
    · exact matRangesOf_bounds step hi (Nat.min hi (lo + step + 1)) (Nat.min_le_left _ _) p hrest
  · simp [h] at hp
termination_by lo => hi - lo
decreasing_by simp only [Nat.min_def]; split <;> omega

def joinMatTasks (artifact : Ixon.Env) (store : RecordStore) (order : Array Address) :
    List (Nat × Nat × Task (Option (List (Address × ByteArray) × List (Address × Ixon.Constant)))) →
    Option (List (Address × ByteArray) × List (Address × Ixon.Constant))
  | [] => some ([], [])
  | (_, _, t) :: rest =>
    match t.get with
    | none => none
    | some (o1, d1) =>
      match joinMatTasks artifact store order rest with
      | none => none
      | some (o2, d2) => some (o1 ++ o2, d1 ++ d2)

private theorem joinMatTasks_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) :
    ∀ (rs : List (Nat × Nat)),
      (∀ p ∈ rs, p.1 ≤ p.2 ∧ p.2 ≤ order.size) →
      ∀ (ords : List (Address × ByteArray)) (decs : List (Address × Ixon.Constant)),
        joinMatTasks artifact store order
          (rs.map fun (lo, hi) => (lo, hi, Task.spawn fun _ =>
            materializeChunkBack artifact store order lo hi hi [] [])) = some (ords, decs) →
        MaterializedChunk artifact store
          ((rs.map fun (lo, hi) => (order.toList.drop lo).take (hi - lo)).flatten) ords decs
  | [], _, ords, decs, hOk => by
    simp only [List.map_nil, joinMatTasks, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    exact .nil
  | (lo, hi) :: rest, hBnd, ords, decs, hOk => by
    have ⟨hlo, hhi⟩ := hBnd (lo, hi) List.mem_cons_self
    simp only [List.map_cons, joinMatTasks] at hOk
    have hGet : (Task.spawn fun _ => materializeChunkBack artifact store order lo hi hi [] []).get =
        materializeChunkBack artifact store order lo hi hi [] [] := rfl
    rw [hGet] at hOk
    cases h1 : materializeChunkBack artifact store order lo hi hi [] [] with
    | none => rw [h1] at hOk; cases hOk
    | some p1 =>
      rcases p1 with ⟨o1, d1⟩
      rw [h1] at hOk
      cases h2 : joinMatTasks artifact store order
          (rest.map fun (lo, hi) => (lo, hi, Task.spawn fun _ =>
            materializeChunkBack artifact store order lo hi hi [] [])) with
      | none => rw [h2] at hOk; cases hOk
      | some p2 =>
        rcases p2 with ⟨o2, d2⟩
        rw [h2] at hOk
        simp only [Option.some.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        have hc1 : MaterializedChunk artifact store ((order.toList.drop lo).take (hi - lo)) o1 d1 :=
          materializeChunkBack_sound artifact store order lo hi hhi hi hlo (Nat.le_refl _) [] [] o1 d1
            (by simp; exact .nil) h1
        have hc2 := joinMatTasks_sound artifact store order rest
          (fun p hp => hBnd p (List.mem_cons_of_mem _ hp)) o2 d2 h2
        simpa [List.map_cons, List.flatten_cons] using hc1.append hc2

/-- Forward array-backed chunk materializer: resolves `order[lo .. hi)` into two
pre-sized flat `Array`s in cache-friendly forward order, allocating zero
`List.cons` cells inside worker tasks (avoiding `lean_mark_mt` across 200k+
cons cells and eliminating intermediate `List.append` copies). -/
def materializeChunkArr (artifact : @& Ixon.Env) (store : @& RecordStore)
    (order : @& Array Address) (lo hi : Nat) :
    Nat → Array (Address × ByteArray) → Array (Address × Ixon.Constant) →
    Option (Array (Address × ByteArray) × Array (Address × Ixon.Constant))
  | k, oArr, dArr =>
    if hlt : k < hi then
      if hk : k < order.size then
        let a := order[k]
        match artifact.consts[a]? with
        | none => none
        | some rec =>
          match store[a]? with
          | none => none
          | some c =>
            materializeChunkArr artifact store order lo hi (k + 1)
              (oArr.push (a, rec.rawBytes)) (dArr.push (a, c))
      else none
    else some (oArr, dArr)
termination_by k => hi - k

private theorem materializeChunkArr_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) (lo hi : Nat) (hhi : hi ≤ order.size) :
    ∀ (k : Nat), lo ≤ k → k ≤ hi →
      ∀ (oArr : Array (Address × ByteArray)) (dArr : Array (Address × Ixon.Constant))
        (oOut : Array (Address × ByteArray)) (dOut : Array (Address × Ixon.Constant)),
        oArr.size = dArr.size →
        MaterializedChunk artifact store ((order.toList.drop lo).take (k - lo)) oArr.toList dArr.toList →
        materializeChunkArr artifact store order lo hi k oArr dArr = some (oOut, dOut) →
        oOut.size = dOut.size ∧
          MaterializedChunk artifact store ((order.toList.drop lo).take (hi - lo)) oOut.toList dOut.toList
  | k, hlo, hk, oArr, dArr, oOut, dOut, hEqSz, hAcc, hOk => by
    unfold materializeChunkArr at hOk
    by_cases hlt : k < hi
    · simp only [hlt, ↓reduceDIte] at hOk
      have hkSz : k < order.size := by omega
      simp only [hkSz, ↓reduceDIte] at hOk
      cases hRec : artifact.consts[order[k]]? with
      | none => rw [hRec] at hOk; cases hOk
      | some rec =>
        rw [hRec] at hOk
        cases hCon : store[order[k]]? with
        | none => rw [hCon] at hOk; cases hOk
        | some c =>
          rw [hCon] at hOk
          have hSlice : (order.toList.drop lo).take (k + 1 - lo) =
              (order.toList.drop lo).take (k - lo) ++ [order[k]] := by
            have hadd : k + 1 - lo = (k - lo) + 1 := by omega
            have hlen : k - lo < (order.toList.drop lo).length := by simp; omega
            rw [hadd, List.take_succ_eq_append_getElem hlen]
            congr 1; congr 1
            rw [List.getElem_drop]
            have hidx : lo + (k - lo) = k := by omega
            simp [hidx]
          have hStep : MaterializedChunk artifact store ((order.toList.drop lo).take (k + 1 - lo))
              (oArr.push (order[k], rec.rawBytes)).toList (dArr.push (order[k], c)).toList := by
            rw [hSlice, Array.toList_push, Array.toList_push]
            exact hAcc.append (MaterializedChunk.cons hRec hCon .nil)
          exact materializeChunkArr_sound artifact store order lo hi hhi (k + 1)
            (by omega) (by omega) (oArr.push (order[k], rec.rawBytes)) (dArr.push (order[k], c))
            oOut dOut (by simp [hEqSz]) hStep hOk
    · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      have heq : k = hi := by omega
      exact ⟨hEqSz, heq ▸ hAcc⟩
termination_by k => hi - k

/-- Tail-recursive backwards cons loop prepending `oArr[0..k)` and `dArr[0..k)`
onto `(ords, decs)` without allocating any intermediate `List.append` copies. -/
def prependArrPairsBack (oArr : @& Array (Address × ByteArray))
    (dArr : @& Array (Address × Ixon.Constant)) :
    Nat → List (Address × ByteArray) → List (Address × Ixon.Constant) →
    List (Address × ByteArray) × List (Address × Ixon.Constant)
  | k, ords, decs =>
    if hlt : 0 < k then
      let k' := k - 1
      if ho : k' < oArr.size then
        if hd : k' < dArr.size then
          prependArrPairsBack oArr dArr k' (oArr[k'] :: ords) (dArr[k'] :: decs)
        else (ords, decs)
      else (ords, decs)
    else (ords, decs)
termination_by k => k

private theorem prependArrPairsBack_eq (oArr : Array (Address × ByteArray))
    (dArr : Array (Address × Ixon.Constant)) :
    ∀ (k : Nat), k ≤ oArr.size → k ≤ dArr.size →
      ∀ (ords : List (Address × ByteArray)) (decs : List (Address × Ixon.Constant)),
        prependArrPairsBack oArr dArr k ords decs =
          (oArr.toList.take k ++ ords, dArr.toList.take k ++ decs)
  | 0, _, _, ords, decs => by
    unfold prependArrPairsBack
    simp
  | k + 1, ho, hd, ords, decs => by
    unfold prependArrPairsBack
    have hlt : 0 < k + 1 := Nat.succ_pos k
    have ho' : k < oArr.size := by omega
    have hd' : k < dArr.size := by omega
    simp only [hlt, Nat.add_sub_cancel, ho', hd', ↓reduceDIte]
    rw [prependArrPairsBack_eq oArr dArr k (by omega) (by omega)]
    have hto : oArr.toList.take (k + 1) = oArr.toList.take k ++ [oArr[k]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using ho')]; rfl
    have htd : dArr.toList.take (k + 1) = dArr.toList.take k ++ [dArr[k]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hd')]; rfl
    rw [hto, htd, List.append_assoc, List.append_assoc]
    rfl

/-- Join reversed chunk materialization tasks tail-recursively from last chunk to
first, consing each chunk's flat arrays directly onto the final lists with zero
intermediate `List.append` copies. -/
def joinMatArrTasksRev :
    List (Task (Option (Array (Address × ByteArray) × Array (Address × Ixon.Constant)))) →
    List (Address × ByteArray) → List (Address × Ixon.Constant) →
    Option (List (Address × ByteArray) × List (Address × Ixon.Constant))
  | [], ords, decs => some (ords, decs)
  | t :: rest, ords, decs =>
    match t.get with
    | none => none
    | some (oArr, dArr) =>
      if oArr.size == dArr.size then
        let (ords', decs') := prependArrPairsBack oArr dArr oArr.size ords decs
        joinMatArrTasksRev rest ords' decs'
      else none

private theorem joinMatArrTasksRev_sound (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) :
    ∀ (rsRev : List (Nat × Nat)),
      (∀ p ∈ rsRev, p.1 ≤ p.2 ∧ p.2 ≤ order.size) →
      ∀ (tailXs : List Address) (ords : List (Address × ByteArray))
        (decs : List (Address × Ixon.Constant))
        (ordsOut : List (Address × ByteArray)) (decsOut : List (Address × Ixon.Constant)),
        MaterializedChunk artifact store tailXs ords decs →
        joinMatArrTasksRev
          (rsRev.map fun (lo, hi) => Task.spawn fun _ =>
            materializeChunkArr artifact store order lo hi lo
              (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo)))
          ords decs = some (ordsOut, decsOut) →
        MaterializedChunk artifact store
          ((rsRev.reverse.map fun (lo, hi) => (order.toList.drop lo).take (hi - lo)).flatten ++ tailXs)
          ordsOut decsOut
  | [], _, tailXs, ords, decs, ordsOut, decsOut, hTail, hOk => by
    simp only [List.map_nil, joinMatArrTasksRev, Option.some.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    simpa using hTail
  | (lo, hi) :: rest, hBnd, tailXs, ords, decs, ordsOut, decsOut, hTail, hOk => by
    have ⟨hlo, hhi⟩ := hBnd (lo, hi) List.mem_cons_self
    simp only [List.map_cons, joinMatArrTasksRev] at hOk
    have hGet : (Task.spawn fun _ =>
        materializeChunkArr artifact store order lo hi lo
          (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))).get =
        materializeChunkArr artifact store order lo hi lo
          (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo)) := rfl
    rw [hGet] at hOk
    cases h1 : materializeChunkArr artifact store order lo hi lo
        (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo)) with
    | none => rw [h1] at hOk; cases hOk
    | some pair =>
      rcases pair with ⟨oArr, dArr⟩
      rw [h1] at hOk
      have ⟨hEqSz, hc1⟩ := materializeChunkArr_sound artifact store order lo hi hhi lo
        (Nat.le_refl _) hlo
        (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))
        oArr dArr rfl (by simp; exact .nil) h1
      have hBeq : (oArr.size == dArr.size) = true := beq_iff_eq.mpr hEqSz
      simp only [hBeq, ↓reduceIte] at hOk
      have hPrep := prependArrPairsBack_eq oArr dArr oArr.size (Nat.le_refl _) (by omega) ords decs
      have hToO : oArr.toList.take oArr.size = oArr.toList :=
        List.take_of_length_le (by simp)
      have hToD : dArr.toList.take oArr.size = dArr.toList :=
        List.take_of_length_le (by simp [hEqSz])
      rw [hToO, hToD] at hPrep
      rw [hPrep] at hOk
      have hStep := hc1.append hTail
      have hRest := joinMatArrTasksRev_sound artifact store order rest
        (fun p hp => hBnd p (List.mem_cons_of_mem _ hp))
        ((order.toList.drop lo).take (hi - lo) ++ tailXs)
        (oArr.toList ++ ords) (dArr.toList ++ decs) ordsOut decsOut hStep hOk
      have hFlat : (((lo, hi) :: rest).reverse.map fun (lo, hi) =>
            (order.toList.drop lo).take (hi - lo)).flatten ++ tailXs =
          (rest.reverse.map fun (lo, hi) =>
            (order.toList.drop lo).take (hi - lo)).flatten ++
            ((order.toList.drop lo).take (hi - lo) ++ tailXs) := by
        simp [List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
      rw [hFlat]
      exact hRest

/-- Parallel `materializeOrder` with 16-bucket sharded `Nodup` checking and
parallel array-backed chunk resolution (`artifact.consts[a]?` + `store[a]?`)
joined backwards without intermediate `List.append` copies, proved bit-for-bit
equal to `materializeOrder` (`materializeOrderPar_eq`). -/
def materializeOrderPar (workers : Nat) (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) :
    Except Error (Ix.Kernel.Admission.Records × List (Address × Ixon.Constant)) :=
  if workers ≤ 1 || order.size ≤ 512 then
    if checkBucketNodup order then
      match materializeChunkBack artifact store order 0 order.size order.size [] [] with
      | some (ords, decs) => .ok (ords, decs)
      | none => materializeOrder artifact store order
    else
      materializeOrder artifact store order
  else
    let chunk := Nat.max 256 ((order.size + workers - 1) / workers)
    let ranges := matRangesOf (chunk - 1) order.size 0
    let matTasks := ranges.map fun (lo, hi) =>
      Task.spawn fun _ =>
        materializeChunkArr artifact store order lo hi lo
          (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))
    let bs := partitionBuckets16Loop order 0 (initBuckets16 (order.size / 14 + 16))
    let nodupTasks : Array (Task Bool) := Array.ofFn (n := 16) fun i =>
      Task.spawn fun _ => checkBucketNodup (bs[i.val]!)
    let allNodup := (List.finRange 16).all fun i =>
      (nodupTasks[i.val]'(by simp [nodupTasks])).get
    if allNodup then
      match joinMatArrTasksRev matTasks.reverse [] [] with
      | some (ords, decs) => .ok (ords, decs)
      | none => materializeOrder artifact store order
    else
      materializeOrder artifact store order

theorem materializeOrderPar_eq (workers : Nat) (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) :
    materializeOrderPar workers artifact store order =
      materializeOrder artifact store order := by
  unfold materializeOrderPar
  split
  · cases hNd : checkBucketNodup order with
    | false => rfl
    | true =>
      cases hCh : materializeChunkBack artifact store order 0 order.size order.size [] [] with
      | none => rfl
      | some pair =>
        rcases pair with ⟨ords, decs⟩
        have hNodup : order.toList.Nodup := checkBucketNodup_sound order hNd
        have hChunk : MaterializedChunk artifact store order.toList ords decs := by
          have hc := materializeChunkBack_sound artifact store order 0 order.size (Nat.le_refl _)
            order.size (Nat.zero_le _) (Nat.le_refl _) [] [] ords decs (by simp; exact .nil) hCh
          simpa [List.take_of_length_le (by simp : order.toList.length ≤ order.size)] using hc
        exact (materializeOrder_of_nodup_chunk hNodup hChunk).symm
  · dsimp only
    let initBs := initBuckets16 (order.size / 14 + 16)
    have hInitSz : initBs.size = 16 := by simp [initBs, initBuckets16]
    let bs := partitionBuckets16Loop order 0 initBs
    have hBsSz : bs.size = 16 := (partitionBuckets16Loop_size order 0 initBs).trans hInitSz
    have hCnt : ∀ a : Address, order.toList.count a ≤
        (bs[addrBucket16 a]'(hBsSz ▸ addrBucket16_lt a)).toList.count a :=
      partitionBuckets16Loop_count order 0 initBs hInitSz (fun _ => by simp)
    cases hAllNd : (List.finRange 16).all (fun i =>
        ((Array.ofFn (n := 16) fun i : Fin 16 =>
          Task.spawn fun _ => checkBucketNodup (bs[i.val]!))[i.val]'(by simp)).get) with
    | false => rfl
    | true =>
      let ranges := matRangesOf (Nat.max 256 ((order.size + workers - 1) / workers) - 1) order.size 0
      cases hJoin : joinMatArrTasksRev
          (ranges.map fun (lo, hi) => Task.spawn fun _ =>
            materializeChunkArr artifact store order lo hi lo
              (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))).reverse
          [] [] with
      | none => rfl
      | some pair =>
        rcases pair with ⟨ords, decs⟩
        have hNodup : order.toList.Nodup := by
          apply nodup_of_count_le_one
          intro a
          have hbLt : addrBucket16 a < 16 := addrBucket16_lt a
          let idx : Fin 16 := ⟨addrBucket16 a, hbLt⟩
          have hMem : idx ∈ List.finRange 16 := List.mem_finRange idx
          have hBucketTrue := List.all_eq_true.mp hAllNd idx hMem
          simp only [Array.getElem_ofFn] at hBucketTrue
          have hTaskEq : (Task.spawn fun _ => checkBucketNodup (bs[idx.val]!)).get =
              checkBucketNodup (bs[idx.val]!) := rfl
          rw [hTaskEq] at hBucketTrue
          have hGetBang : bs[idx.val]! = bs[addrBucket16 a]'(hBsSz ▸ hbLt) := by
            simp [idx, getElem!_pos, hBsSz, hbLt]
          rw [hGetBang] at hBucketTrue
          have hBucketNd := checkBucketNodup_sound _ hBucketTrue
          have hLe1 : (bs[addrBucket16 a]'(hBsSz ▸ hbLt)).toList.count a ≤ 1 :=
            count_le_one_of_nodup hBucketNd a
          exact Nat.le_trans (hCnt a) hLe1
        rw [← List.map_reverse] at hJoin
        have hBndRev : ∀ p ∈ ranges.reverse, p.1 ≤ p.2 ∧ p.2 ≤ order.size := fun p hp =>
          matRangesOf_bounds _ order.size 0 (Nat.zero_le _) p (List.mem_reverse.mp hp)
        have hChunk : MaterializedChunk artifact store order.toList ords decs := by
          have hc := joinMatArrTasksRev_sound artifact store order ranges.reverse hBndRev
            [] [] [] ords decs .nil hJoin
          rw [List.reverse_reverse, List.append_nil, matRangesOf_flatten, List.drop_zero,
            Nat.sub_zero, List.take_of_length_le (by simp)] at hc
          exact hc
        exact (materializeOrder_of_nodup_chunk hNodup hChunk).symm

/-- Parallel `materializeOrder` when the caller already holds `order.toList.Nodup`:
skips the serial `partitionBuckets16Loop` + 16 `checkBucketNodup` HashSet tasks
completely, materializes chunks into flat arrays in parallel, and joins them
backwards directly into `(ordered, decoded)` without intermediate `List.append`
copies. Proved bit-for-bit equal to `materializeOrder` (`materializeOrderParNodup_eq`). -/
def materializeOrderParNodup (workers : Nat) (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) (_hNodup : order.toList.Nodup) :
    Except Error (Ix.Kernel.Admission.Records × List (Address × Ixon.Constant)) :=
  if workers ≤ 1 || order.size ≤ 512 then
    match materializeChunkBack artifact store order 0 order.size order.size [] [] with
    | some (ords, decs) => .ok (ords, decs)
    | none => materializeOrder artifact store order
  else
    let chunk := Nat.max 256 ((order.size + workers - 1) / workers)
    let ranges := matRangesOf (chunk - 1) order.size 0
    let matTasks := ranges.map fun (lo, hi) =>
      Task.spawn fun _ =>
        materializeChunkArr artifact store order lo hi lo
          (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))
    match joinMatArrTasksRev matTasks.reverse [] [] with
    | some (ords, decs) => .ok (ords, decs)
    | none => materializeOrder artifact store order

theorem materializeOrderParNodup_eq (workers : Nat) (artifact : Ixon.Env) (store : RecordStore)
    (order : Array Address) (hNodup : order.toList.Nodup) :
    materializeOrderParNodup workers artifact store order hNodup =
      materializeOrder artifact store order := by
  unfold materializeOrderParNodup
  split
  · cases hCh : materializeChunkBack artifact store order 0 order.size order.size [] [] with
    | none => rfl
    | some pair =>
      rcases pair with ⟨ords, decs⟩
      have hChunk : MaterializedChunk artifact store order.toList ords decs := by
        have hc := materializeChunkBack_sound artifact store order 0 order.size (Nat.le_refl _)
          order.size (Nat.zero_le _) (Nat.le_refl _) [] [] ords decs (by simp; exact .nil) hCh
        simpa [List.take_of_length_le (by simp : order.toList.length ≤ order.size)] using hc
      exact (materializeOrder_of_nodup_chunk hNodup hChunk).symm
  · dsimp only
    let ranges := matRangesOf (Nat.max 256 ((order.size + workers - 1) / workers) - 1) order.size 0
    cases hJoin : joinMatArrTasksRev
        (ranges.map fun (lo, hi) => Task.spawn fun _ =>
          materializeChunkArr artifact store order lo hi lo
            (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))).reverse
        [] [] with
    | none => rfl
    | some pair =>
      rcases pair with ⟨ords, decs⟩
      rw [← List.map_reverse] at hJoin
      have hBndRev : ∀ p ∈ ranges.reverse, p.1 ≤ p.2 ∧ p.2 ≤ order.size := fun p hp =>
        matRangesOf_bounds _ order.size 0 (Nat.zero_le _) p (List.mem_reverse.mp hp)
      have hChunk : MaterializedChunk artifact store order.toList ords decs := by
        have hc := joinMatArrTasksRev_sound artifact store order ranges.reverse hBndRev
          [] [] [] ords decs .nil hJoin
        rw [List.reverse_reverse, List.append_nil, matRangesOf_flatten, List.drop_zero,
          Nat.sub_zero, List.take_of_length_le (by simp)] at hc
        exact hc
      exact (materializeOrder_of_nodup_chunk hNodup hChunk).symm

end MaterializePar
/-! ## Decoding in parallel

`decodeRecords` is one loop over every record. `decodeRecordsPar` decodes
chunks of the records on parallel tasks, each from its first record's
position, and joins them in order; it is `decodeRecords`, the same value and
the same first failure (`decodeRecordsPar_eq`). -/

section DecodePar

open Ix.Kernel.Admission

theorem decodeLoop_acc (limits : Limits) (position : Nat) (records : Records)
    (reversed : Ix.Kernel.Ingress.Constants) :
    decodeLoop limits position records reversed =
      (decodeLoop limits position records []).map (reversed.reverse ++ ·) := by
  induction records generalizing position reversed with
  | nil => simp [decodeLoop, Except.map]
  | cons pair rest ih =>
    rcases pair with ⟨address, bytes⟩
    cases decoded : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes bytes with
    | error reason => simp [decodeLoop, decoded, Except.mapError, bind, Except.bind, Except.map]
    | ok constant =>
      simp only [decodeLoop, decoded, Except.mapError, bind, Except.bind]
      rw [ih (position + 1) ((address, constant) :: reversed), ih (position + 1) [(address, constant)]]
      cases decodeLoop limits (position + 1) rest [] <;> simp [Except.map, List.append_assoc]

theorem decodeLoop_append (limits : Limits) (position : Nat) (front back : Records) :
    decodeLoop limits position (front ++ back) [] =
      (decodeLoop limits position front []).bind fun first =>
        (decodeLoop limits (position + front.length) back []).map (first ++ ·) := by
  induction front generalizing position with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, decodeLoop, List.reverse_nil, Except.bind]
    cases decodeLoop limits position back [] <;> rfl
  | cons pair rest ih =>
    rcases pair with ⟨address, bytes⟩
    cases decoded : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes bytes with
    | error reason => simp [decodeLoop, decoded, Except.mapError, bind, Except.bind]
    | ok constant =>
      simp only [List.cons_append, decodeLoop, decoded, Except.mapError, bind, Except.bind]
      rw [decodeLoop_acc limits (position + 1) (rest ++ back) [(address, constant)], ih (position + 1),
        decodeLoop_acc limits (position + 1) rest [(address, constant)]]
      have shift : position + (rest.length + 1) = position + 1 + rest.length := by omega
      simp only [List.length_cons, shift]
      cases decodeLoop limits (position + 1) rest [] with
      | error e => simp [Except.bind, Except.map]
      | ok first =>
        cases decodeLoop limits (position + 1 + rest.length) back [] <;>
          simp [Except.bind, Except.map]

/-- One decoding task per chunk of `size + 1` records, each with its first
record's position, all spawned before any is joined. -/
def spawnDecodes (limits : Limits) (size : Nat) (position : Nat) :
    Records → List (Task (Except ByteError Ix.Kernel.Ingress.Constants))
  | [] => []
  | r :: rs =>
    (Task.spawn fun _ => decodeLoop limits position ((r :: rs).take (size + 1)) []) ::
      spawnDecodes limits size (position + (size + 1)) ((r :: rs).drop (size + 1))
termination_by records => records.length
decreasing_by simp; omega

/-- The chunks' decodings joined in order: the first failure, else every
chunk's constants in order. -/
def joinDecodes : List (Task (Except ByteError Ix.Kernel.Ingress.Constants)) →
    Except ByteError Ix.Kernel.Ingress.Constants
  | [] => .ok []
  | t :: ts =>
    match t.get with
    | .error e => .error e
    | .ok first => (joinDecodes ts).map (first ++ ·)

theorem joinDecodes_spawnDecodes (limits : Limits) (size : Nat) :
    (position : Nat) → (records : Records) →
    joinDecodes (spawnDecodes limits size position records) = decodeLoop limits position records []
  | position, [] => by simp [spawnDecodes, joinDecodes, decodeLoop]
  | position, r :: rs => by
    rw [spawnDecodes, joinDecodes]
    rw [joinDecodes_spawnDecodes limits size (position + (size + 1)) ((r :: rs).drop (size + 1))]
    conv => rhs; rw [← List.take_append_drop (size + 1) (r :: rs), decodeLoop_append]
    show (match decodeLoop limits position ((r :: rs).take (size + 1)) [] with
      | .error e => (Except.error e : Except ByteError Ix.Kernel.Ingress.Constants)
      | .ok first => (decodeLoop limits (position + (size + 1)) ((r :: rs).drop (size + 1)) []).map
          (first ++ ·)) = _
    cases decodeLoop limits position ((r :: rs).take (size + 1)) [] with
    | error e => rfl
    | ok first =>
      by_cases fits : size + 1 ≤ (r :: rs).length
      · have least : min size rs.length = size := Nat.min_eq_left (by simp at fits; omega)
        simp [Except.bind, least]
      · have rest : (r :: rs).drop (size + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp [rest, decodeLoop, Except.bind, Except.map]
termination_by _ records => records.length
decreasing_by simp; omega

/-- `decodeRecords` on chunks bounded by `limits.workers` (default 32), decoded in parallel. -/
def decodeRecordsPar (limits : Limits) (records : Records) :
    Except ByteError Ix.Kernel.Ingress.Constants :=
  let tasks := Nat.max 1 (limits.workers.getD 32)
  joinDecodes (spawnDecodes limits (Nat.max 255 (records.length / (tasks * 2))) 0 records)

theorem decodeRecordsPar_eq (limits : Limits) (records : Records) :
    decodeRecordsPar limits records = decodeRecords limits records := by
  simp only [decodeRecordsPar, decodeRecords, joinDecodes_spawnDecodes]

/-- `Ix.Kernel.Admission.decodeWithin` with the decoding in parallel
(`decodeRecordsPar`), the depth scan and the expanded check in parallel too
(`RecordDecoding.scanDepthsParallel`, `expandedDepthsParallel`): the same result. -/
def decodeWithinPar (limits : Limits) (records : Records) :
    Except ByteError Ix.Kernel.Ingress.Constants := do
  let tasks := Nat.max 1 (limits.workers.getD 32)
  Ix.RoleBinding.RecordDecoding.scanDepthsParallel tasks limits records
  let constants ← (decodeRecordsPar limits records).mapError Ix.Kernel.Admission.ByteError.asLimit
  Ix.RoleBinding.RecordDecoding.expandedDepthsParallel tasks limits constants
  pure constants

theorem decodeWithinPar_eq (limits : Limits) (records : Records) :
    decodeWithinPar limits records = Ix.Kernel.Admission.decodeWithin limits records := by
  simp only [decodeWithinPar, Ix.Kernel.Admission.decodeWithin, decodeRecordsPar_eq,
    Ix.RoleBinding.RecordDecoding.scanDepthsParallel_eq,
    Ix.RoleBinding.RecordDecoding.expandedDepthsParallel_eq]

end DecodePar

/-- Every prelude role (`Ix.Kernel.preludeShape.flatten`) is pinned to the
committed default table's address and every selected prelude record matches a
committed prelude record (`Ix.Kernel.Reader.preludeRecords`), not merely typed
by shape (`IX-12`). -/
def checkPreludePinned (table : Ix.Kernel.RoleTable)
    (preRecords : Array (Address × Ixon.Constant)) : Except Error Unit := do
  let committedTable ← Ix.Kernel.Reader.defaultTable.mapError .prelude
  let committedRecords ← Ix.Kernel.Reader.preludeRecords.mapError .prelude
  if let some role := Ix.Kernel.preludeShape.flatten.find?
      (fun r => table.addressOf? r != committedTable.addressOf? r) then
    throw (.prelude s!"prelude role {repr role} is not pinned to the committed default table")
  let committedMap : RecordStore :=
    committedRecords.foldl (fun m (a, c) => m.insert a c) {}
  if let some (address, _) := preRecords.find?
      (fun (a, c) => committedMap[a]? != some c) then
    throw (.prelude s!"prelude record {address} does not match the committed prelude records")

/-- Soundness of `checkPreludePinned`: every prelude role binds to the exact
committed default table address (hence `table.PinnedRoles Ix.Kernel.preludeShape.flatten
committedTable`), and every selected prelude record matches the committed
prelude records (`IX-12`). -/
theorem checkPreludePinned_sound {table : Ix.Kernel.RoleTable}
    {preRecords : Array (Address × Ixon.Constant)}
    (h : checkPreludePinned table preRecords = .ok ()) :
    ∃ committedTable committedRecords,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      Ix.Kernel.Reader.preludeRecords = .ok committedRecords ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        table.addressOf? r = committedTable.addressOf? r) ∧
      (∀ p ∈ preRecords.toList,
        ∃ expected,
          (committedRecords.foldl (fun (m : RecordStore) (a, c) => m.insert a c) {})[p.1]? = some expected ∧
          (expected == p.2) = true) := by
  unfold checkPreludePinned at h
  cases hd : (Ix.Kernel.Reader.defaultTable : Except String Ix.Kernel.RoleTable) with
  | error e =>
    rw [hd] at h
    simp [Except.mapError, bind, Except.bind] at h
  | ok committedTable =>
    rw [hd] at h
    simp only [Except.mapError, bind, Except.bind] at h
    cases hp : (Ix.Kernel.Reader.preludeRecords : Except String (Array (Address × Ixon.Constant))) with
    | error e =>
      rw [hp] at h
      simp at h
    | ok committedRecords =>
      rw [hp] at h
      cases hfr : Ix.Kernel.preludeShape.flatten.find?
          (fun r => table.addressOf? r != committedTable.addressOf? r) with
      | some role =>
        rw [hfr] at h
        simp [throw, throwThe, MonadExceptOf.throw] at h
      | none =>
        rw [hfr] at h
        dsimp only at h
        let committedMap : RecordStore :=
          committedRecords.foldl (fun m (a, c) => m.insert a c) {}
        cases hfp : preRecords.find? (fun (a, c) => committedMap[a]? != some c) with
        | some entry =>
          rw [hfp] at h
          simp [throw, throwThe, MonadExceptOf.throw] at h
        | none =>
          refine ⟨committedTable, committedRecords, rfl, rfl, ?_, ?_⟩
          · intro r hr
            have hfalse := List.find?_eq_none.mp hfr r hr
            simpa [bne_iff_ne] using hfalse
          · intro p hpMem
            have hfalse := Array.find?_eq_none.mp hfp p (Array.mem_toList_iff.mp hpMem)
            rcases p with ⟨a, c⟩
            dsimp only at hfalse
            cases hm : committedMap[a]? with
            | none => simp [hm, bne] at hfalse
            | some expected =>
              refine ⟨expected, rfl, ?_⟩
              simp [hm, bne] at hfalse
              exact hfalse

/-- The order is selected before reading/checking, then subjected to the same
complete artifact coverage, ownership and uniqueness guards. -/
def prepareRecordsFor (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) :
    Except Error PreparedRecords := do
  let some raw := artifact.roleBinding | throw .missingBinding
  let binding : Ix.Kernel.Admission.Binding := ⟨raw.address, raw.bytes⟩
  let rawRecords := (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  let blobs := (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
  (Ix.Kernel.Admission.preflight limits rawRecords.toList blobs).mapError .bytes
  (Ix.Kernel.Admission.uniqueKeys rawRecords.toList blobs).mapError .bytes
  (Ix.Kernel.Admission.authenticate Address.admissionHash rawRecords.toList blobs).mapError .bytes
  let table ← (Ix.Kernel.Admission.admitBinding Address.admissionHash binding).mapError .binding
  let constants ← (Ix.Kernel.Admission.decodeWithin limits rawRecords.toList).mapError .bytes
  -- the strict admission's universe-parameter bound, before anything reads a record
  (Ix.Kernel.Admission.admitLevels constants).mapError .admission
  let store : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
  checkBindings table store
  let preRecords ← (Ix.RoleBinding.preludeRecords table (store[·]?) Ix.Kernel.preludeShape).mapError .prelude
  let pre : Prelude .anon ← (readPrelude table preRecords #[] blobs).mapError .prelude
  (checkPreludeShape pre).mapError .prelude
  (checkFallbackRecursors pre).mapError .prelude
  checkPreludePinned table preRecords
  let order := match requested with
    | none => Ixon.CheckOrder.wholeEnv table pre constants.toArray
    | some order => order
  unless order.size == rawRecords.size do throw (.coverage "record order does not cover the artifact")
  let (ordered,decoded) ← materializeOrder artifact store order
  let hints := Hints.ofRecords constants.toArray artifact.anonHints
  return { prepared := { binding, table, pre, records := ordered, blobs, hints }
           constants := decoded }

/-- Existing callers retain the original wholeEnv policy. -/
def prepareRecords (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) : Except Error PreparedRecords :=
  prepareRecordsFor artifact limits none

def prepareRecordsAt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) : Except Error PreparedRecords :=
  prepareRecordsFor artifact limits (some order)

/-- `prepareRecordsFor` with the records decoded in parallel
(`decodeRecordsPar`): the same preparation, the same value and the same
first refusal (`prepareRecordsForPar_eq`), for hosts that run it outside
a certified entry. -/
def prepareRecordsForPar (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) :
    Except Error PreparedRecords := do
  let some raw := artifact.roleBinding | throw .missingBinding
  let binding : Ix.Kernel.Admission.Binding := ⟨raw.address, raw.bytes⟩
  let rawRecords := (artifact.consts.toArray.map fun (a, c) => (a, c.rawBytes)).qsort
    fun x y => x.1.cmpBytes y.1 == .lt
  let blobs := (artifact.blobs.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList
  (Ix.Kernel.Admission.preflight limits rawRecords.toList blobs).mapError .bytes
  (Ix.Kernel.Admission.uniqueKeys rawRecords.toList blobs).mapError .bytes
  let tasks := Nat.max 1 (limits.workers.getD 32)
  (Ix.RoleBinding.RecordDecoding.authenticateParallel tasks Address.admissionHash rawRecords.toList blobs).mapError .bytes
  let table ← (Ix.Kernel.Admission.admitBinding Address.admissionHash binding).mapError .binding
  let constants ← (decodeWithinPar limits rawRecords.toList).mapError .bytes
  (Ix.Kernel.Admission.admitLevels constants).mapError .admission
  let store : RecordStore := constants.foldl (fun m (a, c) => m.insert a c) {}
  checkBindings table store
  let preRecords ← (Ix.RoleBinding.preludeRecords table (store[·]?) Ix.Kernel.preludeShape).mapError .prelude
  let pre : Prelude .anon ← (readPrelude table preRecords #[] blobs).mapError .prelude
  (checkPreludeShape pre).mapError .prelude
  (checkFallbackRecursors pre).mapError .prelude
  checkPreludePinned table preRecords
  let order := match requested with
    | none => Ixon.CheckOrder.wholeEnv table pre constants.toArray
    | some order => order
  unless order.size == rawRecords.size do throw (.coverage "record order does not cover the artifact")
  let (ordered,decoded) ← materializeOrderPar tasks artifact store order
  let hints := Hints.ofRecordsPar tasks constants.toArray artifact.anonHints
  return { prepared := { binding, table, pre, records := ordered, blobs, hints }
           constants := decoded }

theorem prepareRecordsForPar_eq (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) :
    prepareRecordsForPar artifact limits requested = prepareRecordsFor artifact limits requested := by
  unfold prepareRecordsForPar prepareRecordsFor
  simp only [decodeWithinPar_eq, Ix.RoleBinding.RecordDecoding.authenticateParallel_eq,
    materializeOrderPar_eq, Hints.ofRecordsPar_eq]

/-- `prepareRecords` with the records decoded in parallel
(`prepareRecordsPar_eq`). -/
def prepareRecordsPar (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) :
    Except Error PreparedRecords :=
  prepareRecordsForPar artifact limits none

theorem prepareRecordsPar_eq (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) :
    prepareRecordsPar artifact limits = prepareRecords artifact limits :=
  prepareRecordsForPar_eq artifact limits none

def prepareFor (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) : Except Error Prepared := do
  let input ← prepareRecordsFor artifact limits requested
  let p := input.prepared
  let (evidence, declarations) ← (Ix.Kernel.Admission.prepareWith Address.admissionHash p.binding p.pre limits
    p.records p.blobs p.hints.lookup).mapError .admission
  checkEvidence p.table evidence declarations
  return p

def prepare (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) : Except Error Prepared :=
  prepareFor artifact limits none

def prepareAt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) : Except Error Prepared :=
  prepareFor artifact limits (some order)

/-- **The strict admission's pinned roles** on the prepared table
(`Ix.Kernel.Admission.admitPinnedRoles`): under
`committed`, the default, the artifact's table binds the string-literal support
and `True`, `True.intro` where the committed default table does, or not at all;
under `trustAnchors`, `True` and `True.intro` remain pinned while custom
literal-support bindings are allowed; `asBound` takes the artifact's own
bindings, which the fold validates by type only. Every entry below runs it
before the kernel. -/
def Prepared.admitPins (p : Prepared) (pins : Ix.Kernel.Admission.RolePins) : Except Error Unit :=
  (Ix.Kernel.Admission.admitPinnedRoles pins p.table).mapError .admission

/-- This is a receipt of these two actual runs, not an arbitrary stored
verdict. It does not certify a host claim or a relation to a source program. -/
structure Receipt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) where
  prepared : Prepared
  target : Ix.Kernel.Env .anon
  preparedFrom : prepare artifact limits = .ok prepared
  checked : Ix.Kernel.Admission.checkBytesWith Address.admissionHash prepared.binding prepared.pre
    limits prepared.records prepared.blobs prepared.hints.lookup = .ok target

/-- `Ix.Kernel.Admission.prepareWith` with parallel authentication and decoding
(`prepareWithPar_eq`). -/
def prepareWithPar (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (pre : Prelude .anon) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Ix.Kernel.Admission.Error (Ix.Kernel.Evidences .anon × Array (Ix.Kernel.Declaration .anon)) := do
  let tasks := Nat.max 1 (limits.workers.getD 32)
  (Ix.Kernel.Admission.preflight limits records blobs).mapError Ix.Kernel.Admission.Error.ofBytes
  (Ix.Kernel.Admission.uniqueKeys records blobs).mapError Ix.Kernel.Admission.Error.ofBytes
  (Ix.RoleBinding.RecordDecoding.authenticateParallel tasks hash records blobs).mapError
    Ix.Kernel.Admission.Error.ofBytes
  let t ← (Ix.Kernel.Admission.admitBinding hash binding).mapError .binding
  let constants ← (decodeWithinPar limits records).mapError Ix.Kernel.Admission.Error.ofBytes
  let (ev, decls) ← Ix.Kernel.Admission.readStream hash t pre constants blobs hint
  pure (ev, Ix.Kernel.Frontend.preparePrelude pre.ix decls)

theorem prepareWithPar_eq (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
    (pre : Prelude .anon) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) :
    prepareWithPar hash binding pre limits records blobs hint =
      Ix.Kernel.Admission.prepareWith hash binding pre limits records blobs hint := by
  unfold prepareWithPar Ix.Kernel.Admission.prepareWith
  simp only [Ix.RoleBinding.RecordDecoding.authenticateParallel_eq, decodeWithinPar_eq]

/-- `Ix.Kernel.Admission.checkBytesUnder` with parallel authentication and decoding
(`checkBytesUnderPar_eq`). -/
def checkBytesUnderPar (policy : Ix.Kernel.Cached.AxiomPolicy) (hash : ByteArray → Address)
    (binding : Ix.Kernel.Admission.Binding) (pre : Prelude .anon)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint := fun _ => none) :
    Except Ix.Kernel.Admission.Error (Ix.Kernel.Env .anon × List (Ix.Kernel.ConstantVal .anon)) := do
  let tasks := Nat.max 1 (limits.workers.getD 32)
  (Ix.Kernel.Admission.preflight limits records blobs).mapError Ix.Kernel.Admission.Error.ofBytes
  (Ix.Kernel.Admission.uniqueKeys records blobs).mapError Ix.Kernel.Admission.Error.ofBytes
  (Ix.RoleBinding.RecordDecoding.authenticateParallel tasks hash records blobs).mapError
    Ix.Kernel.Admission.Error.ofBytes
  let t ← (Ix.Kernel.Admission.admitBinding hash binding).mapError .binding
  let constants ← (decodeWithinPar limits records).mapError Ix.Kernel.Admission.Error.ofBytes
  Ix.Kernel.Admission.checkConstantsUnder policy hash t pre constants blobs hint limits.fold

theorem checkBytesUnderPar_eq (policy : Ix.Kernel.Cached.AxiomPolicy) (hash : ByteArray → Address)
    (binding : Ix.Kernel.Admission.Binding) (pre : Prelude .anon)
    (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) :
    checkBytesUnderPar policy hash binding pre limits records blobs hint =
      Ix.Kernel.Admission.checkBytesUnder policy hash binding pre limits records blobs hint := by
  unfold checkBytesUnderPar Ix.Kernel.Admission.checkBytesUnder
  simp only [Ix.RoleBinding.RecordDecoding.authenticateParallel_eq, decodeWithinPar_eq]

/-- Output of `prepareFor` paired with the already-computed `prepareWith` result so
`check` / `checkAt` run `prepareWith` once rather than twice. -/
structure PreparedWithEvidence (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) where
  prepared : Prepared
  evidence : Ix.Kernel.Evidences .anon
  declarations : Array (Ix.Kernel.Declaration .anon)
  preparedFrom : prepareFor artifact limits requested = .ok prepared
  preparedWith : Ix.Kernel.Admission.prepareWith Address.admissionHash prepared.binding
    prepared.pre limits prepared.records prepared.blobs prepared.hints.lookup =
    .ok (evidence, declarations)

def prepareForWithEvidence (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (requested : Option (Array Address)) (input : PreparedRecords)
    (hinput : prepareRecordsFor artifact limits requested = .ok input) :
    Except Error (PreparedWithEvidence artifact limits requested) :=
  let p := input.prepared
  match hpw : prepareWithPar Address.admissionHash p.binding p.pre limits
      p.records p.blobs p.hints.lookup with
  | .error e => .error (.admission e)
  | .ok (ev, ds) =>
    have hpw' : Ix.Kernel.Admission.prepareWith Address.admissionHash p.binding p.pre limits
        p.records p.blobs p.hints.lookup = .ok (ev, ds) := by
      rw [← prepareWithPar_eq]; exact hpw
    match hev : checkEvidence p.table ev ds with
    | .error e => .error e
    | .ok () =>
      have hprep : prepareFor artifact limits requested = .ok p := by
        unfold prepareFor
        dsimp only [p] at hpw' hev ⊢
        simp only [bind, Except.bind, Except.mapError, hinput, hpw', hev, pure, Except.pure]
      .ok ⟨p, ev, ds, hprep, hpw'⟩

def checkFromInput (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (input : PreparedRecords) (hinput : prepareRecords artifact limits = .ok input)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Receipt artifact limits) :=
  match prepareForWithEvidence artifact limits none input hinput with
  | .error e => .error e
  | .ok w =>
    match w.prepared.admitPins pins with
    | .error e => .error e
    | .ok () =>
      match hcheck : Ix.KernelCheck.CachedEntryAnon.checkDeclsVerifiedAnon w.evidence w.declarations limits.fold with
      | .error (e, i) => .error (.admission (.kernel e i))
      | .ok target =>
        have hcheck' : Ix.Kernel.Cached.checkDecls .verified w.evidence w.declarations limits.fold = .ok target := hcheck
        have checked : Ix.Kernel.Admission.checkBytesWith Address.admissionHash w.prepared.binding
            w.prepared.pre limits w.prepared.records w.prepared.blobs w.prepared.hints.lookup = .ok target := by
          unfold Ix.Kernel.Admission.checkBytesWith
          simp only [bind, Except.bind, Except.mapError, w.preparedWith, hcheck']
        .ok ⟨w.prepared, target, w.preparedFrom, checked⟩

def check (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Receipt artifact limits) :=
  match hpar : prepareRecordsPar artifact limits with
  | .error e => .error e
  | .ok input =>
    checkFromInput artifact limits input (by rw [← prepareRecordsPar_eq]; exact hpar) pins

/-- The order is part of this receipt's type. Its target is the result of the
actual chosen-order entry, fixed before any supplied model is quantified. -/
structure OrderedReceipt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) where
  prepared : Prepared
  target : Ix.Kernel.Env .anon
  preparedFrom : prepareAt artifact limits order = .ok prepared
  checked : Ix.Kernel.Admission.checkBytesWith Address.admissionHash prepared.binding prepared.pre
    limits prepared.records prepared.blobs prepared.hints.lookup = .ok target

def checkAtFromInput (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (order : Array Address) (input : PreparedRecords)
    (hinput : prepareRecordsAt artifact limits order = .ok input)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (OrderedReceipt artifact limits order) :=
  match prepareForWithEvidence artifact limits (some order) input hinput with
  | .error e => .error e
  | .ok w =>
    match w.prepared.admitPins pins with
    | .error e => .error e
    | .ok () =>
      match hcheck : Ix.KernelCheck.CachedEntryAnon.checkDeclsVerifiedAnon w.evidence w.declarations limits.fold with
      | .error (e, i) => .error (.admission (.kernel e i))
      | .ok target =>
        have hcheck' : Ix.Kernel.Cached.checkDecls .verified w.evidence w.declarations limits.fold = .ok target := hcheck
        have checked : Ix.Kernel.Admission.checkBytesWith Address.admissionHash w.prepared.binding
            w.prepared.pre limits w.prepared.records w.prepared.blobs w.prepared.hints.lookup = .ok target := by
          unfold Ix.Kernel.Admission.checkBytesWith
          simp only [bind, Except.bind, Except.mapError, w.preparedWith, hcheck']
        .ok ⟨w.prepared, target, w.preparedFrom, checked⟩

def checkAt (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) (order : Array Address)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (OrderedReceipt artifact limits order) :=
  match hpar : prepareRecordsForPar artifact limits (some order) with
  | .error e => .error e
  | .ok input =>
    checkAtFromInput artifact limits order input
      (by unfold prepareRecordsAt; rw [← prepareRecordsForPar_eq]; exact hpar) pins

/-- A receipt of preparation and of the check that admits user axioms
(`Admission.checkBytesUnder .allowUser`), with the kernel's list of the user
axioms among the declarations it ran over (`axioms`). Its accept holds only
under them: no theorem covers it and no host statement is issued for it,
unless the list is empty, when it is a receipt of the certified entry
(`ReceiptConditional.toReceipt`). -/
structure ReceiptConditional (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) where
  prepared : Prepared
  target : Ix.Kernel.Env .anon
  axioms : List (Ix.Kernel.ConstantVal .anon)
  preparedFrom : prepare artifact limits = .ok prepared
  checked : Ix.Kernel.Admission.checkBytesUnder .allowUser Address.admissionHash prepared.binding
    prepared.pre limits prepared.records prepared.blobs prepared.hints.lookup = .ok (target, axioms)

def checkConditional (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (ReceiptConditional artifact limits) :=
  match hpar : prepareRecordsPar artifact limits with
  | .error e => .error e
  | .ok input =>
    match prepareForWithEvidence artifact limits none input
        (by change prepareRecords artifact limits = .ok input; rw [← prepareRecordsPar_eq]; exact hpar) with
    | .error e => .error e
    | .ok w =>
      match w.prepared.admitPins pins with
      | .error e => .error e
      | .ok () =>
        match checkedPar : checkBytesUnderPar .allowUser Address.admissionHash w.prepared.binding
            w.prepared.pre limits w.prepared.records w.prepared.blobs w.prepared.hints.lookup with
        | .error e => .error (.admission e)
        | .ok (target, axioms) =>
          have checked : Ix.Kernel.Admission.checkBytesUnder .allowUser Address.admissionHash
              w.prepared.binding w.prepared.pre limits w.prepared.records w.prepared.blobs
              w.prepared.hints.lookup = .ok (target, axioms) := by
            rw [← checkBytesUnderPar_eq]; exact checkedPar
          .ok ⟨w.prepared, target, axioms, w.preparedFrom, checked⟩

/-- **A conditional receipt that lists no user axiom is a receipt of the
certified entry**, with the same preparation and environment (T1,
`Admission.checkBytesUnder_strict_of_nil`). One run of the check that admits
user axioms therefore also gives the certified receipt, and the host statement,
of an artifact that declares none. -/
def ReceiptConditional.toReceipt {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (receipt : ReceiptConditional artifact limits) (noAxioms : receipt.axioms = []) :
    Receipt artifact limits where
  prepared := receipt.prepared
  target := receipt.target
  preparedFrom := receipt.preparedFrom
  checked := Ix.Kernel.Admission.checkBytesUnder_strict_of_nil (policy := .allowUser) (by
    rw [← noAxioms]
    exact receipt.checked)

end Ix.RoleBinding.Artifact
