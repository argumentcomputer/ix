import IxCC.X86.Decode

/-!
# Fast balanced-tree decoder lookup (`Table.lookupFast`, `Decode.oneFast`)

`Table.lookup` scans `Table.index` linearly on every decoded instruction.
`Table.lookupFast` stores the exact same `(key, Op)` entries in a balanced
binary search tree (`KeyBST`, depth ≤ 10), using pure structural recursion
so lookups cost `O(log |Table.index|)` steps both natively and in Lean's
kernel. `Table.lookup` and `Decode.one` remain unchanged, while
`Table.lookupFast_eq` and `Decode.oneFast_eq` prove exact pointwise equality
for every key and every byte sequence.
-/

namespace IxCC.X86.Table

/-- A binary search tree mapping decoder keys (`Nat`) to table rows (`Op`). -/
inductive KeyBST where
  | leaf
  | node (key : Nat) (value : Op) (left right : KeyBST)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace KeyBST

def get? : KeyBST → Nat → Option Op
  | .leaf, _ => none
  | .node k v l r, target =>
    if target < k then l.get? target
    else if target == k then some v
    else r.get? target

def toList : KeyBST → List (Nat × Op)
  | .leaf => []
  | .node k v l r => l.toList ++ (k, v) :: r.toList

/-- Strict BST ordering check within optional `(lo, hi)` bounds. -/
def ordered (lo hi : Option Nat) : KeyBST → Bool
  | .leaf => true
  | .node k _ l r =>
    (match lo with | none => true | some a => decide (a < k)) &&
    (match hi with | none => true | some b => decide (k < b)) &&
    l.ordered lo (some k) && r.ordered (some k) hi

def mergeSortedAux : Nat → List (Nat × Op) → List (Nat × Op) → List (Nat × Op)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeSortedAux fuel xs (y :: ys)
    else y :: mergeSortedAux fuel (x :: xs) ys

def mergePairs : List (List (Nat × Op)) → List (List (Nat × Op))
  | a :: b :: rest => mergeSortedAux (a.length + b.length) a b :: mergePairs rest
  | other => other

def mergeAll : Nat → List (List (Nat × Op)) → List (Nat × Op)
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | fuel + 1, xss => mergeAll fuel (mergePairs xss)

def sortEntries (xs : List (Nat × Op)) : List (Nat × Op) :=
  mergeAll 16 (xs.map ([·]))

/-- Build a balanced BST consuming up to `n` entries from a sorted list using
structural recursion on `depth`. Returns `(tree, rest)`. -/
def ofSortedAux : Nat → Nat → List (Nat × Op) → KeyBST × List (Nat × Op)
  | _, 0, xs => (.leaf, xs)
  | 0, _, xs => (.leaf, xs)
  | depth + 1, n, xs =>
    let leftCount := n / 2
    let (left, rest1) := ofSortedAux depth leftCount xs
    match rest1 with
    | [] => (left, [])
    | (k, v) :: rest2 =>
      let (right, rest3) := ofSortedAux depth (n - leftCount - 1) rest2
      (.node k v left right, rest3)

def ofSorted (xs : List (Nat × Op)) : KeyBST :=
  (ofSortedAux 16 xs.length xs).1

private theorem mem_mergeSortedAux (fuel : Nat) (p : Nat × Op) :
    ∀ xs ys, p ∈ mergeSortedAux fuel xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction fuel with
  | zero => intro xs ys; simp [mergeSortedAux]
  | succ fuel ih =>
    intro xs ys
    cases xs with
    | nil => simp [mergeSortedAux]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSortedAux]
      | cons y ys =>
        simp only [mergeSortedAux]
        split
        · simp only [List.mem_cons, ih xs (y :: ys), or_assoc]
        · simp only [List.mem_cons, ih (x :: xs) ys]
          constructor
          · rintro (rfl | (rfl | h) | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h))
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

private theorem mem_mergePairs (p : Nat × Op) :
    ∀ xss, (∃ l ∈ mergePairs xss, p ∈ l) ↔ (∃ l ∈ xss, p ∈ l)
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.mem_cons, exists_eq_or_imp, mem_mergeSortedAux, mem_mergePairs p rest, or_assoc]

private theorem mem_mergeAll (fuel : Nat) (p : Nat × Op) :
    ∀ xss, p ∈ mergeAll fuel xss ↔ ∃ l ∈ xss, p ∈ l := by
  induction fuel with
  | zero =>
    intro xss
    cases xss with
    | nil => simp [mergeAll]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b rest => simp [mergeAll, List.mem_flatten]
  | succ fuel ih =>
    intro xss
    cases xss with
    | nil => simp [mergeAll]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b rest =>
        simp only [mergeAll, ih, mem_mergePairs]

theorem mem_sortEntries (xs : List (Nat × Op)) (p : Nat × Op) :
    p ∈ sortEntries xs ↔ p ∈ xs := by
  rw [sortEntries, mem_mergeAll]
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_singleton.mp hp with rfl
    exact hq
  · intro hp
    exact ⟨[p], List.mem_map.mpr ⟨p, hp, rfl⟩, List.mem_singleton.mpr rfl⟩

private theorem ordered_bounds {t : KeyBST} {lo hi : Option Nat}
    (hord : t.ordered lo hi = true) :
    ∀ p ∈ t.toList, (∀ a, lo = some a → a < p.1) ∧ (∀ b, hi = some b → p.1 < b) := by
  induction t generalizing lo hi with
  | leaf =>
    intro p hp
    cases hp
  | node k v l r ihl ihr =>
    simp only [ordered, Bool.and_eq_true] at hord
    obtain ⟨⟨⟨hlo, hhi⟩, hlord⟩, hrord⟩ := hord
    have hlo' : ∀ a, lo = some a → a < k := by
      intro a ha; subst ha; simpa using hlo
    have hhi' : ∀ b, hi = some b → k < b := by
      intro b hb; subst hb; simpa using hhi
    intro p hp
    simp only [toList, List.mem_append, List.mem_cons] at hp
    rcases hp with hpl | rfl | hpr
    · obtain ⟨h1, h2⟩ := ihl hlord p hpl
      exact ⟨h1, fun b hb => Nat.lt_trans (h2 k rfl) (hhi' b hb)⟩
    · exact ⟨hlo', hhi'⟩
    · obtain ⟨h1, h2⟩ := ihr hrord p hpr
      exact ⟨fun a ha => Nat.lt_trans (hlo' a ha) (h1 k rfl), h2⟩

private theorem find?_eq_none_of_forall {l : List (Nat × Op)} {target : Nat}
    (h : ∀ p ∈ l, p.1 ≠ target) : l.find? (fun e => e.1 == target) = none := by
  rw [List.find?_eq_none]
  intro p hp
  simp [h p hp]

theorem get?_eq_find? {t : KeyBST} {lo hi : Option Nat}
    (hord : t.ordered lo hi = true) (target : Nat) :
    t.get? target = (t.toList.find? (fun e => e.1 == target)).map (·.2) := by
  induction t generalizing lo hi with
  | leaf => rfl
  | node k v l r ihl ihr =>
    simp only [ordered, Bool.and_eq_true] at hord
    obtain ⟨⟨_, hlord⟩, hrord⟩ := hord
    have hl_lt : ∀ p ∈ l.toList, p.1 < k := fun p hp => (ordered_bounds hlord p hp).2 k rfl
    have hr_gt : ∀ p ∈ r.toList, k < p.1 := fun p hp => (ordered_bounds hrord p hp).1 k rfl
    simp only [get?, toList, List.find?_append]
    split
    · rename_i hlt
      have hr_none : r.toList.find? (fun e => e.1 == target) = none :=
        find?_eq_none_of_forall fun p hp => by have := hr_gt p hp; omega
      have hkne : (k == target) = false := beq_false_of_ne (by omega)
      simp only [List.find?_cons, hkne, hr_none, Option.or_none]
      exact ihl hlord
    · rename_i hge
      have hl_none : l.toList.find? (fun e => e.1 == target) = none :=
        find?_eq_none_of_forall fun p hp => by have := hl_lt p hp; omega
      rw [hl_none, Option.none_or]
      split
      · rename_i heq
        have heq' : target = k := beq_iff_eq.mp heq
        subst heq'
        simp
      · rename_i hne
        have hne' : target ≠ k := fun h => hne (beq_iff_eq.mpr h)
        have hne2 : (k == target) = false := beq_false_of_ne (Ne.symm hne')
        simp only [List.find?_cons, hne2]
        exact ihr hrord

end KeyBST

/-- Balanced BST indexing every `(key, Op)` entry of `Table.index`. -/
def tableBST : KeyBST := KeyBST.ofSorted (KeyBST.sortEntries index)

/-- Fast `O(log |Table.index|)` decoder lookup, proved equal to `Table.lookup`. -/
def lookupFast (k : Nat) : Option Op := tableBST.get? k

set_option maxRecDepth 65536 in
private theorem tableBST_ordered : tableBST.ordered none none = true := by decide

set_option maxRecDepth 65536 in
private theorem tableBST_toList_eq : tableBST.toList = KeyBST.sortEntries index := by decide

private theorem nodup_keys_unique {xs : List (Nat × Op)} (hnodup : (xs.map Prod.fst).Nodup)
    {k : Nat} {v₁ v₂ : Op} (h1 : (k, v₁) ∈ xs) (h2 : (k, v₂) ∈ xs) : v₁ = v₂ := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with h2eq | h2'
      · exact (Prod.mk.inj h2eq).2.symm
      · exact False.elim (hnotmem (List.mem_map.mpr ⟨(k, v₂), h2', rfl⟩))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnotmem (List.mem_map.mpr ⟨(k, v₁), h1', rfl⟩))
      · exact ih hnodup_tl h1' h2'

private theorem find?_eq_of_mem_iff {a b : List (Nat × Op)} (hnodup : (a.map Prod.fst).Nodup)
    (hmem : ∀ p, p ∈ b ↔ p ∈ a) (k : Nat) :
    (b.find? (fun e => e.1 == k)).map Prod.snd = (a.find? (fun e => e.1 == k)).map Prod.snd := by
  cases ha : a.find? (fun e => e.1 == k) with
  | none =>
    have hnone : b.find? (fun e => e.1 == k) = none := by
      rw [List.find?_eq_none]
      intro p hp
      exact List.find?_eq_none.mp ha p ((hmem p).mp hp)
    rw [hnone]
  | some pa =>
    have hpa_mem : pa ∈ a := List.mem_of_find?_eq_some ha
    have hpa_k : pa.1 = k := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Op => e.1 == k) ha)
    cases hb : b.find? (fun e => e.1 == k) with
    | none =>
      have hcontra := List.find?_eq_none.mp hb pa ((hmem pa).mpr hpa_mem)
      simp [hpa_k] at hcontra
    | some pb =>
      have hpb_mem : pb ∈ a := (hmem pb).mp (List.mem_of_find?_eq_some hb)
      have hpb_k : pb.1 = k := beq_iff_eq.mp (List.find?_some (p := fun e : Nat × Op => e.1 == k) hb)
      rcases pa with ⟨ka, va⟩
      rcases pb with ⟨kb, vb⟩
      dsimp only at hpa_k hpb_k ⊢
      subst hpa_k; subst hpb_k
      exact congrArg some (nodup_keys_unique hnodup hpb_mem hpa_mem)

/-- Pointwise equality of the balanced-tree lookup and the specification lookup. -/
theorem lookupFast_eq (k : Nat) : lookupFast k = lookup k := by
  unfold lookupFast lookup
  rw [KeyBST.get?_eq_find? tableBST_ordered k, tableBST_toList_eq]
  exact find?_eq_of_mem_iff table_injective (KeyBST.mem_sortEntries index) k

end IxCC.X86.Table

namespace IxCC.X86.Decode

/-- `body` using the balanced-tree lookup `Table.lookupFast`. -/
def bodyFast (lp : LegacyPrefix) (rexByte : Option Rex) (map : OpMap) (opcode : UInt8) : Parser Operation :=
  match Table.lookupFast (Table.key lp (Rex.bits rexByte).w map opcode 8) with
  | some o => operands o rexByte opcode none
  | none => do
      let modrm ← byte
      let o ← lift (Table.lookupFast (Table.key lp (Rex.bits rexByte).w map opcode (modReg modrm)))
      operands o rexByte opcode (some modrm)

/-- `opcodeStage` using `bodyFast`. -/
def opcodeStageFast (lp : LegacyPrefix) (rexByte : Option Rex) (first : UInt8) : Parser Operation :=
  if first == 0x0f then do
    let b1 ← byte
    if b1 == 0x38 then do
      let opcode ← byte
      bodyFast lp rexByte .x0F38 opcode
    else if b1 == 0x3a then do
      let opcode ← byte
      bodyFast lp rexByte .x0F3A opcode
    else
      bodyFast lp rexByte .x0F b1
  else bodyFast lp rexByte .legacy first

/-- `rexStage` using `opcodeStageFast`. -/
def rexStageFast (lp : LegacyPrefix) (first : UInt8) : Parser Operation :=
  match rex? first with
  | some rex => do
      let next ← byte
      opcodeStageFast lp (some rex) next
  | none => opcodeStageFast lp none first

/-- `vexBody` using `Table.lookupFast`. -/
def vexBodyFast (lp : LegacyPrefix) (rex : Rex) (vvvvCode : Nat) (map : OpMap) (opcode : UInt8) :
    Parser Operation :=
  match Table.lookupFast (Table.key lp rex.w map opcode 8) with
  | some o => vexOperands o rex vvvvCode opcode none
  | none => do
      let modrm ← byte
      let o ← lift (Table.lookupFast (Table.key lp rex.w map opcode (modReg modrm)))
      vexOperands o rex vvvvCode opcode (some modrm)

/-- `vexStage` using `vexBodyFast`. -/
def vexStageFast : Parser Operation := do
  let b1 ← byte
  let b2 ← byte
  let map ← lift (vexMap? (b1.toNat % 32))
  let vexL := b2.toNat / 4 % 2 == 1
  if vexL then fail
  else do
    let rex : Rex := ⟨b2.toNat / 128 == 1, b1.toNat / 128 == 0,
      b1.toNat / 64 % 2 == 0, b1.toNat / 32 % 2 == 0⟩
    let vvvvCode := 15 - (b2.toNat / 8 % 16)
    let lp := vexPP (b2.toNat % 4)
    let opcode ← byte
    vexBodyFast lp rex vvvvCode map opcode

/-- Fast instruction decoder using `Table.lookupFast` (`oneFast_eq`). -/
def oneFast : Parser Operation := do
  let first ← byte
  if first == 0x66 then do
    let next ← byte
    rexStageFast .p66 next
  else if first == 0xf2 then do
    let next ← byte
    rexStageFast .pF2 next
  else if first == 0xf3 then do
    let next ← byte
    rexStageFast .pF3 next
  else if first == 0xc4 then
    vexStageFast
  else rexStageFast .none first

theorem bodyFast_eq (lp : LegacyPrefix) (rexByte : Option Rex) (map : OpMap) (opcode : UInt8) :
    bodyFast lp rexByte map opcode = body lp rexByte map opcode := by
  unfold bodyFast body
  rw [Table.lookupFast_eq]
  cases Table.lookup (Table.key lp (Rex.bits rexByte).w map opcode 8) with
  | some o => rfl
  | none =>
    apply congrArg (Bind.bind byte)
    funext modrm
    rw [Table.lookupFast_eq]

theorem opcodeStageFast_eq (lp : LegacyPrefix) (rexByte : Option Rex) (first : UInt8) :
    opcodeStageFast lp rexByte first = opcodeStage lp rexByte first := by
  unfold opcodeStageFast opcodeStage
  split
  · apply congrArg (Bind.bind byte)
    funext b1
    split
    · apply congrArg (Bind.bind byte)
      funext opcode
      exact bodyFast_eq lp rexByte .x0F38 opcode
    · split
      · apply congrArg (Bind.bind byte)
        funext opcode
        exact bodyFast_eq lp rexByte .x0F3A opcode
      · exact bodyFast_eq lp rexByte .x0F b1
  · exact bodyFast_eq lp rexByte .legacy first

theorem rexStageFast_eq (lp : LegacyPrefix) (first : UInt8) :
    rexStageFast lp first = rexStage lp first := by
  unfold rexStageFast rexStage
  cases rex? first with
  | none => exact opcodeStageFast_eq lp none first
  | some rex =>
    apply congrArg (Bind.bind byte)
    funext next
    exact opcodeStageFast_eq lp (some rex) next

theorem vexBodyFast_eq (lp : LegacyPrefix) (rex : Rex) (vvvvCode : Nat) (map : OpMap) (opcode : UInt8) :
    vexBodyFast lp rex vvvvCode map opcode = vexBody lp rex vvvvCode map opcode := by
  unfold vexBodyFast vexBody
  rw [Table.lookupFast_eq]
  cases Table.lookup (Table.key lp rex.w map opcode 8) with
  | some o => rfl
  | none =>
    apply congrArg (Bind.bind byte)
    funext modrm
    rw [Table.lookupFast_eq]

theorem vexStageFast_eq : vexStageFast = vexStage := by
  unfold vexStageFast vexStage
  apply congrArg (Bind.bind byte); funext b1
  apply congrArg (Bind.bind byte); funext b2
  apply congrArg (Bind.bind (lift (vexMap? (b1.toNat % 32)))); funext map
  dsimp only
  split
  · rfl
  · apply congrArg (Bind.bind byte); funext opcode
    exact vexBodyFast_eq _ _ _ map opcode

theorem oneFast_eq : oneFast = one := by
  unfold oneFast one
  apply congrArg (Bind.bind byte)
  funext first
  split
  · apply congrArg (Bind.bind byte)
    funext next
    exact rexStageFast_eq .p66 next
  · split
    · apply congrArg (Bind.bind byte)
      funext next
      exact rexStageFast_eq .pF2 next
    · split
      · apply congrArg (Bind.bind byte)
        funext next
        exact rexStageFast_eq .pF3 next
      · split
        · exact vexStageFast_eq
        · exact rexStageFast_eq .none first

end IxCC.X86.Decode
