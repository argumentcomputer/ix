import IxCC.X86.Table.Rows

/-!
# The decoder's row index

The decoder finds a row from the bytes it has parsed: the operand-size
prefix, REX.W, the opcode map, the opcode byte and, for group opcodes, the
ModRM.reg digit. `Table.index` expands every row to these keys (eight
opcode bytes for register-in-opcode rows) and `Table.lookup` searches it.

The facts below are kernel-evaluated `Bool` checks (`decide`, never
`native_decide`): keys are distinct, every row is found from its own
encoding, and every row's descriptor has the operand layout of its encoding
class. They say nothing about whether a row's opcode is the one the
processor uses; the hardware and LLVM gates test that.
-/

namespace IxCC.X86

def OpMap.code : OpMap → Nat
  | .legacy => 0
  | .x0F => 1
  | .x0F38 => 2
  | .x0F3A => 3
  | .vex0F => 4
  | .vex0F38 => 5
  | .vex0F3A => 6

/-- The ModRM.reg digit of a group row; 8 when the row has none. -/
def EncDesc.digit (enc : EncDesc) : Nat :=
  match enc.modrm with
  | .digit value => value
  | .none | .reg => 8

/-- The opcode bytes a row occupies: eight for register-in-opcode rows. -/
def EncDesc.opcodes (enc : EncDesc) : List UInt8 :=
  match enc.emb with
  | .regLow3 => (List.range 8).map fun low => enc.opcode + UInt8.ofNat low
  | .none => [enc.opcode]

namespace Table

/-- One decoder key: legacy prefix, REX.W, map, opcode byte and digit (8: none). -/
def key (lp : LegacyPrefix) (rexW : Bool) (map : OpMap) (opcode : UInt8) (digit : Nat) : Nat :=
  ((((lp.code * 2 + (if rexW then 1 else 0)) * 8 + map.code) * 256 + opcode.toNat) * 9) + digit

def rowKeys (o : Op) : List Nat :=
  let enc := (desc o).enc
  enc.opcodes.map fun opcode => key enc.lprefix enc.rexW enc.map opcode enc.digit

/-- Every row under each of its keys. -/
def index : List (Nat × Op) :=
  Op.rows.flatMap fun o => (rowKeys o).map fun k => (k, o)

def lookup (k : Nat) : Option Op :=
  (index.find? fun entry => entry.1 == k).map (·.2)

/-- A row is found from its own bytes: a plain row by its opcode alone; a
group row only once its ModRM digit is known. -/
def reachable (o : Op) : Bool :=
  let enc := (desc o).enc
  enc.opcodes.all fun opcode =>
    match enc.modrm with
    | .digit value =>
        decide (value < 8) && lookup (key enc.lprefix enc.rexW enc.map opcode 8) == none &&
          lookup (key enc.lprefix enc.rexW enc.map opcode value) == some o
    | .none | .reg => lookup (key enc.lprefix enc.rexW enc.map opcode 8) == some o

/-- An opcode byte is not mistaken for a prefix or a multi-byte escape. -/
def opcodeClear (map : OpMap) (opcode : UInt8) : Bool :=
  match map with
  | .x0F38 | .x0F3A | .vex0F | .vex0F38 | .vex0F3A => true
  | .x0F => opcode != 0x38 && opcode != 0x3a
  | .legacy =>
      opcode != 0x66 && opcode != 0xf2 && opcode != 0xf3 &&
      opcode != 0x0f && opcode != 0xc4 && !(0x40 ≤ opcode.toNat && opcode.toNat < 0x50)

def rmKinds (slot : Slot) : Bool :=
  slot.kinds == [.reg, .mem] || slot.kinds == [.mem] || slot.kinds == [.xmm]

def regKinds (slot : Slot) : Bool :=
  slot.kinds == [.reg] || slot.kinds == [.xmm]

def immKinds (kind : ImmKind) (slot : Slot) : Bool :=
  match kind with
  | .imm8 => slot.kinds == [.imm8]
  | .imm16 => slot.kinds == [.imm16]
  | .imm32 => slot.kinds == [.imm32] || slot.kinds == [.rel32]
  | .imm64 => slot.kinds == [.imm64]
  | .none => false

/-- The descriptor has the operand layout of the row's encoding class. -/
def shaped (o : Op) : Bool :=
  let d := desc o
  let enc := d.enc
  enc.opcodes.all (opcodeClear enc.map) &&
  (enc.emb != .regLow3 || (enc.opcode.toNat % 8 == 0 && enc.opcode.toNat < 248)) &&
  (!enc.map.isVex || enc.emb == .none) &&
  match o.form, d.slots with
  | .MR, [rm, reg] =>
      enc.modrm == .reg && enc.emb == .none && enc.imm == .none && rmKinds rm && regKinds reg
  | .RM, [reg, rm] =>
      enc.modrm == .reg && enc.emb == .none && enc.imm == .none && regKinds reg && rmKinds rm
  | .MI, [rm, imm] | .MI8, [rm, imm] =>
      enc.modrm != .none && enc.modrm != .reg && enc.emb == .none && rmKinds rm && immKinds enc.imm imm
  | .M, [rm] | .MC, [rm] =>
      enc.modrm != .none && enc.modrm != .reg && enc.emb == .none && enc.imm == .none && rmKinds rm
  | .OI, [reg, imm] =>
      enc.modrm == .none && enc.emb == .regLow3 && regKinds reg && immKinds enc.imm imm
  | .O, [reg] =>
      enc.modrm == .none && enc.emb == .regLow3 && enc.imm == .none && regKinds reg
  | .RMI, [reg, rm, imm] | .RMI8, [reg, rm, imm] =>
      enc.modrm == .reg && enc.emb == .none && regKinds reg && rmKinds rm && immKinds enc.imm imm
  | .RMV, [reg, rm, vvvv] =>
      enc.map.isVex && enc.modrm == .reg && enc.emb == .none && enc.imm == .none &&
      regKinds reg && rmKinds rm && regKinds vvvv
  | .VRM, [vvvv, reg, rm] =>
      enc.map.isVex && enc.modrm == .reg && enc.emb == .none && enc.imm == .none &&
      regKinds vvvv && regKinds reg && rmKinds rm
  | .D32, [rel] =>
      (enc.modrm == .none && enc.emb == .none &&
        ((enc.imm == .imm32 && rel.kinds == [.rel32]) || (enc.imm == .imm8 && rel.kinds == [.imm8]))) ||
      (enc.modrm != .none && enc.modrm != .reg && enc.emb == .none && enc.imm == .none && rmKinds rel)
  | .D32, [] => enc.modrm == .none && enc.emb == .none && enc.imm == .none
  | .ZO, [] => enc.modrm == .none && enc.emb == .none && enc.imm == .none
  | _, _ => false

/-- The longest encoding a row can have: prefixes, map, opcode, ModRM with
SIB and disp32, and the immediate. -/
def maxLength (o : Op) : Nat :=
  let enc := (desc o).enc
  (if enc.map.isVex then 3 else enc.lprefix.bytes.length + 1 + enc.map.bytes.length) + 1 +
    (if enc.modrm == .none then 0 else 6) + enc.imm.bytes

end Table

private def mergeNatAux : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeNatAux n xs (y :: ys)
    else y :: mergeNatAux n (x :: xs) ys

private theorem mergeNatAux_perm : ∀ (n : Nat) (xs ys : List Nat), (mergeNatAux n xs ys).Perm (xs ++ ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => by simp [mergeNatAux]
  | _ + 1, x :: xs, [] => by simp [mergeNatAux]
  | n + 1, x :: xs, y :: ys => by
    simp only [mergeNatAux]
    split
    · exact (mergeNatAux_perm n xs (y :: ys)).cons x
    · exact ((mergeNatAux_perm n (x :: xs) ys).cons y).trans (by
        simpa [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm)

private def mergeNat (xs ys : List Nat) : List Nat :=
  mergeNatAux (xs.length + ys.length) xs ys

private theorem mergeNat_perm (xs ys : List Nat) : (mergeNat xs ys).Perm (xs ++ ys) :=
  mergeNatAux_perm (xs.length + ys.length) xs ys

private def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeNat xs ys :: mergePairs rest

private theorem mergePairs_perm : ∀ (rss : List (List Nat)), (mergePairs rss).flatten.Perm rss.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | xs :: ys :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeNat_perm xs ys).append (mergePairs_perm rest)

private def mergeAll : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [xs] => xs
  | 0, rss => rss.flatten
  | n + 1, rss => mergeAll n (mergePairs rss)

private theorem mergeAll_perm : ∀ (n : Nat) (rss : List (List Nat)), (mergeAll n rss).Perm rss.flatten
  | _, [] => by simp [mergeAll]
  | _, [_] => by simp [mergeAll]
  | 0, _ :: _ :: _ => List.Perm.refl _
  | n + 1, xs :: ys :: rest =>
    (mergeAll_perm n (mergePairs (xs :: ys :: rest))).trans (mergePairs_perm (xs :: ys :: rest))

private def fastSort (xs : List Nat) : List Nat :=
  mergeAll 16 (xs.map ([·]))

private theorem flatten_map_singleton : ∀ (xs : List Nat), (xs.map ([·])).flatten = xs
  | [] => rfl
  | a :: as => by simp [flatten_map_singleton as]

private theorem fastSort_perm (xs : List Nat) : (fastSort xs).Perm xs := by
  have h := mergeAll_perm 16 (xs.map ([·]))
  rw [flatten_map_singleton] at h
  exact h

private def nonDecreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && nonDecreasing (b :: rest)

private theorem nonDecreasing_le_all :
    ∀ {a : Nat} {xs : List Nat}, nonDecreasing (a :: xs) = true → ∀ y ∈ xs, a ≤ y
  | _, [], _, _, h => nomatch h
  | a, b :: rest, h, y, hy => by
    simp only [nonDecreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.le_trans h.1 (nonDecreasing_le_all h.2 y hy)

private theorem nonDecreasing_pairwise :
    ∀ {xs : List Nat}, nonDecreasing xs = true → xs.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | _ :: rest, h =>
    List.pairwise_cons.mpr
      ⟨nonDecreasing_le_all h,
       nonDecreasing_pairwise (by
         cases rest with
         | nil => rfl
         | cons _ _ =>
           simp only [nonDecreasing, Bool.and_eq_true] at h
           exact h.2)⟩

private def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)

private theorem strictlyIncreasing_gt_all :
    ∀ {a : Nat} {xs : List Nat}, strictlyIncreasing (a :: xs) = true → ∀ y ∈ xs, a < y
  | _, [], _, _, h => nomatch h
  | a, b :: rest, h, y, hy => by
    simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (strictlyIncreasing_gt_all h.2 y hy)

private theorem strictlyIncreasing_nodup :
    ∀ {xs : List Nat}, strictlyIncreasing xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h =>
    List.nodup_cons.mpr
      ⟨fun ha => Nat.lt_irrefl a (strictlyIncreasing_gt_all h a ha),
       strictlyIncreasing_nodup (by
         cases rest with
         | nil => rfl
         | cons _ _ =>
           simp only [strictlyIncreasing, Bool.and_eq_true] at h
           exact h.2)⟩

private theorem strictlyIncreasing_pairwise :
    ∀ {xs : List Nat}, strictlyIncreasing xs = true → xs.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | _ :: rest, h =>
    List.pairwise_cons.mpr
      ⟨fun y hy => Nat.le_of_lt (strictlyIncreasing_gt_all h y hy),
       strictlyIncreasing_pairwise (by
         cases rest with
         | nil => rfl
         | cons _ _ =>
           simp only [strictlyIncreasing, Bool.and_eq_true] at h
           exact h.2)⟩

private def sortedDisjointAux : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _, [] => true
  | n + 1, a :: as, b :: bs =>
    if a < b then sortedDisjointAux n as (b :: bs)
    else if b < a then sortedDisjointAux n (a :: as) bs
    else false

private def sortedDisjoint (xs ys : List Nat) : Bool :=
  sortedDisjointAux (xs.length + ys.length + 1) xs ys

private theorem sortedDisjointAux_spec :
    ∀ (n : Nat) (xs ys : List Nat),
      xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      sortedDisjointAux n xs ys = true →
      ∀ x ∈ xs, x ∉ ys
  | 0, _, _, _, _, hd, _, _, _ => by cases hd
  | _ + 1, [], _, _, _, _, _, hx, _ => nomatch hx
  | _ + 1, _ :: _, [], _, _, _, _, _, hy => nomatch hy
  | n + 1, a :: as, b :: bs, hxs, hys, hd, x, hx, hy => by
    simp only [sortedDisjointAux] at hd
    split at hd
    · rename_i hab
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.lt_irrefl _ hab
        · have hby := (List.pairwise_cons.mp hys).1 x hy'
          exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hab hby)
      · exact sortedDisjointAux_spec n as (b :: bs) (List.pairwise_cons.mp hxs).2 hys hd x hx' hy
    · split at hd
      · rename_i hba
        rcases List.mem_cons.mp hy with rfl | hy'
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.lt_irrefl _ hba
          · have hax := (List.pairwise_cons.mp hxs).1 x hx'
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hba hax)
        · exact sortedDisjointAux_spec n (a :: as) bs hxs (List.pairwise_cons.mp hys).2 hd x hx hy'
      · cases hd

private theorem sortedDisjoint_spec (xs ys : List Nat)
    (hxs : xs.Pairwise (· ≤ ·)) (hys : ys.Pairwise (· ≤ ·))
    (hd : sortedDisjoint xs ys = true) : ∀ x ∈ xs, x ∉ ys :=
  sortedDisjointAux_spec (xs.length + ys.length + 1) xs ys hxs hys hd

private theorem find?_eq_some_of_nodup {α : Type} {l : List (Nat × α)}
    (hnd : (l.map (·.1)).Nodup) {k : Nat} {v : α} (hmem : (k, v) ∈ l) :
    l.find? (fun e => e.1 == k) = some (k, v) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hk : (k == k) = true := decide_eq_true (rfl : k = k)
      simp only [List.find?, hk]
    · have hne : hd.1 ≠ k := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hmem', rfl⟩)
      have hbeq : (hd.1 == k) = false := by
        cases h : (hd.1 == k)
        · rfl
        · exact absurd (of_decide_eq_true (show decide (hd.1 = k) = true from h)) hne
      simp only [List.find?, hbeq]
      exact ih hnd.2 hmem'

private theorem find?_eq_none_of_not_mem {α : Type} {l : List (Nat × α)} {k : Nat}
    (hnot : k ∉ l.map (·.1)) :
    l.find? (fun e => e.1 == k) = none := by
  apply List.find?_eq_none.mpr
  intro e he hbeq
  exact hnot (List.mem_map.mpr ⟨e, he, of_decide_eq_true (show decide (e.1 = k) = true from hbeq)⟩)

private def indexKeys : List Nat :=
  Table.index.map (·.1)

private abbrev sortedIndexKeys : List Nat :=
  fastSort indexKeys

private def groupDigit8Keys : List Nat :=
  Op.rows.flatMap fun o =>
    let enc := (desc o).enc
    match enc.modrm with
    | .digit _ => enc.opcodes.map fun opcode => Table.key enc.lprefix enc.rexW enc.map opcode 8
    | .none | .reg => []

private abbrev sortedGroupDigit8Keys : List Nat :=
  fastSort groupDigit8Keys

private def groupDigitBoundOk : Bool :=
  Op.rows.all fun o =>
    match (desc o).enc.modrm with
    | .digit value => decide (value < 8)
    | .none | .reg => true

private theorem sortedIndexKeys_strictlyIncreasing :
    strictlyIncreasing sortedIndexKeys = true := by decide +kernel

private theorem sortedGroupDigit8Keys_nonDecreasing :
    nonDecreasing sortedGroupDigit8Keys = true := by decide +kernel

private theorem groupDigit8_disjoint_index :
    sortedDisjoint sortedGroupDigit8Keys sortedIndexKeys = true := by decide +kernel

private theorem groupDigitBound_true :
    groupDigitBoundOk = true := by decide +kernel

private theorem op_beq_self_rows :
    Op.rows.all (fun o => o == o) = true := by decide +kernel

/-- Every row fits the architectural fifteen-byte instruction limit. -/
theorem table_bounded : Op.rows.all (fun o => decide (Table.maxLength o ≤ 15)) = true := by decide +kernel

/-- The index keys are pairwise distinct: the decoder is deterministic. -/
theorem table_injective : (Table.index.map (·.1)).Nodup := by
  change indexKeys.Nodup
  exact (fastSort_perm indexKeys).nodup_iff.mp
    (strictlyIncreasing_nodup sortedIndexKeys_strictlyIncreasing)

/-- Every row is found by the decoder from its own encoding fields. -/
theorem table_reachable : Op.rows.all Table.reachable = true := by
  have hdisj : ∀ k ∈ groupDigit8Keys, k ∉ indexKeys := by
    have hp1 : (fastSort groupDigit8Keys).Pairwise (· ≤ ·) :=
      nonDecreasing_pairwise sortedGroupDigit8Keys_nonDecreasing
    have hp2 : (fastSort indexKeys).Pairwise (· ≤ ·) :=
      strictlyIncreasing_pairwise sortedIndexKeys_strictlyIncreasing
    intro k hk hmem
    have hk' := (fastSort_perm groupDigit8Keys).symm.subset hk
    have hm' := (fastSort_perm indexKeys).symm.subset hmem
    exact sortedDisjoint_spec (fastSort groupDigit8Keys) (fastSort indexKeys) hp1 hp2
      groupDigit8_disjoint_index k hk' hm'
  rw [List.all_eq_true]
  intro o ho
  unfold Table.reachable
  rw [List.all_eq_true]
  intro opcode hop
  have hmemIdx : (Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode (desc o).enc.digit, o) ∈ Table.index := by
    unfold Table.index Table.rowKeys
    exact List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨opcode, hop, rfl⟩, rfl⟩⟩
  have hfindOwn : Table.lookup (Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode (desc o).enc.digit) = some o := by
    unfold Table.lookup
    rw [find?_eq_some_of_nodup table_injective hmemIdx]
    rfl
  have hoo : (some o == some o) = true := List.all_eq_true.mp op_beq_self_rows o ho
  cases hm : (desc o).enc.modrm with
  | digit value =>
    have hlt : decide (value < 8) = true := by
      have h := List.all_eq_true.mp groupDigitBound_true o ho
      simp only [hm] at h
      exact h
    have hdig : (desc o).enc.digit = value := by simp only [EncDesc.digit, hm]
    have hmem8 : Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode 8 ∈ groupDigit8Keys := by
      unfold groupDigit8Keys
      refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
      simp only [hm]
      exact List.mem_map.mpr ⟨opcode, hop, rfl⟩
    have hnone8 : Table.lookup (Table.key (desc o).enc.lprefix (desc o).enc.rexW (desc o).enc.map opcode 8) = none := by
      unfold Table.lookup
      rw [find?_eq_none_of_not_mem (hdisj _ hmem8)]
      rfl
    rw [hdig] at hfindOwn
    have hnn : ((none : Option Op) == none) = true := rfl
    simp only [hlt, hnone8, hfindOwn, hnn, hoo, Bool.and_self]
  | none =>
    have hdig : (desc o).enc.digit = 8 := by simp only [EncDesc.digit, hm]
    rw [hdig] at hfindOwn
    simp only [hfindOwn, hoo]
  | reg =>
    have hdig : (desc o).enc.digit = 8 := by simp only [EncDesc.digit, hm]
    rw [hdig] at hfindOwn
    simp only [hfindOwn, hoo]

/-- Every row's slots match its encoding class. -/
theorem table_shaped : Op.rows.all Table.shaped = true := by decide +kernel

theorem Op.reachable_of_row {o : Op} (row : o ∈ Op.rows) : Table.reachable o = true :=
  List.all_eq_true.mp table_reachable o row

theorem Op.shaped_of_row {o : Op} (row : o ∈ Op.rows) : Table.shaped o = true :=
  List.all_eq_true.mp table_shaped o row

end IxCC.X86
