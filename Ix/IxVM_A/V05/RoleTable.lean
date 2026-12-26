import Ix.IxVM_A.V05.Hash
import IxCK.Kernel.Ixon.RoleTable
import IxCK.Kernel.Ixon.RoleTableInj
import IxCK.Kernel.Admission

/-! # Legacy v0.5 32-byte `RoleTable` wire codec and binding admission

Exact v0.5 (`IxVM_A`) 32-byte-address canonical decoding (`RoleTable.ofBytes`),
well-formedness (`RoleTable.wireWF`), round-trip / injectivity proofs, and
`admitBinding` (authenticating under 32-byte pure BLAKE3 `IxVM.V05.blake3`).

Reuses `Ix.Kernel.RoleTable`, `RoleTable.encode`, `RoleTable.toBytes`, and
`RoleTable.check` verbatim since those definitions are already address-width agnostic.
-/

namespace IxVM.V05

open Ix.Kernel (Role RoleTable Evidence)
open Ix.Kernel.Admission (Binding BindingError)

namespace RoleTable

/-- Legacy v0.5 evidence address width (32 bytes). -/
def Evidence.wide : Evidence Address → Bool
  | .defeq => true
  | .proof a => a.hash.size == 32

/-- Legacy v0.5 wire domain of a `RoleTable` (32-byte addresses). -/
def wireWF (t : RoleTable) : Bool :=
  decide (t.version < 256) && decide (t.bound.size < 256) && decide (t.evidence.size < 256) &&
  t.bound.toList.all (fun p => p.2.hash.size == 32) &&
  t.evidence.toList.all (fun p => decide (p.2.size < 256) && p.2.toList.all Evidence.wide) &&
  RoleTable.Ascending (t.bound.toList.map (·.1)) &&
  RoleTable.Ascending (t.evidence.toList.map (·.1))

/-- Legacy v0.5 32-byte address decoder for role-table binding sections. -/
def decAddr (bs : List UInt8) : Option (Address × List UInt8) :=
  if 32 ≤ bs.length then some (⟨⟨(bs.take 32).toArray⟩⟩, bs.drop 32) else none

def decBound : Nat → List UInt8 → Option (List (Role × Address) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, b :: bs => do
    let r ← Role.ofIdx? b.toNat
    let (a, bs) ← decAddr bs
    let (rest, bs) ← decBound n bs
    pure ((r, a) :: rest, bs)
  | _ + 1, [] => none

def decEvidence : List UInt8 → Option (Evidence Address × List UInt8)
  | 0 :: bs => some (.defeq, bs)
  | 1 :: bs => do
    let (a, bs) ← decAddr bs
    pure (.proof a, bs)
  | _ => none

def decEvidences : Nat → List UInt8 → Option (List (Evidence Address) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (e, bs) ← decEvidence bs
    let (rest, bs) ← decEvidences n bs
    pure (e :: rest, bs)

def decEntries : Nat → List UInt8 → Option (List (Role × Array (Evidence Address)) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, b :: k :: bs => do
    let r ← Role.ofIdx? b.toNat
    let (es, bs) ← decEvidences k.toNat bs
    let (rest, bs) ← decEntries n bs
    pure ((r, es.toArray) :: rest, bs)
  | _ + 1, _ => none

/-- Decode a legacy v0.5 32-byte binding section byte list. -/
def decode (bs : List UInt8) : Option RoleTable :=
  match bs with
  | 0xE8 :: 0x03 :: v :: n :: bs =>
    match decBound n.toNat bs with
    | some (bound, m :: bs') =>
      match decEntries m.toNat bs' with
      | some (evidence, []) =>
        let t : RoleTable := ⟨v.toNat, bound.toArray, evidence.toArray⟩
        if wireWF t then some t else none
      | _ => none
    | _ => none
  | _ => none

/-- Legacy v0.5 canonical 32-byte role-table decoder (`IxVM_A`). -/
def ofBytes (bs : ByteArray) : Option RoleTable := decode bs.data.toList

theorem decAddr_encAddr (a : Address) (h : a.hash.size = 32) (rest : List UInt8) :
    decAddr (RoleTable.encAddr a ++ rest) = some (a, rest) := by
  have hl : (RoleTable.encAddr a).length = 32 := by simpa [RoleTable.encAddr] using h
  unfold decAddr
  rw [ite_eq_left (by simp [hl])]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  cases a with
  | mk hash =>
    cases hash with
    | mk data => simp [RoleTable.encAddr]

theorem decAddr_inv {bs rest : List UInt8} {a : Address} (h : decAddr bs = some (a, rest)) :
    bs = RoleTable.encAddr a ++ rest ∧ a.hash.size = 32 := by
  unfold decAddr at h
  split at h
  · rename_i hl
    injection h with h
    injection h with ha hr
    subst ha hr
    exact ⟨(List.take_append_drop 32 bs).symm, by simp [ByteArray.size]; omega⟩
  · cases h

theorem decBound_enc (rest : List UInt8) :
    ∀ (l : List (Role × Address)), (∀ p ∈ l, p.2.hash.size = 32) →
      decBound l.length (l.flatMap RoleTable.encBound ++ rest) = some (l, rest)
  | [], _ => rfl
  | (r, a) :: l, h => by
    have ha : a.hash.size = 32 := h (r, a) (List.mem_cons_self ..)
    have ih := decBound_enc rest l (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, List.length_cons, RoleTable.encBound, List.cons_append,
      List.append_assoc]
    simp only [decBound, RoleTable.idx_toUInt8, Role.ofIdx?_idx, Option.bind_eq_bind,
      Option.bind_some, decAddr_encAddr a ha, ih, Option.pure_def]

theorem decBound_inv :
    ∀ {n : Nat} {bs rest : List UInt8} {l : List (Role × Address)},
      decBound n bs = some (l, rest) →
      bs = l.flatMap RoleTable.encBound ++ rest ∧ l.length = n ∧ ∀ p ∈ l, p.2.hash.size = 32
  | 0, bs, rest, l, h => by
    simp only [decBound, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, [], rest, l, h => by simp [decBound] at h
  | n + 1, b :: bs, rest, l, h => by
    simp only [decBound, Option.bind_eq_bind, Option.pure_def] at h
    cases hr : Role.ofIdx? b.toNat with
    | none => simp [hr] at h
    | some r =>
      cases ha : decAddr bs with
      | none => simp [hr, ha] at h
      | some p =>
        obtain ⟨a, bs'⟩ := p
        cases hd : decBound n bs' with
        | none => simp [hr, ha, hd] at h
        | some q =>
          obtain ⟨l', rest'⟩ := q
          simp only [hr, ha, hd, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hbs, hwide⟩ := decAddr_inv ha
          obtain ⟨hbs', hlen, hw'⟩ := decBound_inv hd
          refine ⟨?_, by simp [hlen], ?_⟩
          · have hb : r.idx.toUInt8 = b := by
              rw [Role.idx_ofIdx? hr, RoleTable.toNat_toUInt8]
            simp [RoleTable.encBound, hb, hbs, hbs']
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact hwide
            · exact hw' p hp

theorem decEvidence_enc (e : Evidence Address) (h : Evidence.wide e = true) (rest : List UInt8) :
    decEvidence (RoleTable.encEvidence e ++ rest) = some (e, rest) := by
  cases e with
  | defeq => rfl
  | proof a =>
    have ha : a.hash.size = 32 := by simpa [Evidence.wide] using h
    simp only [RoleTable.encEvidence, List.cons_append, decEvidence, Option.bind_eq_bind,
      decAddr_encAddr a ha, Option.bind_some, Option.pure_def]

theorem decEvidence_inv {bs rest : List UInt8} {e : Evidence Address}
    (h : decEvidence bs = some (e, rest)) :
    bs = RoleTable.encEvidence e ++ rest ∧ Evidence.wide e = true := by
  unfold decEvidence at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rename_i bs
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    cases ha : decAddr bs with
    | none => simp [ha] at h
    | some p =>
      obtain ⟨a, bs'⟩ := p
      simp only [ha, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hbs, hw⟩ := decAddr_inv ha
      exact ⟨by simp [RoleTable.encEvidence, hbs], by simp [Evidence.wide, hw]⟩
  · cases h

theorem decEvidences_enc (rest : List UInt8) :
    ∀ (l : List (Evidence Address)), (∀ e ∈ l, Evidence.wide e = true) →
      decEvidences l.length (l.flatMap RoleTable.encEvidence ++ rest) = some (l, rest)
  | [], _ => rfl
  | e :: l, h => by
    have he := h e (List.mem_cons_self ..)
    have ih := decEvidences_enc rest l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc, decEvidences,
      Option.bind_eq_bind, decEvidence_enc e he, Option.bind_some, ih, Option.pure_def]

theorem decEvidences_inv :
    ∀ {n : Nat} {bs rest : List UInt8} {l : List (Evidence Address)},
      decEvidences n bs = some (l, rest) →
      bs = l.flatMap RoleTable.encEvidence ++ rest ∧ l.length = n ∧
        ∀ e ∈ l, Evidence.wide e = true
  | 0, bs, rest, l, h => by
    simp only [decEvidences, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bs, rest, l, h => by
    simp only [decEvidences, Option.bind_eq_bind, Option.pure_def] at h
    cases he : decEvidence bs with
    | none => simp [he] at h
    | some p =>
      obtain ⟨e, bs'⟩ := p
      cases hd : decEvidences n bs' with
      | none => simp [he, hd] at h
      | some q =>
        obtain ⟨l', rest'⟩ := q
        simp only [he, hd, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, hw⟩ := decEvidence_inv he
        obtain ⟨hbs', hlen, hw'⟩ := decEvidences_inv hd
        refine ⟨by simp [hbs, hbs'], by simp [hlen], ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw
        · exact hw' x hx

def EntryOk (p : Role × Array (Evidence Address)) : Prop :=
  p.2.size < 256 ∧ ∀ e ∈ p.2.toList, Evidence.wide e = true

theorem decEntries_enc (rest : List UInt8) :
    ∀ (l : List (Role × Array (Evidence Address))), (∀ p ∈ l, EntryOk p) →
      decEntries l.length (l.flatMap RoleTable.encEntry ++ rest) = some (l, rest)
  | [], _ => rfl
  | (r, es) :: l, h => by
    obtain ⟨hsz, hw⟩ := h (r, es) (List.mem_cons_self ..)
    have ih := decEntries_enc rest l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hk : es.size.toUInt8.toNat = es.toList.length := by
      rw [RoleTable.toUInt8_toNat_of_lt hsz, Array.length_toList]
    simp only [List.flatMap_cons, List.length_cons, RoleTable.encEntry, List.cons_append,
      List.append_assoc]
    simp only [decEntries, RoleTable.idx_toUInt8, Role.ofIdx?_idx, Option.bind_eq_bind,
      Option.bind_some, hk, decEvidences_enc _ es.toList hw, ih, Option.pure_def,
      Array.toArray_toList]

theorem decEntries_inv :
    ∀ {n : Nat} {bs rest : List UInt8} {l : List (Role × Array (Evidence Address))},
      decEntries n bs = some (l, rest) →
      bs = l.flatMap RoleTable.encEntry ++ rest ∧ l.length = n ∧ ∀ p ∈ l, EntryOk p
  | 0, bs, rest, l, h => by
    simp only [decEntries, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, [], rest, l, h => by simp [decEntries] at h
  | n + 1, [_], rest, l, h => by simp [decEntries] at h
  | n + 1, b :: k :: bs, rest, l, h => by
    simp only [decEntries, Option.bind_eq_bind, Option.pure_def] at h
    cases hr : Role.ofIdx? b.toNat with
    | none => simp [hr] at h
    | some r =>
      cases he : decEvidences k.toNat bs with
      | none => simp [hr, he] at h
      | some p =>
        obtain ⟨es, bs'⟩ := p
        cases hd : decEntries n bs' with
        | none => simp [hr, he, hd] at h
        | some q =>
          obtain ⟨l', rest'⟩ := q
          simp only [hr, he, hd, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hbs, hlen, hw⟩ := decEvidences_inv he
          obtain ⟨hbs', hlen', hw'⟩ := decEntries_inv hd
          have hb : r.idx.toUInt8 = b := by rw [Role.idx_ofIdx? hr, RoleTable.toNat_toUInt8]
          have hk : UInt8.ofNat es.length = k := by
            rw [hlen]; exact RoleTable.toNat_toUInt8 k
          refine ⟨?_, by simp [hlen'], ?_⟩
          · simp [RoleTable.encEntry, hb, hk, hbs, hbs']
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · refine ⟨?_, by simpa using hw⟩
              rw [List.size_toArray, hlen]
              exact UInt8.toNat_lt k
            · exact hw' x hx

theorem wireWF_iff (t : RoleTable) :
    wireWF t = true ↔
      t.version < 256 ∧ t.bound.size < 256 ∧ t.evidence.size < 256 ∧
      (∀ p ∈ t.bound.toList, p.2.hash.size = 32) ∧ (∀ p ∈ t.evidence.toList, EntryOk p) ∧
      RoleTable.Ascending (t.bound.toList.map (·.1)) = true ∧
      RoleTable.Ascending (t.evidence.toList.map (·.1)) = true := by
  simp only [wireWF, EntryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, and_assoc]

theorem decode_eq_some_iff (bs : List UInt8) (t : RoleTable) :
    decode bs = some t ↔ wireWF t = true ∧ t.encode = bs := by
  constructor
  · intro h
    unfold decode at h
    split at h
    next v n bs =>
      split at h
      next bound m bs' hb =>
        split at h
        next evidence he =>
          by_cases hwf : wireWF ⟨v.toNat, bound.toArray, evidence.toArray⟩ = true
          · simp only [hwf, ↓reduceIte, Option.some.injEq] at h
            subst h
            obtain ⟨hbs, hnb, _⟩ := decBound_inv hb
            obtain ⟨hbs', hne, _⟩ := decEntries_inv he
            simp only [List.append_nil] at hbs'
            refine ⟨hwf, ?_⟩
            unfold RoleTable.encode
            simp only [List.size_toArray, hnb, hne, RoleTable.toNat_toUInt8, hbs, hbs']
          · simp [hwf] at h
        next => cases h
      next => cases h
    next => cases h
  · rintro ⟨hwf, rfl⟩
    obtain ⟨hver, hnb, hne, hb, he, _, _⟩ := (wireWF_iff t).mp hwf
    have hnb' : t.bound.size.toUInt8.toNat = t.bound.toList.length := by
      rw [RoleTable.toUInt8_toNat_of_lt hnb, Array.length_toList]
    have hne' : t.evidence.size.toUInt8.toNat = t.evidence.toList.length := by
      rw [RoleTable.toUInt8_toNat_of_lt hne, Array.length_toList]
    have hde := decEntries_enc [] t.evidence.toList he
    simp only [List.append_nil] at hde
    unfold decode RoleTable.encode
    simp only [hnb', decBound_enc _ t.bound.toList hb, hne', hde,
      RoleTable.toUInt8_toNat_of_lt hver, Array.toArray_toList, hwf, ↓reduceIte]

/-- Legacy v0.5 round-trip: every 32-byte `wireWF` table encodes and decodes back to itself. -/
theorem ofBytes_toBytes (t : RoleTable) (h : wireWF t = true) :
    ofBytes t.toBytes = some t :=
  (decode_eq_some_iff t.encode t).mpr ⟨h, rfl⟩

/-- Legacy v0.5 canonicality: `ofBytes` succeeds iff `t` is 32-byte `wireWF` and `bs = t.toBytes`. -/
theorem ofBytes_eq_some_iff (bs : ByteArray) (t : RoleTable) :
    ofBytes bs = some t ↔ wireWF t = true ∧ t.toBytes = bs := by
  unfold ofBytes
  rw [decode_eq_some_iff]
  constructor
  · rintro ⟨hwf, henc⟩
    refine ⟨hwf, ?_⟩
    cases bs with
    | mk data =>
      exact congrArg ByteArray.mk (Array.ext' (by simpa [RoleTable.toBytes] using henc))
  · rintro ⟨hwf, hbytes⟩
    refine ⟨hwf, ?_⟩
    have := congrArg (fun b : ByteArray => b.data.toList) hbytes
    simpa [RoleTable.toBytes] using this

end RoleTable

/-- Legacy v0.5 role-table admission: authenticates `b.bytes` under 32-byte BLAKE3
(`IxVM.V05.blake3`), decodes canonically via 32-byte `IxVM.V05.RoleTable.ofBytes`,
and checks well-formedness via `Ix.Kernel.RoleTable.check`. -/
def admitBinding (b : Binding) : Except BindingError RoleTable := do
  unless decide (blake3 b.bytes = b.address) do throw (.mismatch b.address)
  let some t := IxVM.V05.RoleTable.ofBytes b.bytes | throw .decode
  t.check.mapError .malformed
  pure t

/-- Predicate characterizing successful legacy v0.5 role-table admission. -/
structure BindingAdmitted (b : Binding) (t : RoleTable) : Prop where
  authentic : blake3 b.bytes = b.address
  canonical : IxVM.V05.RoleTable.wireWF t = true ∧ t.toBytes = b.bytes
  wellFormed : t.check = .ok ()

theorem admitBinding_ok_iff (b : Binding) (t : RoleTable) :
    admitBinding b = .ok t ↔ BindingAdmitted b t := by
  unfold admitBinding
  by_cases ha : blake3 b.bytes = b.address
  · simp only [ha, decide_true, ↓reduceIte, bind, Except.bind]
    cases hd : IxVM.V05.RoleTable.ofBytes b.bytes with
    | none =>
      simp only [throw, throwThe, MonadExceptOf.throw]
      constructor
      · intro h; cases h
      · intro hadm
        have hof := (IxVM.V05.RoleTable.ofBytes_eq_some_iff b.bytes t).mpr hadm.canonical
        rw [hd] at hof
        cases hof
    | some t' =>
      obtain ⟨hwf, hcan⟩ := (IxVM.V05.RoleTable.ofBytes_eq_some_iff b.bytes t').mp hd
      cases hc : t'.check with
      | error e =>
        simp only [hc, Except.mapError]
        constructor
        · intro h; cases h
        · intro hadm
          have hof := (IxVM.V05.RoleTable.ofBytes_eq_some_iff b.bytes t).mpr hadm.canonical
          rw [hd] at hof
          obtain rfl : t' = t := Option.some.inj hof
          rw [hadm.wellFormed] at hc
          cases hc
      | ok u =>
        cases u
        simp only [hc, Except.mapError, pure, Except.pure, Except.ok.injEq]
        constructor
        · intro heq
          subst heq
          exact ⟨ha, ⟨hwf, hcan⟩, hc⟩
        · intro hadm
          have hof := (IxVM.V05.RoleTable.ofBytes_eq_some_iff b.bytes t).mpr hadm.canonical
          rw [hd] at hof
          exact Option.some.inj hof
  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind]
    constructor
    · intro h; cases h
    · intro hadm; exact absurd hadm.authentic ha

theorem roles_nodup_of_admitBinding {b : Binding} {t : RoleTable}
    (h : admitBinding b = .ok t) :
    (t.bound.toList.map (·.1)).Nodup :=
  (RoleTable.check_nodup ((admitBinding_ok_iff b t).mp h).wellFormed).1

/-- Legacy v0.5 key naming an address under a 32-byte binding `b`. -/
def AddressKey (b : Binding) (a : Address) (k : Ix.Kernel.Key .anon) : Prop :=
  k = .id a ∨ ∃ t r, IxVM.V05.RoleTable.ofBytes b.bytes = some t ∧ t.addressOf? r = some a ∧
    k = .role r

end IxVM.V05
