import IxCC.Shape.Src.Check
import IxCC.Exe.Bytes.Exe

/-! # Shape decision for standard-input `ByteArray` roots (`IxCC.Shape.Src.ByteCheck`)

Extends `IxCC.SrcShape` (`Shape/Src/Check.lean`) with a decidable data-entry
check `byteArrayEntryOk` for the `ByteArray → Array → List → UInt8` tower:

* `byteArrayEntryOk_sound`: every canonical byte-array value
  `Recheck.srcByteArray? p ids pArr pList bs` satisfies `ValOk p cert.sig vBa (.data dBa)`.
* `byteRun_ok_of_cert`: composes `SrcShape.run_ok_vals` with `byteArrayEntryOk_sound`,
  proving `ResOk p cert.sig ρ (Src.run p k root [vBa])` for every `bs : List UInt8`.
* `byteNotGoesWrong_of_cert_nat`, `byteNotGoesWrong_of_cert_enum`: discharges
  `¬ Exe.Bytes.ByteGoesWrong a ids pArr pList bs` for all `bs : List UInt8`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Obs Lang)
open IxCC.Shape (Shape arrows)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-- Check that `cert`'s data table contains the `ByteArray → Array → List → UInt8`
entries at indices `(dBa, dArr, dList)`, matching `ids : Exe.ByteArrayIds` and
accepting either `.word .w8` or `.data dU8` as the `List` element shape. -/
def byteArrayEntryOk (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (dBa dArr dList : Nat) : Bool :=
  match cert.words.lookup .w8, cert.datas[dBa]?, cert.datas[dArr]?, cert.datas[dList]? with
  | some (dU8, _, _), some DBa, some DArr, some DList =>
    let elemOk :=
      decide (DList.ctors = [(ids.listNil, []), (ids.listCons, [.word .w8, .data dList])]) ||
      decide (DList.ctors = [(ids.listNil, []), (ids.listCons, [.data dU8, .data dList])])
    elemOk &&
    decide (DList.params.length = 1) && decide (DList.ls = [0]) &&
    decide (DArr.ctors = [(ids.arrMk, [.data dList])]) &&
    decide (DArr.params.length = 1) && decide (DArr.ls = [0]) &&
    decide (DBa.ctors = [(ids.baMk, [.data dArr])]) &&
    decide (DBa.params.length = 0) && decide (DBa.ls = []) &&
    (p.wordCtor? .w8).isSome && p.known.bitVecOfFin.isSome && p.known.finMk.isSome
  | _, _, _, _ => false

/-- Check whether `cert` witnesses a `ByteArray → ρ` root shape for `root` via
some data-entry triple `(dBa, dArr, dList)`. -/
def byteRootShapeOk (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa dArr dList : Nat) (ρ : Shape) : Bool :=
  byteArrayEntryOk p cert ids dBa dArr dList &&
  decide ((root, ([] : Levels), arrows [.data dBa] ρ) ∈ cert.insts)

private theorem wordValOk_of_cert {p : Program} {cert : Cert}
    (hc : certOk p cert = true) {dU8 dB dF : Nat}
    (hl : cert.words.lookup .w8 = some (dU8, dB, dF)) (b : UInt8) :
    ∃ vb, p.mkWord? .w8 b.toNat = some vb ∧
      ValOk p cert.sig vb (.data dU8) ∧ ValOk p cert.sig vb (.word .w8) := by
  have hwd : cert.words.all (wordEntryOk p cert) = true := by
    unfold certOk at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.2
  have hw : cert.sig.words .w8 = some dU8 := by simp [Cert.sig, hl]
  have hlt : b.toNat < Width.w8.size := by
    have := b.toNat_lt
    simpa [Width.size, Width.bits] using this
  obtain ⟨vb, hmk, has, hvd⟩ :=
    wordEntryOk_sound (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) b.toNat hlt
  exact ⟨vb, hmk, hvd, .word has hw hvd⟩

private theorem srcByteList?_valOk {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dU8 dB dF dList : Nat} {DList : DataDecl}
    (hc : certOk p cert = true)
    (hl : cert.words.lookup .w8 = some (dU8, dB, dF))
    (hDL : cert.datas[dList]? = some DList)
    (hct : DList.ctors = [(ids.listNil, []), (ids.listCons, [.word .w8, .data dList])] ∨
           DList.ctors = [(ids.listNil, []), (ids.listCons, [.data dU8, .data dList])])
    (hpL : DList.params.length = 1) (hlsL : DList.ls = [0]) (pList : Slot) :
    ∀ bs : List UInt8,
      ∃ vl, Recheck.srcByteList? p ids pList bs = some vl ∧ ValOk p cert.sig vl (.data dList)
  | [] => by
    refine ⟨.con ids.listNil [0] [pList] [], rfl, ?_⟩
    rcases hct with h1 | h2
    · exact .data (j := 0) hDL (by simp [h1]) (by simp [hpL]) .nil hlsL.symm
    · exact .data (j := 0) hDL (by simp [h2]) (by simp [hpL]) .nil hlsL.symm
  | b :: bs => by
    obtain ⟨vb, hmk, hvd, hvw⟩ := wordValOk_of_cert hc hl b
    obtain ⟨vt, hvt, hvtl⟩ := srcByteList?_valOk hc hl hDL hct hpL hlsL pList bs
    refine ⟨.con ids.listCons [0] [pList] [vb, vt], by simp [Recheck.srcByteList?, hmk, hvt], ?_⟩
    rcases hct with h1 | h2
    · exact .data (j := 1) hDL (by simp [h1]) (by simp [hpL]) (.cons hvw (.cons hvtl .nil)) hlsL.symm
    · exact .data (j := 1) hDL (by simp [h2]) (by simp [hpL]) (.cons hvd (.cons hvtl .nil)) hlsL.symm

/-- **Soundness of `byteArrayEntryOk`**: every canonical byte-array value
`Recheck.srcByteArray? p ids pArr pList bs` exists and has shape `.data dBa`. -/
theorem byteArrayEntryOk_sound {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dBa dArr dList : Nat} (hc : certOk p cert = true)
    (hba : byteArrayEntryOk p cert ids dBa dArr dList = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ∃ vBa, Recheck.srcByteArray? p ids pArr pList bs = some vBa ∧
      ValOk p cert.sig vBa (.data dBa) := by
  unfold byteArrayEntryOk at hba
  cases hl : cert.words.lookup .w8 with
  | none => simp [hl] at hba
  | some w =>
    obtain ⟨dU8, dB, dF⟩ := w
    cases hDBa : cert.datas[dBa]? with
    | none => simp [hl, hDBa] at hba
    | some DBa =>
      cases hDArr : cert.datas[dArr]? with
      | none => simp [hl, hDBa, hDArr] at hba
      | some DArr =>
        cases hDList : cert.datas[dList]? with
        | none => simp [hl, hDBa, hDArr, hDList] at hba
        | some DList =>
          simp only [hl, hDBa, hDArr, hDList, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hba
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hctL, hpL⟩, hlsL⟩, hctA⟩, hpA⟩, hlsA⟩, hctB⟩, hpB⟩, hlsB⟩, -⟩, -⟩, -⟩ := hba
          obtain ⟨vl, hvl, hvL⟩ := srcByteList?_valOk hc hl hDList hctL hpL hlsL pList bs
          refine ⟨.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]],
            by simp [Recheck.srcByteArray?, hvl], ?_⟩
          have hvA : ValOk p cert.sig (.con ids.arrMk [0] [pArr] [vl]) (.data dArr) :=
            .data (j := 0) hDArr (by simp [hctA]) (by simp [hpA]) (.cons hvL .nil) hlsA.symm
          exact .data (j := 0) hDBa (by simp [hctB]) (by simp [hpB]) (.cons hvA .nil) hlsB.symm

/-- **Shaped execution for a `ByteArray → ρ` root**: on every canonical byte
array value, `Src.run` either times out or returns a value of shape `ρ`. -/
theorem byteRun_ok_of_cert {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {root : CId} {dBa dArr dList : Nat} {ρ : Shape}
    (hc : certOk p cert = true)
    (hbr : byteRootShapeOk p cert ids root dBa dArr dList ρ = true)
    (pArr pList : Slot) (bs : List UInt8) {vBa : Value}
    (hv : Recheck.srcByteArray? p ids pArr pList bs = some vBa) (k : Nat) :
    ResOk p cert.sig ρ (Src.run p k root [vBa]) := by
  unfold byteRootShapeOk at hbr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
  obtain ⟨hba, hinst⟩ := hbr
  obtain ⟨vBa', hv', hok⟩ := byteArrayEntryOk_sound hc hba pArr pList bs
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  exact run_ok_vals (sigOk_of_cert hc) [vBa] [.data dBa] (.cons hok .nil) hinst k

/-- Generic `¬ ByteGoesWrong` discharge for a shaped `ByteArray → ρ` root whose
view accepts every value of shape `ρ`. -/
theorem byteNotGoesWrong_of_cert {a : Recheck.Artifact} {cert : Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root : CId} {dBa dArr dList : Nat} {ρ : Shape}
    (hc : certOk a.src cert = true)
    (hroot0 : a.src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOk a.src cert ids root dBa dArr dList ρ = true)
    (hview : ∀ v, ValOk a.src cert.sig v ρ → a.front.view 0 (Recheck.srcObs a v) ≠ none)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteGoesWrong a ids pArr pList bs := by
  rintro ⟨root', vBa, k, hsrc0, hvBa, hgw⟩
  rw [hroot0, Option.map_some, Option.some.injEq] at hsrc0
  subst hsrc0
  have hok := byteRun_ok_of_cert hc hbr pArr pList bs hvBa k
  rcases hok with hto | ⟨v, hr, hvv⟩
  · rw [hto] at hgw; simp [Result.bind, Result.GoesWrong] at hgw
  · rw [hr, Result.bind_ok] at hgw
    have hne := hview v hvv
    unfold Sem.viewResult at hgw
    cases hv0 : a.front.view 0 (Recheck.srcObs a v) with
    | none => exact hne hv0
    | some o => rw [hv0] at hgw; simp [Result.GoesWrong] at hgw

/-- **`¬ ByteGoesWrong` for a `ByteArray → Nat` root.** -/
theorem byteNotGoesWrong_of_cert_nat {a : Recheck.Artifact} {cert : Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root : CId} {dBa dArr dList : Nat}
    (hc : certOk a.src cert = true)
    (hroot0 : a.src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOk a.src cert ids root dBa dArr dList .nat = true)
    (hty : a.front.tys 0 = none ∨ a.front.tys 0 = some ({}, .nat))
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteGoesWrong a ids pArr pList bs :=
  byteNotGoesWrong_of_cert hc hroot0 hbr
    (fun v hv => view_nat_ok (f := a.front) (r := 0) hty v hv) pArr pList bs

/-- **`¬ ByteGoesWrong` for a `ByteArray → Enum B` root.** -/
theorem byteNotGoesWrong_of_cert_enum {a : Recheck.Artifact} {cert : Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root B : CId} {cs : List CId} {dBa dArr dList : Nat}
    (hc : certOk a.src cert = true)
    (hroot0 : a.src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOk a.src cert ids root dBa dArr dList (.enum B) = true)
    (hB : lookupEnum cert.enums B = some cs)
    (hcs : ∀ c', c' ∈ cs → (Lam.Erase.Input.ofProgram a.src a.checked).lvls c' = 0 ∧
      a.front.view 0 (Recheck.srcObs a (.con c' [] [] [])) ≠ none)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteGoesWrong a ids pArr pList bs :=
  byteNotGoesWrong_of_cert hc hroot0 hbr
    (fun v hv => view_enum_ok (f := a.front) (r := 0) (sig := cert.sig) hB hcs v hv) pArr pList bs

end IxCC.SrcShape
