import IxCC.Recheck.Proof.ByteBack
import IxCC.Anf.Proof.FirstOrderInput
import IxCC.Lam.Erase.Proof.Word
import IxCC.Exe

/-! # Source-to-x86-64 refinement for standard-input roots (`--stdin`)

Connects `Src.run` on the canonical `ByteArray` source value (`srcByteArray?`)
all the way through:

1. `Lam.Erase.erase_correct` (using `Lam.Erase.Proof.VR.unbox0`, `vr_mkWord`,
   `VR.con` under `Exe.byteListLayoutOk`),
2. `Anf.Pipeline.Proof.run_refines_fo` and `closures_refines_fo` (general
   first-order value refinement through P1–P9),
3. `Fir.Proof.run_sim` (`anfByteList` → `Rt.Proof.firByteList`),
4. `Rt.viewOf` (`a.front.view 0`),
5. `Recheck.callBytes_sim_fir` (`Fir` → `Own` → `Cfg` → `Lir` + `layList` →
   x86-64 `X86.Exe.Bytes.callBytes`).

Main theorems:
- `Recheck.sound_bytes_at`: end-to-end `Src` → `X86.Exe.Bytes.callBytes`
  behavioural refinement for `Recheck.runBytes`.
- `Recheck.sound_withContracts_bytes_at`: the `.zeroRc` corollary for
  `Recheck.runWithContractsBytes`.
-/

set_option autoImplicit false

namespace IxCC.Sem

/-- Generalised compiler input: either a `Nat` argument or a `ByteArray`
given by its raw bytes. -/
inductive In where
  | nat (n : Nat)
  | bytes (bs : List UInt8)
  deriving DecidableEq, Repr

end IxCC.Sem

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim Obs behaviour)
open IxCC.X86 (Driver)
open IxCC.X86.Exe.Bytes (callBytes)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Rt.Proof (CtorOk firByteList)

/-! ## Canonical byte-list / `ByteArray` values across IR levels -/

/-- Canonical `Src.Value` for a `List UInt8` at type-parameter slot `pα`. -/
def srcByteList? (p : Src.Program) (ids : Exe.ByteArrayIds) (pα : Src.Slot) :
    List UInt8 → Option Src.Value
  | [] => some (.con ids.listNil [0] [pα] [])
  | b :: bs => do
    let vb ← p.mkWord? .w8 b.toNat
    let vt ← srcByteList? p ids pα bs
    pure (.con ids.listCons [0] [pα] [vb, vt])

/-- Canonical `Src.Value` for `ByteArray.mk (Array.mk (srcByteList? bs))`. -/
def srcByteArray? (p : Src.Program) (ids : Exe.ByteArrayIds) (pArr pList : Src.Slot)
    (bs : List UInt8) : Option Src.Value := do
  let vl ← srcByteList? p ids pList bs
  pure (.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]])

/-- Canonical `Lam.Val` for a `List UInt8` after unboxing `ByteArray`, `Array`, and `UInt8`. -/
def lamByteList (ids : Exe.ByteArrayIds) : List UInt8 → Lam.Val
  | [] => .con (.src ids.listNil) []
  | b :: bs => .con (.src ids.listCons) [.lit (.nat b.toNat), lamByteList ids bs]

/-- Canonical `Anf.Val` for a `List UInt8`. -/
def anfByteList (ids : Exe.ByteArrayIds) : List UInt8 → Anf.Val
  | [] => .con (.src ids.listNil) []
  | b :: bs => .con (.src ids.listCons) [.lit (.nat b.toNat), anfByteList ids bs]

theorem isFirstOrderVal_anfByteList (ids : Exe.ByteArrayIds) :
    ∀ bs, Anf.isFirstOrderVal (anfByteList ids bs) = true
  | [] => by simp [anfByteList, Anf.isFirstOrderVal_con_src]
  | b :: bs => by
    simp only [anfByteList, Anf.isFirstOrderVal_con_src, List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl)
    · simp [Anf.isFirstOrderVal]
    · exact isFirstOrderVal_anfByteList ids bs

theorem lamOfFO_anfByteList (ids : Exe.ByteArrayIds) :
    ∀ bs, Anf.lamOfFO (anfByteList ids bs) = lamByteList ids bs
  | [] => by simp [anfByteList, lamByteList, Anf.lamOfFO_con]
  | b :: bs => by
    simp only [anfByteList, lamByteList, Anf.lamOfFO_con, List.map_cons, List.map_nil]
    rw [lamOfFO_anfByteList ids bs]
    simp [Anf.lamOfFO]

/-! ## Unpacking `Exe.byteListLayoutOk` and `Exe.rootByteArrayIds?` -/

private structure ByteLayoutSpec (a : Artifact) (ids : Exe.ByteArrayIds) where
  w8 : Lam.Erase.Proof.WordUnboxAt (Lam.Erase.Input.ofProgram a.src a.checked) .w8
  baUnbox : Lam.Erase.Proof.UnboxesAt0 (Lam.Erase.Input.ofProgram a.src a.checked) ids.baMk 1
  arrUnbox : Lam.Erase.Proof.UnboxesAt0 (Lam.Erase.Input.ofProgram a.src a.checked) ids.arrMk 1
  listBoxed : (Lam.Erase.Input.ofProgram a.src a.checked).unbox? ids.listInd [] = none
  nilAlias : (Lam.Erase.Input.ofProgram a.src a.checked).alias ids.listNil = ids.listNil
  consAlias : (Lam.Erase.Input.ofProgram a.src a.checked).alias ids.listCons = ids.listCons
  consKept0 : (Lam.Erase.Input.ofProgram a.src a.checked).kept ids.listCons [] 0 = true
  consKept1 : (Lam.Erase.Input.ofProgram a.src a.checked).kept ids.listCons [] 1 = true
  nilNotArrMk : (Lam.Erase.Input.ofProgram a.src a.checked).known.arrayMk ≠ some ids.listNil
  consNotArrMk : (Lam.Erase.Input.ofProgram a.src a.checked).known.arrayMk ≠ some ids.listCons
  nilDecl : ∃ sf lv cidx np ty,
    a.src.decl? ids.listNil = some (.ctor sf lv ids.listInd cidx np 0 ty)
  consDecl : ∃ sf lv cidx np ty,
    a.src.decl? ids.listCons = some (.ctor sf lv ids.listInd cidx np 2 ty)
  nilInfo : Fir.CtorInfo
  consInfo : Fir.CtorInfo
  nilOfKey : Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listNil) = some nilInfo
  consOfKey : Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listCons) = some consInfo
  nilOk : CtorOk (Rt.Lower.tables a.cfg) nilInfo
  nilTag : nilInfo.tag = 0
  nilArity : nilInfo.arity = 0
  nilFl : nilInfo.fieldless = true
  consOk : CtorOk (Rt.Lower.tables a.cfg) consInfo
  consTag : consInfo.tag = 1
  consArity : consInfo.arity = 2
  consFl : consInfo.fieldless = false

private def byteListLayoutOk_spec {a : Artifact} {ids : Exe.ByteArrayIds}
    (h : Exe.byteListLayoutOk a ids = true) : ByteLayoutSpec a ids := by
  unfold Exe.byteListLayoutOk at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw8, hba⟩, harr⟩, hlb⟩, hna⟩, hca⟩, hck0⟩, hck1⟩, hnaArr⟩, hcaArr⟩, hmatch⟩ := h
  cases hdn : a.src.decl? ids.listNil with
  | none => simp [hdn] at hmatch
  | some dn =>
    cases dn with
    | ctor sfN lvN indN cidxN npN nfN tyN =>
      cases nfN with
      | succ _ => simp [hdn] at hmatch
      | zero =>
        cases hdc : a.src.decl? ids.listCons with
        | none => simp [hdn, hdc] at hmatch
        | some dc =>
          cases dc with
          | ctor sfC lvC indC cidxC npC nfC tyC =>
            match nfC with
            | 0 | 1 | _ + 3 => simp [hdn, hdc] at hmatch
            | 2 =>
              simp only [hdn, hdc, Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨hindN, hindC⟩, hctors⟩ := hmatch
              subst hindN; subst hindC
              cases hkn : Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listNil) with
              | none => simp [hkn] at hctors
              | some nilInfo =>
                cases hkc : Fir.CtorInfo.ofKey a.cfg.ctors (.src ids.listCons) with
                | none => simp [hkn, hkc] at hctors
                | some consInfo =>
                  simp only [hkn, hkc, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hctors
                  obtain ⟨⟨⟨⟨⟨⟨⟨hnTag, hnAr⟩, hnFl⟩, hnNat⟩, hcTag⟩, hcAr⟩, hcFl⟩, hcNat⟩ := hctors
                  have hnKey : nilInfo.key = .src ids.listNil := Fir.Proof.ofKey_key hkn
                  have hcKey : consInfo.key = .src ids.listCons := Fir.Proof.ofKey_key hkc
                  exact
                    { w8 := Lam.Erase.Proof.wordUnboxAt_of_B hw8
                      baUnbox := Lam.Erase.Proof.unboxesAt0_of_B hba
                      arrUnbox := Lam.Erase.Proof.unboxesAt0_of_B harr
                      listBoxed := hlb
                      nilAlias := hna
                      consAlias := hca
                      consKept0 := hck0
                      consKept1 := hck1
                      nilNotArrMk := hnaArr
                      consNotArrMk := hcaArr
                      nilDecl := ⟨sfN, lvN, cidxN, npN, tyN, hdn⟩
                      consDecl := ⟨sfC, lvC, cidxC, npC, tyC, hdc⟩
                      nilInfo := nilInfo
                      consInfo := consInfo
                      nilOfKey := hkn
                      consOfKey := hkc
                      nilOk :=
                        { table := by rw [hnKey]; exact hkn
                          notNat := by rw [hnKey]; exact hnNat
                          tag := by rw [hnTag]; decide }
                      nilTag := hnTag
                      nilArity := hnAr
                      nilFl := hnFl
                      consOk :=
                        { table := by rw [hcKey]; exact hkc
                          notNat := by rw [hcKey]; exact hcNat
                          tag := by rw [hcTag]; decide }
                      consTag := hcTag
                      consArity := hcAr
                      consFl := hcFl }
          | _ => simp [hdn, hdc] at hmatch
    | _ => simp [hdn] at hmatch

theorem rootByteArrayIds?_spec {src : Src.Program} {r : Root} {ids : Exe.ByteArrayIds}
    (h : Exe.rootByteArrayIds? src r = some ids) :
    r.params = 1 ∧ declaredParams src r.const = some 1 := by
  unfold Exe.rootByteArrayIds? at h
  split at h
  · rename_i hp
    have hp1 : r.params = 1 := by simpa using hp
    cases hd : src.decl? r.const with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      · cases hpis : d.type.pis.1 with
        | nil => simp [hpis] at h
        | cons x xs =>
          cases xs with
          | nil => exact ⟨hp1, by simp [declaredParams, hd, hpis]⟩
          | cons _ _ => simp [hpis] at h
      · cases h
  · cases h

/-! ## `Src` → `Lam` erasure relation on `srcByteArray?` -/

private theorem mkWord?_some_of_wordUnboxAt {p : Src.Program} {ch : Src.Relevance.Checked}
    (hw8 : Lam.Erase.Proof.WordUnboxAt (Lam.Erase.Input.ofProgram p ch) .w8) (n : Nat) :
    ∃ v, p.mkWord? .w8 n = some v := by
  obtain ⟨⟨c1, h1, -⟩, ⟨c2, h2, -⟩, ⟨c3, h3, -⟩⟩ := hw8
  simp only [Src.Program.mkWord?, Src.Program.wordCtor?, Lam.Erase.Input.ofProgram] at *
  rw [h1, h2, h3]
  exact ⟨_, rfl⟩

private theorem srcByteList?_vr {p : Src.Program} {ch : Src.Relevance.Checked}
    {ids : Exe.ByteArrayIds} {G : Key.GKey → Lam.GlobalId → Prop}
    (hw8 : Lam.Erase.Proof.WordUnboxAt (Lam.Erase.Input.ofProgram p ch) .w8)
    (hlb : (Lam.Erase.Input.ofProgram p ch).unbox? ids.listInd [] = none)
    (hna : (Lam.Erase.Input.ofProgram p ch).alias ids.listNil = ids.listNil)
    (hca : (Lam.Erase.Input.ofProgram p ch).alias ids.listCons = ids.listCons)
    (hck0 : (Lam.Erase.Input.ofProgram p ch).kept ids.listCons [] 0 = true)
    (hck1 : (Lam.Erase.Input.ofProgram p ch).kept ids.listCons [] 1 = true)
    (hnaArr : (Lam.Erase.Input.ofProgram p ch).known.arrayMk ≠ some ids.listNil)
    (hcaArr : (Lam.Erase.Input.ofProgram p ch).known.arrayMk ≠ some ids.listCons)
    (hnd : ∃ sf lv cidx np ty, p.decl? ids.listNil = some (.ctor sf lv ids.listInd cidx np 0 ty))
    (hcd : ∃ sf lv cidx np ty, p.decl? ids.listCons = some (.ctor sf lv ids.listInd cidx np 2 ty))
    (pα : Src.Slot) :
    ∀ bs : List UInt8, ∃ vl, srcByteList? p ids pα bs = some vl ∧
      Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G vl (lamByteList ids bs)
  | [] => by
    obtain ⟨sf, lv, cidx, np, ty, hd⟩ := hnd
    refine ⟨.con ids.listNil [0] [pα] [], rfl, ?_⟩
    have hkey : (Lam.Erase.Input.ofProgram p ch).ctorKey ids.listNil = .src ids.listNil := by
      simp [Lam.Erase.Input.ctorKey, hna]
    rw [lamByteList, ← hkey]
    exact .con (I := Lam.Erase.Input.ofProgram p ch) hd rfl hlb (fun _ => hnaArr) .nil
  | b :: bs => by
    obtain ⟨vb, hvb⟩ := mkWord?_some_of_wordUnboxAt hw8 b.toNat
    obtain ⟨vt, hvt, hvrT⟩ := srcByteList?_vr hw8 hlb hna hca hck0 hck1 hnaArr hcaArr hnd hcd pα bs
    obtain ⟨sf, lv, cidx, np, ty, hd⟩ := hcd
    refine ⟨.con ids.listCons [0] [pα] [vb, vt], by simp [srcByteList?, hvb, hvt], ?_⟩
    have hvrB := Lam.Erase.Proof.vr_mkWord (I := Lam.Erase.Input.ofProgram p ch) (G := G) rfl hw8 hvb
    have hkey : (Lam.Erase.Input.ofProgram p ch).ctorKey ids.listCons = .src ids.listCons := by
      simp [Lam.Erase.Input.ctorKey, hca]
    rw [lamByteList, ← hkey]
    exact .con (I := Lam.Erase.Input.ofProgram p ch) hd rfl hlb (fun _ => hcaArr)
      (.kept hck0 hvrB (.kept hck1 hvrT .nil))

/-- Under `byteListLayoutOk`, `srcByteArray?` always succeeds and relates to
`lamByteList` under `Lam.Erase.Proof.VR` for ANY parameter slots `pArr`, `pList`. -/
theorem srcByteArray?_vr {a : Artifact} {ids : Exe.ByteArrayIds}
    {G : Key.GKey → Lam.GlobalId → Prop}
    (hlay : Exe.byteListLayoutOk a ids = true) (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ vBa, srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G vBa (lamByteList ids bs) := by
  have S := byteListLayoutOk_spec hlay
  obtain ⟨vl, hvl, hvrL⟩ :=
    srcByteList?_vr (G := G) S.w8 S.listBoxed S.nilAlias S.consAlias S.consKept0 S.consKept1
      S.nilNotArrMk S.consNotArrMk S.nilDecl S.consDecl pList bs
  refine ⟨.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]], by simp [srcByteArray?, hvl], ?_⟩
  exact Lam.Erase.Proof.VR.unbox0 S.baUnbox rfl (by simp)
    (Lam.Erase.Proof.VR.unbox0 S.arrUnbox rfl (by simp) hvrL)

/-! ## `Anf` → `Fir` relation on `anfByteList` -/

private theorem firVR_anfByteList {A : Anf.Program} {ids : Exe.ByteArrayIds}
    {nilInfo consInfo : Fir.CtorInfo}
    (hn : Fir.CtorInfo.ofKey A.ctors (.src ids.listNil) = some nilInfo) (hnAr : nilInfo.arity = 0)
    (hc : Fir.CtorInfo.ofKey A.ctors (.src ids.listCons) = some consInfo) (hcAr : consInfo.arity = 2) :
    ∀ bs, Fir.Proof.VR A (anfByteList ids bs) (firByteList nilInfo consInfo bs)
  | [] => .con hn .nil hnAr.symm
  | b :: bs =>
    .con hc (.cons (.lit (.nat b.toNat)) (.cons (firVR_anfByteList hn hnAr hc hcAr bs) .nil))
      (by simp [hcAr])

/-! ## Lifting `Behaviour.Refines Eq` through `Sem.viewResult` -/

private theorem refines_view {c₁ c₂ : Nat → Result (Option Obs)}
    (h₁ : ClockMono c₁) (h₂ : ClockMono c₂)
    (href : Behaviour.Refines Eq (behaviour c₁) (behaviour c₂))
    (V : Nat → Option Obs → Option (Option Obs)) (r : Nat) :
    Behaviour.Refines Eq
      (behaviour fun k => (c₁ k).bind (Sem.viewResult V r))
      (behaviour fun k => (c₂ k).bind (Sem.viewResult V r)) := by
  rw [Sem.behaviour_bind h₁ _ (fun _ => Sem.viewResult_ne_timeout V r _),
      Sem.behaviour_bind h₂ _ (fun _ => Sem.viewResult_ne_timeout V r _)]
  generalize behaviour c₁ = b₁ at href ⊢
  generalize behaviour c₂ = b₂ at href ⊢
  cases href with
  | terminates heq =>
    subst heq
    simp only [Sem.Behaviour.then]
    cases Sem.viewResult V r _ with
    | ok _ => exact .terminates rfl
    | timeout => exact .diverges
    | resource fl => exact .resource fl
    | trap => exact .trap
    | stuck => exact .stuck
  | diverges => exact .diverges
  | trap => exact .trap
  | stuck => exact .stuck
  | resource fl => exact .resource fl

/-! ## Relating root 0 across `Src`, `Lam`, `Anf`, `Fir`, `Cfg`, `Lowered`, `Linked` -/

private theorem forall2_getElem?_zero {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) {a : α} (ha : xs[0]? = some a) :
    ∃ b, ys[0]? = some b ∧ R a b := by
  cases h with
  | nil => simp at ha
  | cons hab _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, hab⟩

/-- Unpack root 0 of `a` from `runBytes` and `a.roots.head? = some r`. -/
theorem runBytes_head_root {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a) {r : Root} (hhead : a.roots.head? = some r) :
    ∃ fn sym,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      a.lowered.roots[0]? = some (fn, sym) ∧
      a.cfg.exports[0]? = some fn ∧
      a.fir.exports[0]? = some fn ∧
      a.anf.roots[0]? = some fn ∧
      r.params = cfgParams a.cfg fn ∧
      r.symbol = sym ∧
      a.linkedRoots[0]? = some (rootOf a 0 fn sym) := by
  obtain ⟨hf, -, -, -, -, -⟩ := runBytes_parts h
  obtain ⟨-, -, -, hfir, hown, hcfg, -, hlow⟩ := runLir_spec hf
  have hshape := Rt.lower_shape hlow
  obtain ⟨f, -, hsrc, -, -, -, -, -, hcfgEq, hlowEq, hroots⟩ := runBytes_runLir h
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold rootsOf at hhead
  rw [← hsrc, ← hcfgEq, ← hlowEq] at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hlr : a.lowered.roots with
    | nil => simp [hsr, hlr] at hhead
    | cons q0 lrRest =>
      obtain ⟨addr0, const0⟩ := p0
      obtain ⟨fn, sym⟩ := q0
      have hcfgExp : a.cfg.exports[0]? = some fn := by
        have hmap : a.lowered.roots.map Prod.fst = a.cfg.exports := hshape.2
        rw [← hmap, hlr]; rfl
      cases hce : a.cfg.exports with
      | nil => simp [hce] at hcfgExp
      | cons e0 ceRest =>
        rw [hce, List.getElem?_cons_zero, Option.some.injEq] at hcfgExp
        subst e0
        simp only [hsr, hlr, hce, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        have hcfgExp' : a.cfg.exports[0]? = some fn := by simp [hce]
        have hfirExp : a.fir.exports[0]? = some fn := by
          have : a.cfg.exports = a.fir.exports := by
            show a.front.cfg.exports = a.front.fir.exports
            rw [hcfg, hown]; rfl
          rw [← this]; exact hcfgExp'
        have hanfR : a.anf.roots[0]? = some fn := by
          have : a.fir.exports = a.anf.roots := (Fir.Proof.lower_fields hfir).2.1
          rw [← this]; exact hfirExp
        have hlinked : a.linkedRoots[0]? = some (rootOf a 0 fn sym) := by
          unfold Artifact.linkedRoots
          rw [hlr]
          simp only [List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Option.some.injEq]
          unfold rootOf Front.tys
          rw [show a.front.src = a.src from rfl, show a.front.cfg = a.cfg from rfl, hsr]
        exact ⟨fn, sym, rfl, rfl, rfl, hfirExp, hanfR, rfl, rfl, hlinked⟩

/-! ## `Src` → `X86.Exe.Bytes.callBytes` end-to-end refinement -/

/-- Source observation through erasure for a checked program's value. -/
def srcObs (a : Artifact) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram a.src a.checked) v).bind Lam.Erase.Proof.obsV

/-- **End-to-end compiler refinement for standard-input roots (`--stdin`)**:
for any artifact accepted by `Recheck.runBytes` whose root 0 takes a `ByteArray`
(`Exe.rootByteArrayIds?`) with `Exe.byteListLayoutOk`, on any driver `D` keeping
its contract at both call sites, every byte stream `bs : List UInt8`, and any
type-parameter slots `pArr pList`, x86-64 `callBytes` refines `Src.run` on
`srcByteArray?` viewed through `a.front.view 0`. -/
theorem sound_bytes_at {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : Exe.byteListLayoutOk a ids = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      a.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (rootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (srcObs a v))
        (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, -, -, -, -, -⟩ := runBytes_parts h
  obtain ⟨-, ⟨st, herase⟩, hanfOf, hfir, hown, hcfg, -, -⟩ := runLir_spec hf
  have hctors : a.cfg.ctors = a.anf.ctors := runLir_ctors hf
  dsimp only [Artifact.front] at herase hanfOf hfir hown hcfg
  obtain ⟨fn, sym, hsrc0, hlow0, -, -, hanf0, hparams, -, hlinked0⟩ := runBytes_head_root h hhead
  obtain ⟨hrp1, hdecl1⟩ := rootByteArrayIds?_spec hids
  have S := byteListLayoutOk_spec hlay
  -- 1. Src → Lam via `Lam.Erase.Proof.erase_correct`
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  obtain ⟨vBa, hvBa, hvrBa⟩ := srcByteArray?_vr (G := G) hlay pArr pList bs
  have hmap0 : (a.src.roots.map (·.2))[0]? = some r.const := by simp [hsrc0]
  obtain ⟨gLam, hlam0, hsimLam⟩ := forall2_getElem?_zero hF2 hmap0
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G) id
      (fun k => Src.run a.src k r.const [vBa])
      (fun k => Lam.run a.lam k gLam [lamByteList ids bs]) :=
    hsimLam [vBa] [lamByteList ids bs] (.cons hvrBa .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObs a))
      (Anf.lamBehavAt a.lam 0 [lamByteList ids bs]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := srcObs a) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ hvr => Lam.Erase.Proof.vr_obs hvr).refines
      (ClockMono.bind (Src.run_mono a.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := a.lam) gLam [lamByteList ids bs]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlam0]
    exact hbeh
  -- 2. Lam → Anf via `Anf.Pipeline.Proof.run_refines_fo` + `closures_refines_fo`
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok hanfOf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  have hfo : ∀ v ∈ [anfByteList ids bs], Anf.isFirstOrderVal v = true := by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
    exact isFirstOrderVal_anfByteList ids bs
  have hLamPre : Behaviour.Refines Eq
      (Anf.lamBehavAt a.lam 0 [lamByteList ids bs])
      (Anf.behavAt pre 0 [anfByteList ids bs]) := by
    have := Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfByteList ids bs] hfo
    simpa [lamOfFO_anfByteList] using this
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfByteList ids bs] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨addr', c', hr', hd'⟩ := declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf : Anf.RefinesFOAt pre a.anf 0 [anfByteList ids bs] :=
    Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
      [anfByteList ids bs] hfo hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObs a))
      (Anf.behavAt a.anf 0 [anfByteList ids bs]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 3. Anf → Fir via `Fir.Proof.run_sim`
  have hfirOk := Fir.Proof.lower_ok hfir
  have hfnLt : fn < a.anf.size := hfirOk.2.2.1 fn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hfnLt
  have hgdLen : gd.ps.length = 1 := by
    obtain ⟨fd, hfd, hfun⟩ := Fir.Proof.lower_fun hfir hgd hfnLt
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    have hflen : fd.params.length = gd.ps.length := by simp [hfp]
    have hfnOwn : fn < (Own.immortal a.fir).size := by
      show fn < a.fir.size; rw [(Fir.Proof.lower_fields hfir).1]; exact hfnLt
    have hcfgP : cfgParams a.cfg fn = fd.params.length := by
      rw [hcfg, hown]
      unfold cfgParams
      rw [Cfg.Proof.lower_fun?, ite_eq_left hfnOwn, Own.Proof.immortal_fun?, hfd]
      obtain ⟨t, ht⟩ := Cfg.Proof.impl_head (Cfg.Proof.function_impl fn (Own.immFun fd))
      have hhead0 : (Cfg.Lower.function fn (Own.immFun fd)).blocks.head? =
          some { params := (Own.immFun fd).params.zip (Own.immFun fd).sig.params,
                 body := Cfg.Proof.spine (Own.immFun fd).body, term := t } := by
        rw [List.head?_eq_getElem?]; simpa [Cfg.Fun.block?] using ht
      simp only [Option.map_some, Option.getD_some, Cfg.Fun.params]
      rw [hhead0]
      simp [Own.immFun]
    omega
  have hFirVR : Fir.Proof.VR a.anf (anfByteList ids bs) (firByteList S.nilInfo S.consInfo bs) :=
    firVR_anfByteList (hctors ▸ S.nilOfKey) S.nilArity (hctors ▸ S.consOfKey) S.consArity bs
  have hAnfFirSim := Fir.Proof.run_sim hfir hfnLt hgd (.cons hFirVR .nil) (by simp [hgdLen])
  have hAnfFir : Behaviour.Refines Eq
      (Anf.behavAt a.anf 0 [anfByteList ids bs])
      (behaviour fun k => (Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).map Fir.obsV) := by
    have hbeh := (hAnfFirSim.map_eq fun _ _ hvr => Fir.Proof.vr_obs hvr).refines
      (ClockMono.bind (Anf.run_mono a.anf fn [anfByteList ids bs]) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono a.fir fn [firByteList S.nilInfo S.consInfo bs]) fun _ => ClockMono.const _)
    unfold Anf.behavAt Anf.runAt
    simp only [hanf0]
    exact hbeh
  have hSrcFir : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObs a))
      (behaviour fun k => (Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).map Fir.obsV) :=
    (hSrcAnf.trans hAnfFir).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 4. Apply `a.front.view 0` to both sides
  have hSrcFirViewed : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
        Sem.viewResult a.front.view 0 (srcObs a v))
      (behaviour fun k => (Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv)) := by
    have hv := refines_view
      (ClockMono.bind (Src.run_mono a.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono a.fir fn [firByteList S.nilInfo S.consInfo bs]) fun _ => ClockMono.const _)
      hSrcFir a.front.view 0
    have hbind : ∀ {α β γ : Type} (r : Result α) (f : α → β) (g : β → Result γ),
        (r.bind fun x => Result.ok (f x)).bind g = r.bind fun x => g (f x) := fun r f g => by cases r <;> rfl
    have heq1 : (fun k => ((Src.run a.src k r.const [vBa]).bind fun v => Result.ok (srcObs a v)).bind
        (Sem.viewResult a.front.view 0)) =
        (fun k => (Src.run a.src k r.const [vBa]).bind fun v => Sem.viewResult a.front.view 0 (srcObs a v)) :=
      funext fun k => hbind _ _ _
    have heq2 : (fun k => ((Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).bind
        fun v => Result.ok (Fir.obsV v)).bind (Sem.viewResult a.front.view 0)) =
        (fun k => (Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).bind fun fv =>
          Sem.viewResult a.front.view 0 (Fir.obsV fv)) :=
      funext fun k => hbind _ _ _
    rw [heq1, heq2] at hv
    exact hv
  -- 5. Fir (viewed) → X86 `callBytes` via `Recheck.callBytes_sim_fir`
  have hFirX86Sim := callBytes_sim_fir h hD hsite hlow0
    S.nilOk S.nilTag S.nilFl S.consOk S.consTag S.consArity S.consFl bs
  have hFirX86 : Behaviour.Refines Eq
      (behaviour fun k => (Fir.run a.fir k fn [firByteList S.nilInfo S.consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv))
      (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) :=
    hFirX86Sim.refines
      (ClockMono.bind (Fir.run_mono a.fir fn [firByteList S.nilInfo S.consInfo bs]) fun _ => ClockMono.const _)
      (by
        refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
        cases X86.Exe.Bytes.layList (a.linkedAt D s).linked.driver v₀.2.bytes bs with
        | none => exact ClockMono.const _
        | some p => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _)
  -- 6. Compose!
  exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0,
    (hSrcFirViewed.trans hFirX86).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2⟩

/-! ## `.zeroRc` (`Recheck.runWithContractsBytes`) corollary -/

theorem runWithContractsBytes_runBytes {cfg : Config} {P : Src.Program} {c : Cert}
    {params : Nat} {a : Artifact} (h : runWithContractsBytes cfg P c params = .ok a) :
    runBytes cfg P c = .ok a := by
  unfold runWithContractsBytes at h
  obtain ⟨a', ha', hrest⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨_, _, hrest⟩ := Lam.ModesOk.bind_ok hrest
  split at hrest
  · cases hrest; exact ha'
  · cases hrest

theorem sound_withContracts_bytes_at {cfg : Config} {P : Src.Program} {c : Cert}
    {params : Nat} {a : Artifact} (h : runWithContractsBytes cfg P c params = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : Exe.byteListLayoutOk a ids = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      a.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (rootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (srcObs a v))
        (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) :=
  sound_bytes_at (runWithContractsBytes_runBytes h) hhead hids hlay hD hsite pArr pList bs

end IxCC.Recheck
