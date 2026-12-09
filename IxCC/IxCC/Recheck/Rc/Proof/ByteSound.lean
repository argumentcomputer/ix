import IxCC.Rt.Rc.Proof.LayListRc
import IxCC.Recheck.Rc.RawBytesReplay
import IxCC.Recheck.Proof.ByteFront
import IxCC.Recheck.OptReplay
import IxCC.Lam.Erase.Proof.Array

/-! # End-to-End Standard-Input (`--stdin`) Soundness for Plain-RC and `--opt` Replay

Proves end-to-end `Src` → `X86.Exe.Bytes.callBytes` behavioural refinement across all three
newly added certified `--stdin` replay paths:

1. **Plain-RC unified `--stdin`** (`RcReplay.runUnifiedBytes` & `RcReplay.runRawFullBytes`):
   * `hasArrPrim = true` (`Exe.byteArrLayoutOk`): `Src.Value` `ByteArray` erases via
     `Lam.Erase.Proof.VR.arr` to `Lam.Val.con .arr (bs.map .lit)`, passes through ANF P1–P9
     (`Anf.Pipeline.Proof.run_refines_fo`, `closures_refines_fo`), `Fir.Proof.arrRun_sim`,
     `Own.Plain.FirOpt.run_export_call_sim`, `Rt.Rc.Proof.bytesArrEntry_sim_fir`, and
     `Backend.call_sim_export`.
   * `hasArrPrim = false` (`Exe.byteListLayoutOk`): `Src.Value` `ByteArray` erases to
     `lamByteList`, passes through ANF P1–P9, `Fir.Proof.arrRun_sim`,
     `Own.Plain.FirOpt.run_export_call_sim`, `Rt.Rc.Proof.bytesListEntry_sim_fir`, and
     `Backend.call_sim_export`.
   * Headline theorem: **`RcReplay.soundUnified_bytes_at`**.

2. **Zero-RC / immortal `--opt --stdin`** (`OptReplay.runOptBytes`, `OptReplay.runOptWithContractsBytes`):
   * Composes `Recheck.ByteFront` + `OptReplay.call_sim_export_opt_run` at `cx_init` and root 0.
   * Headline theorems: **`OptReplay.soundOpt_bytes_at`**, **`OptReplay.soundOptWithContracts_bytes_at`**.

3. **Plain-RC `--opt --stdin`** (`OptReplay.runOptRcBytes`, `OptReplay.runOptRcRawBytes`):
   * Composes `src_fir_bytes_unified` + `bytesArrEntry_sim_fir` / `bytesListEntry_sim_fir` +
     `OptReplay.call_sim_export_opt_run` at `cx_init` and `entryFn`.
   * Headline theorem: **`OptReplay.soundOptRc_bytes_at`**.
-/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Sim Obs behaviour)
open IxCC.X86 (Driver Word Memory)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv mainReps)
open IxCC.X86.Exe.Bytes (callBytes rootCallWords layList)
open IxCC.Rt.Proof (CtorOk firByteList layList_congr_inLir layList_heapAt)
open IxCC.Rt.Rc.Proof (firByteArr wrapBytesProgram_spec wrapBytesProgram_eval_transfer
  bytesArrEntry_sim_fir bytesListEntry_sim_fir)

/-! ## Shared helpers: `callBytes` monotonicity, `ArgRep.word`, and array-erased byte values -/

private theorem wrapperArgs_one_word (D : Driver) (w : Word) (bytes : Word → UInt8) :
    Xv.Stacking.Proof.wrapperArgs [.word] (D.core [w] bytes) = [w] :=
  rfl

private theorem argsFit_one_word (core : X86.Core) :
    Xv.Stacking.Proof.ArgsFit [.word] core := by
  intro r rep hm hnat
  simp [Xv.Stacking.sysvArgs] at hm
  rw [hm.2] at hnat
  cases hnat

private theorem callBytes_mono (L : X86.LinkedAt) (r : X86.Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes L r bs) := by
  refine ClockMono.bind (call_mono _ _ _ _ _) fun v₀ => ?_
  cases layList L.linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _

private theorem sim_of_target_resource {α β : Type} {R : α → β → Prop} {f : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} (hm : ClockMono c₂) {k₀ : Nat} {fl : Sem.Resource}
    (hres : c₂ k₀ = .resource fl) : Sim R f c₁ c₂ where
  forward _ _ := ⟨k₀, by rw [hres]; exact .resource fl⟩
  timeout k _ := by
    by_cases ht : c₂ k = .timeout
    · exact .inl ht
    · refine .inr ⟨fl, ?_⟩
      rw [hm.eq_of_ne_timeout ht (by rw [hres]; simp), hres]

private theorem forall2_getElem?_zero {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) {a : α} (ha : xs[0]? = some a) :
    ∃ b, ys[0]? = some b ∧ R a b := by
  cases h with
  | nil => simp at ha
  | cons hab _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, hab⟩

/-- Canonical `Lam.Val` for a native `ByteArray` (`hasArray = true`). -/
def lamByteArr (bs : List UInt8) : Lam.Val :=
  .con .arr (bs.map fun b => .lit (.nat b.toNat))

/-- Canonical `Anf.Val` for a native `ByteArray` (`hasArray = true`). -/
def anfByteArr (bs : List UInt8) : Anf.Val :=
  .con .arr (bs.map fun b => .lit (.nat b.toNat))

theorem isFirstOrderVal_anfByteArr (bs : List UInt8) :
    Anf.isFirstOrderVal (anfByteArr bs) = true := by
  unfold anfByteArr
  rw [Anf.isFirstOrderVal_con_arr]
  intro v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  simp [Anf.isFirstOrderVal]

theorem lamOfFO_anfByteArr (bs : List UInt8) :
    Anf.lamOfFO (anfByteArr bs) = lamByteArr bs := by
  unfold anfByteArr lamByteArr
  rw [Anf.lamOfFO_con]
  congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Anf.lamOfFO, ih]

private theorem asList_lamByteList (ids : Exe.ByteArrayIds) :
    ∀ bs : List UInt8,
      Lam.Val.asList (.src ids.listNil) (.src ids.listCons) (lamByteList ids bs) =
        some (bs.map fun b => .lit (.nat b.toNat))
  | [] => by simp [lamByteList, Lam.Val.asList]
  | b :: bs => by
    simp [lamByteList, Lam.Val.asList, asList_lamByteList ids bs]

private theorem mkWord?_some_of_wordUnboxAt {p : Src.Program} {ch : Src.Relevance.Checked}
    (hw8 : Lam.Erase.Proof.WordUnboxAt (Lam.Erase.Input.ofProgram p ch) .w8) (n : Nat) :
    ∃ v, p.mkWord? .w8 n = some v := by
  obtain ⟨⟨c1, h1, -⟩, ⟨c2, h2, -⟩, ⟨c3, h3, -⟩⟩ := hw8
  simp only [Src.Program.mkWord?, Src.Program.wordCtor?, Lam.Erase.Input.ofProgram] at *
  rw [h1, h2, h3]
  exact ⟨_, rfl⟩

private theorem srcByteList?_vr_arr {p : Src.Program} {ch : Src.Relevance.Checked}
    {ids : Exe.ByteArrayIds} {G : Key.GKey → Lam.GlobalId → Prop}
    (hw8 : Lam.Erase.Proof.WordUnboxAt (Lam.Erase.Input.ofProgram p ch) .w8)
    (hpins : Lam.Erase.Proof.ArrayPinsOk (Lam.Erase.Input.ofProgram p ch))
    (hNilPin : (Lam.Erase.Input.ofProgram p ch).known.listNil = some ids.listNil)
    (hConsPin : (Lam.Erase.Input.ofProgram p ch).known.listCons = some ids.listCons)
    (pα : Src.Slot) :
    ∀ bs : List UInt8, ∃ vl, srcByteList? p ids pα bs = some vl ∧
      Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram p ch) G vl (lamByteList ids bs)
  | [] => by
    let I := Lam.Erase.Input.ofProgram p ch
    have hNilD : I.known.listNil.getD 0 = ids.listNil := by
      rw [show I.known.listNil = some ids.listNil from hNilPin]; rfl
    have hNotMk : I.known.arrayMk ≠ some ids.listNil := by
      intro h
      have h1 := hpins.neMkNil
      rw [h, hNilD] at h1
      exact h1 rfl
    obtain ⟨sf, lv, ty, hdNil⟩ := hpins.dNil
    rw [hNilD] at hdNil
    have hNoUnbox := hpins.noUnboxList
    rw [hNilD] at hNoUnbox
    have hkey : I.ctorKey ids.listNil = .src ids.listNil := by
      have ha : I.alias ids.listNil = ids.listNil := by
        have := hpins.aliasNil; rw [hNilD] at this; exact this
      unfold Lam.Erase.Input.ctorKey; rw [ha]
    refine ⟨.con ids.listNil [0] [pα] [], rfl, ?_⟩
    rw [lamByteList, ← hkey]
    exact .con (I := I) hdNil rfl hNoUnbox (fun _ => hNotMk) .nil
  | b :: bs => by
    let I := Lam.Erase.Input.ofProgram p ch
    have hNilD : I.known.listNil.getD 0 = ids.listNil := by
      rw [show I.known.listNil = some ids.listNil from hNilPin]; rfl
    have hConsD : I.known.listCons.getD 0 = ids.listCons := by
      rw [show I.known.listCons = some ids.listCons from hConsPin]; rfl
    have hNotMk : I.known.arrayMk ≠ some ids.listCons := by
      intro h
      have h1 := hpins.neMkCons
      rw [h, hConsD] at h1
      exact h1 rfl
    obtain ⟨vb, hvb⟩ := mkWord?_some_of_wordUnboxAt hw8 b.toNat
    obtain ⟨vt, hvt, hvrT⟩ := srcByteList?_vr_arr hw8 hpins hNilPin hConsPin pα bs
    obtain ⟨sf, lv, ty, hdCons⟩ := hpins.dCons
    rw [hNilD, hConsD] at hdCons
    have hNoUnbox := hpins.noUnboxList
    rw [hNilD] at hNoUnbox
    have hK0 := hpins.keptCons0; rw [hConsD] at hK0
    have hK1 := hpins.keptCons1; rw [hConsD] at hK1
    have hvrB := Lam.Erase.Proof.vr_mkWord (I := I) (G := G) rfl hw8 hvb
    have hkey : I.ctorKey ids.listCons = .src ids.listCons := by
      have ha : I.alias ids.listCons = ids.listCons := by
        have := hpins.aliasCons; rw [hConsD] at this; exact this
      unfold Lam.Erase.Input.ctorKey; rw [ha]
    refine ⟨.con ids.listCons [0] [pα] [vb, vt], by simp [srcByteList?, hvb, hvt], ?_⟩
    rw [lamByteList, ← hkey]
    exact .con (I := I) hdCons rfl hNoUnbox (fun _ => hNotMk)
      (.kept hK0 hvrB (.kept hK1 hvrT .nil))

/-- Under `byteArrLayoutOk` (formulated directly on `(src, checked)`), `srcByteArray?` always
succeeds and relates to `lamByteArr bs` under `Lam.Erase.Proof.VR` via `VR.arr` + `VR.unbox0`. -/
theorem srcByteArray?_vr_arr {src : Src.Program} {checked : Src.Relevance.Checked}
    {ids : Exe.ByteArrayIds} {G : Key.GKey → Lam.GlobalId → Prop}
    (hHasArr : (Lam.Erase.Input.ofProgram src checked).hasArray = true)
    (hPinsB : (Lam.Erase.Input.ofProgram src checked).arrayPinsOkB = true)
    (hW8B : (Lam.Erase.Input.ofProgram src checked).wordUnboxAtB .w8 = true)
    (hBaB : (Lam.Erase.Input.ofProgram src checked).unboxesAt0B ids.baMk 1 = true)
    (hArrPin : (Lam.Erase.Input.ofProgram src checked).known.arrayMk = some ids.arrMk)
    (hNilPin : (Lam.Erase.Input.ofProgram src checked).known.listNil = some ids.listNil)
    (hConsPin : (Lam.Erase.Input.ofProgram src checked).known.listCons = some ids.listCons)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ vBa, srcByteArray? src ids pArr pList bs = some vBa ∧
      Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram src checked) G vBa (lamByteArr bs) := by
  have hw8 := Lam.Erase.Proof.wordUnboxAt_of_B hW8B
  have hba := Lam.Erase.Proof.unboxesAt0_of_B hBaB
  have hpins := Lam.Erase.Proof.arrayPinsOk_of_B hPinsB
  obtain ⟨vl, hvl, hvrL⟩ := srcByteList?_vr_arr (G := G) hw8 hpins hNilPin hConsPin pList bs
  refine ⟨.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]], by simp [srcByteArray?, hvl], ?_⟩
  refine Lam.Erase.Proof.VR.unbox0 hba rfl (by simp) ?_
  refine Lam.Erase.Proof.VR.arr hHasArr hpins hArrPin rfl (by simp) hvrL ?_
  rw [hNilPin, hConsPin]
  exact asList_lamByteList ids bs

private theorem arrVRs_byteLits (A : Anf.Program) :
    ∀ bs : List UInt8,
      Fir.Proof.ArrVRs A (bs.map fun b => Anf.Val.lit (.nat b.toNat))
        (bs.map fun b => Fir.Val.lit (.nat b.toNat))
  | [] => .nil
  | b :: bs => .cons (.lit (.nat b.toNat)) (arrVRs_byteLits A bs)

theorem arrVR_anfByteArr (A : Anf.Program) (bs : List UInt8) :
    Fir.Proof.ArrVR A (anfByteArr bs) (firByteArr bs) := by
  unfold anfByteArr firByteArr
  have hlen : (bs.map fun b => Fir.Val.lit (.nat b.toNat)).length = bs.length := List.length_map ..
  rw [← hlen]
  exact .arr (arrVRs_byteLits A bs)

theorem arrVR_anfByteList {A : Anf.Program} {ids : Exe.ByteArrayIds}
    {nilInfo consInfo : Fir.CtorInfo}
    (hn : Fir.CtorInfo.ofKey A.ctors (.src ids.listNil) = some nilInfo) (hnAr : nilInfo.arity = 0)
    (hc : Fir.CtorInfo.ofKey A.ctors (.src ids.listCons) = some consInfo) (hcAr : consInfo.arity = 2) :
    ∀ bs, Fir.Proof.ArrVR A (anfByteList ids bs) (firByteList nilInfo consInfo bs)
  | [] => .con (by intro h; cases h) hn .nil hnAr.symm
  | b :: bs =>
    .con (by intro h; cases h) hc
      (.cons (.lit (.nat b.toNat)) (.cons (arrVR_anfByteList hn hnAr hc hcAr bs) .nil))
      (by simp [hcAr])

private theorem ctorInfo_ofKey_fields {table : List Lam.CtorInfo} {c : Key.CtorKey} {info : Fir.CtorInfo}
    (h : Fir.CtorInfo.ofKey table c = some info) :
    info.key = c ∧ info.nobj = info.arity ∧ info.nscalar = 0 ∧
      info.fieldKinds = List.replicate info.arity .shared := by
  unfold Fir.CtorInfo.ofKey at h
  cases hf : table.find? (·.key == c) with
  | none => simp [hf] at h
  | some row =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Plain-RC Unified `--stdin` Soundness (`RcReplay.soundUnified_bytes_at`) -/

namespace RcReplay

open IxCC.Cfg.Rc.Proof.Array (arr_accepted_init)
open IxCC.Cfg.Rc.Public.Spec (accepted_init)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Rt.Rc (maxClass)

/-- Source observation through erasure for a plain-RC `Front`. -/
def srcObsFront (f : Front) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram f.src f.checked) v).bind Lam.Erase.Proof.obsV

/-- Unpack `RcReplay.runUnifiedBytes` into its verified front, wrapper program, selection,
validation, emission, and distinct-symbol invariants. -/
theorem runUnifiedBytes_parts {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnifiedBytes cfg P c ll = .ok a) :
    runFrontUnified cfg P c ll = .ok a.front ∧
    ∃ (prog' : Lir.Program) (entryFn : Lir.FunId) (xv : Xv.VProgram) (xl : Xv.LProgram),
      wrapBytesProgram a.front = some (prog', entryFn) ∧
      Xv.Select.select prog' = .ok xv ∧
      Xv.Validate.run (a.front.envUnified (Recheck.replayEnv (finalConfig cfg a.front) c.base))
        xv c.base.alloc = .ok xl ∧
      Backend.emit xl { emittedConfigUnified cfg a.front c.base with reps := a.front.repsBytes entryFn } =
        .ok a.backend ∧
      Backend.SymbolsApart a.backend := by
  unfold runUnifiedBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runFrontUnified cfg P c ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapBytesProgram f with
    | none => simp [hw] at h
    | some pair =>
      obtain ⟨prog', entryFn⟩ := pair
      simp only [hw] at h
      cases hsel : Xv.Select.select prog' with
      | error e => simp [hsel] at h
      | ok xv =>
        simp only [hsel] at h
        have hrenv : Recheck.replayEnv
            { cfg with provenance := some (cfg.provenance.getD
                (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base =
            Recheck.replayEnv (finalConfig cfg f) c.base := rfl
        rw [hrenv] at h
        cases hval : Xv.Validate.program (f.envUnified (Recheck.replayEnv (finalConfig cfg f) c.base))
            xv c.base.alloc with
        | error e => rw [hval] at h; cases h
        | ok u =>
          rw [hval] at h
          cases happ : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => rw [happ] at h; cases h
          | ok xl =>
            rw [happ] at h
            simp only at h
            split at h
            · cases h
            · rename_i tup hlayM
              have hlay : Backend.lay xl { emittedConfigUnified cfg f c.base with reps := f.repsBytes entryFn } =
                  .ok tup := by
                split at hlayM
                · cases hlayM
                · cases hlayM; assumption
              obtain ⟨stacked, program, exports⟩ := tup
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => rw [hsym] at h; cases h
              | ok u' =>
                rw [hsym] at h
                simp only at h
                split at h
                · cases h
                · rename_i backend hfinM
                  have hfin : Backend.finish xl.main stacked program exports
                      (cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) =
                      .ok backend := by
                    split at hfinM
                    · cases hfinM
                    · cases hfinM; assumption
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨rfl, prog', entryFn, xv, xl, hw, hsel, ?_, ?_, ?_⟩
                  · unfold Xv.Validate.run; rw [hval]; exact happ
                  · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                      unfold Recheck.checkSymbols at hsym
                      unfold Backend.checkSymbols
                      split at hsym
                      · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                      · cases hsym
                    exact Backend.emit_of_lay_finish rfl hlay hsym' hfin
                  · have hnd := Recheck.checkSymbols_ok hsym
                    have hst := Recheck.finish_stacked hfin
                    show (backend.stacked.exports.map (·.symbol)).Nodup
                    rw [hst]; exact hnd

theorem runUnifiedBytes_roots {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnifiedBytes cfg P c ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg.base a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.base.exports.zip a.front.lowered.roots))) := by
  unfold runUnifiedBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runFrontUnified cfg P c ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapBytesProgram f with
    | none => simp [hw] at h
    | some pair =>
      simp only [hw] at h
      cases hsel : Xv.Select.select pair.1 with
      | error e => simp [hsel] at h
      | ok xv =>
        simp only [hsel] at h
        have hrenv : Recheck.replayEnv
            { cfg with provenance := some (cfg.provenance.getD
                (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base =
            Recheck.replayEnv (finalConfig cfg f) c.base := rfl
        rw [hrenv] at h
        cases hval : Xv.Validate.program (f.envUnified (Recheck.replayEnv (finalConfig cfg f) c.base))
            xv c.base.alloc with
        | error e => rw [hval] at h; cases h
        | ok u =>
          rw [hval] at h
          cases happ : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => rw [happ] at h; cases h
          | ok xl =>
            rw [happ] at h
            simp only at h
            split at h
            · cases h
            · rename_i tup _
              cases hsym : Recheck.checkSymbols tup.1.exports with
              | error e => rw [hsym] at h; cases h
              | ok u' =>
                rw [hsym] at h
                simp only at h
                split at h
                · cases h
                · rename_i backend _
                  simp only [pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  -- `rootsOf (finalConfig cfg f)` equals `rootsOf cfg`
                  let rec aux : ∀ rows, Recheck.rootsOf (finalConfig cfg f) f.src f.cfg.base f.lowered rows =
                      Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
                    | [] => rfl
                    | _ :: rest => by
                      unfold Recheck.rootsOf
                      rw [aux rest]
                      rfl
                  exact aux _

theorem runUnifiedBytes_head_root {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnifiedBytes cfg P c ll = .ok a)
    {r : Root} (hhead : a.roots.head? = some r) :
    ∃ fn sym,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.front.cfg.base.exports[0]? = some fn ∧
      a.front.fir.exports[0]? = some fn ∧
      a.front.anf.roots[0]? = some fn ∧
      r.params = cfgParams a.front.cfg.base fn ∧
      r.symbol = sym ∧
      a.linkedRoots[0]? = some (rootOf a 0 fn sym) := by
  obtain ⟨hf, -⟩ := runUnifiedBytes_parts h
  obtain ⟨_, _, _, ⟨rawFir, hfir, hopt⟩, _, hgen, _, _, hlow⟩ := runFrontUnified_spec hf
  have hshape := unified_public_roots hlow
  have hroots := runUnifiedBytes_roots h
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold rootsOf at hhead
  cases hsr : a.front.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hlr : a.front.lowered.roots with
    | nil => simp [hsr, hlr] at hhead
    | cons q0 lrRest =>
      obtain ⟨addr0, const0⟩ := p0
      obtain ⟨fn, sym⟩ := q0
      have hcfgExp : a.front.cfg.base.exports[0]? = some fn := by
        rw [← hshape, hlr]; rfl
      cases hce : a.front.cfg.base.exports with
      | nil => simp [hce] at hcfgExp
      | cons e0 ceRest =>
        rw [hce, List.getElem?_cons_zero, Option.some.injEq] at hcfgExp
        subst e0
        simp only [hsr, hlr, hce, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        have hcfgExp' : a.front.cfg.base.exports[0]? = some fn := by simp [hce]
        have hfirExp : a.front.fir.exports[0]? = some fn := by
          rw [← Cfg.Rc.generate_exports hgen]; exact hcfgExp'
        have hanfR : a.front.anf.roots[0]? = some fn := by
          have h1 : a.front.fir.exports = rawFir.exports := by
            rw [← hopt]; exact Own.Plain.FirOpt.run_exports rawFir
          have h2 : rawFir.exports = a.front.anf.roots := (Fir.Proof.lowerArr_fields hfir).2.1
          rw [← h2, ← h1]; exact hfirExp
        have hlinked : a.linkedRoots[0]? = some (rootOf a 0 fn sym) := by
          unfold Artifact.linkedRoots
          rw [hlr]
          simp only [List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Option.some.injEq]
          unfold rootOf Front.tys
          rw [hsr]
        exact ⟨fn, sym, rfl, rfl, rfl, hfirExp, hanfR, rfl, rfl, hlinked⟩

private theorem unified_init_ready_extent {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered)
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      Rt.Rc.Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0)
        context base base limit [] (fun _ => []) ∧
      limit.toNat - base.toNat ≤ size.toNat := by
  unfold Cfg.Rc.Public.lowerUnifiedAuto at accepted
  split at accepted
  · exact IxCC.Rt.Rc.Procs.Init.cxInit_ready_extent
      (q := { lowered.runtime.program with main := lowered.runtime.init })
      (arr_accepted_init accepted) rfl region readable
  · exact IxCC.Rt.Rc.Procs.Init.cxInit_ready_extent
      (q := { lowered.runtime.program with main := lowered.runtime.init })
      (Cfg.Rc.Public.Spec.accepted_init_auto accepted) rfl region readable

private theorem unified_init_func {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ initF, lowered.runtime.program.funcs[lowered.runtime.init]? = some initF ∧
      initF.conv = .sysvExport Rt.Procs.initSymbol ∧ initF.params.length = 2 := by
  unfold Cfg.Rc.Public.lowerUnifiedAuto at accepted
  split at accepted
  · exact ⟨_, arr_accepted_init accepted, rfl, rfl⟩
  · exact ⟨_, Cfg.Rc.Public.Spec.accepted_init_auto accepted, rfl, rfl⟩

/-- Unpack `cx_init` and `entryFn` in `xl` for a `wrapBytesProgram` program (used by both
plain-RC and plain-RC `--opt`). -/
private theorem wrapBytes_init_entry_funcs {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : ListLayout} {f : Front} (hf : runFrontUnified cfg P c ll = .ok f)
    {prog' : Lir.Program} {entryFn : Lir.FunId} (hw : wrapBytesProgram f = some (prog', entryFn))
    {rootFn : Lir.FunId} {sym : String} (hr0 : f.lowered.roots[0]? = some (rootFn, sym)) :
    (∃ initF, prog'.funcs[f.lowered.init]? = some initF ∧
      initF.conv = .sysvExport Rt.Procs.initSymbol ∧ initF.params.length = 2) ∧
    (∃ entryF, prog'.funcs[entryFn]? = some entryF ∧
      entryF.conv = .sysvExport sym ∧ entryF.params.length = 1) ∧
    f.lowered.init < prog'.funcs.size ∧ entryFn < prog'.funcs.size ∧
    entryFn ≠ f.lowered.init ∧ entryFn ≠ f.drop ∧ f.lowered.init ≠ f.drop := by
  have hlow := (runFrontUnified_spec hf).2.2.2.2.2.2.2.2
  obtain ⟨initF, hinitF, hinitC, hinitP⟩ := unified_init_func hlow
  obtain ⟨rootFn', sym', rf, hr0', hneInit, _, _, _, _, hEntryIdx, hSz', hEntryF, hOther, -, -⟩ :=
    wrapBytesProgram_spec hw
  rw [hr0] at hr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hr0'
  obtain ⟨rfl, rfl⟩ := hr0'
  have hInitLt : f.lowered.init < f.lowered.program.funcs.size :=
    (Array.getElem?_eq_some_iff.mp hinitF).1
  have hInitP' : prog'.funcs[f.lowered.init]? = some initF :=
    (hOther f.lowered.init hInitLt (Ne.symm hneInit)).trans hinitF
  have hEntryConv : (if f.fir.hasArrPrim then
      bytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
    else bytesListEntry sym rootFn).conv = .sysvExport sym := by
    split <;> rfl
  have hEntryParams : (if f.fir.hasArrPrim then
      bytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
    else bytesListEntry sym rootFn).params.length = 1 := by
    split <;> rfl
  have hDropLt : f.drop < f.lowered.program.funcs.size := by
    unfold Cfg.Rc.Public.lowerUnifiedAuto at hlow
    split at hlow
    · obtain ⟨original, _, hEq, _⟩ := Cfg.Rc.Proof.Array.arrayPublic_lower_parts hlow
      have hdrop := Cfg.Rc.Public.Spec.assemble_drop original (Cfg.Rc.Native.Spec.layoutOf f.cfg)
      have hEq1 : f.lowered = (Cfg.Rc.Public.Spec.assemble original (Cfg.Rc.Native.Spec.layoutOf f.cfg)).runtime :=
        congrArg Cfg.Rc.Public.Lowered.runtime hEq
      have hEq2 : f.drop = (Cfg.Rc.Public.Spec.assemble original (Cfg.Rc.Native.Spec.layoutOf f.cfg)).drop :=
        congrArg Cfg.Rc.Public.Lowered.drop hEq
      rw [hEq1, hEq2]
      exact (Array.getElem?_eq_some_iff.mp hdrop).1
    · exact (Array.getElem?_eq_some_iff.mp (Cfg.Rc.Public.Spec.accepted_drop_auto hlow)).1
  obtain ⟨_, _, _, _, hInitNeDrop⟩ := unified_public_init hlow
  exact ⟨⟨initF, hInitP', hinitC, hinitP⟩,
    ⟨_, hEntryF, hEntryConv, hEntryParams⟩,
    hSz' ▸ Nat.lt_succ_of_lt hInitLt,
    hSz' ▸ hEntryIdx ▸ Nat.lt_succ_self _,
    hEntryIdx ▸ (Nat.ne_of_lt hInitLt).symm,
    hEntryIdx ▸ (Nat.ne_of_lt hDropLt).symm,
    hInitNeDrop⟩

private theorem repsBytes_init (f : Front) (entryFn : Lir.FunId)
    (hneI : entryFn ≠ f.lowered.init) (hneID : f.lowered.init ≠ f.drop) :
    f.repsBytes entryFn f.lowered.init = some [.word, .word] := by
  simp [Front.repsBytes, Front.reps, Cfg.Rc.Public.Lowered.reps, Rt.Lowered.reps, hneI.symm, hneID]

private theorem repsBytes_entry (f : Front) (entryFn : Lir.FunId)
    (_hneI : entryFn ≠ f.lowered.init) (_hneD : entryFn ≠ f.drop) :
    f.repsBytes entryFn entryFn = some [.word] := by
  simp [Front.repsBytes]

private theorem cfg_rc_generate_fun_params {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {raw : Cfg.Rc.RawLayout} {P : Cfg.Rc.Program} (hgen : Cfg.Rc.generate F bodies raw = some P)
    {fn : Nat} {sf : Fir.Fun} (hlt : fn < F.size) (hsf : F.fun? fn = some sf) :
    cfgParams P.base fn = sf.params.length := by
  obtain ⟨fd, _, hfd, _, source, body, hsource, _, hfdEq, _, _⟩ := Cfg.Rc.generate_entry hgen hlt
  rw [hsf] at hsource; cases hsource
  unfold cfgParams
  rw [hfd, hfdEq]
  let bodySkel := Cfg.Rc.skeleton F.size (sf.vars + Own.Plain.slotBound body) body F.ctors sf.vars
  obtain ⟨t, ht⟩ := Cfg.Proof.impl_head (Cfg.Proof.function_impl fn
    { Own.immFun sf with
      body := bodySkel
      vars := sf.vars + Own.Plain.slotBound body + Cfg.Rc.actionCount body })
  have hhead0 : (Cfg.Rc.lowerFunction F.size fn sf body F.ctors).blocks.head? =
      some { params := (Own.immFun sf).params.zip (Own.immFun sf).sig.params,
             body := Cfg.Proof.spine bodySkel, term := t } := by
    rw [List.head?_eq_getElem?]
    simpa [Cfg.Rc.lowerFunction, Cfg.Fun.block?, bodySkel] using ht
  simp only [Option.map_some, Option.getD_some, Cfg.Fun.params]
  rw [hhead0]
  simp [Own.immFun]

mutual

/-- `ArrVR`-related FIR values are canonical for any FIR program sharing the ANF
constructor table. -/
private theorem arrVR_valCanonical {A : Anf.Program} {F : Fir.Program} (hc : F.ctors = A.ctors) :
    ∀ {a : Anf.Val} {v : Fir.Val}, Fir.Proof.ArrVR A a v → Own.Plain.ProjHoist.ValCanonical F v
  | _, _, .lit l => .lit l
  | _, _, .box => .erased
  | _, _, .con (info := info) _ hi hvs hlen =>
    .ctor hlen (.inr (by
      show Fir.CtorInfo.ofKey F.ctors info.key = some info
      rw [hc, Fir.Proof.ofKey_key hi]; exact hi)) (arrVRs_valCanonical hc hvs)
  | _, _, .arr hvs =>
    .ctor (by simp [Fir.arrInfo, Fir.CtorInfo.arity]) (.inl rfl) (arrVRs_valCanonical hc hvs)

private theorem arrVRs_valCanonical {A : Anf.Program} {F : Fir.Program} (hc : F.ctors = A.ctors) :
    ∀ {as : List Anf.Val} {vs : List Fir.Val}, Fir.Proof.ArrVRs A as vs →
      ∀ v ∈ vs, Own.Plain.ProjHoist.ValCanonical F v
  | _, _, .nil => fun _ h => nomatch h
  | _, _, .cons h hs => fun v hv => by
    cases hv with
    | head => exact arrVR_valCanonical hc h
    | tail _ hm => exact arrVRs_valCanonical hc hs v hm

end

/-- **Unified `Src` → `f.fir` refinement on `srcByteArray?`** for any accepted `RcReplay.Front`,
covering BOTH `f.fir.hasArrPrim = true` (`firByteArr bs`) and `f.fir.hasArrPrim = false`
(`firByteList nilInfo consInfo bs`). -/
theorem src_fir_bytes_unified {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : ListLayout} {f : Front} (hf : runFrontUnified cfg P c ll = .ok f)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hsrc0 : f.src.roots[0]? = some (r.addr, r.const))
    {rootFn : Lir.FunId} (hanf0 : f.anf.roots[0]? = some rootFn)
    (hids : Exe.rootByteArrayIds? f.src r = some ids)
    (hcfgP1 : cfgParams f.cfg.base rootFn = 1)
    {vBa : Src.Value} {anfArg : Anf.Val} {firArg : Fir.Val}
    (hfo : Anf.isFirstOrderVal anfArg = true)
    (hvr : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G vBa (Anf.lamOfFO anfArg))
    (harrVR : Fir.Proof.ArrVR f.anf anfArg firArg) :
    ∃ sf, f.fir.fun? rootFn = some sf ∧ sf.params.length = 1 ∧
      Behaviour.Refines (SourceArrFirWitness f.anf)
        (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsFront f))
        (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
  obtain ⟨_, ⟨st, herase⟩, hanfOf, ⟨rawFir, hfir, hopt⟩, _, hgen, _, _, _⟩ := runFrontUnified_spec hf
  obtain ⟨_, hdecl1⟩ := rootByteArrayIds?_spec hids
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmap0 : (f.src.roots.map (·.2))[0]? = some r.const := by simp [hsrc0]
  obtain ⟨gLam, hlam0, hsimLam⟩ := forall2_getElem?_zero hF2 hmap0
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k r.const [vBa])
      (fun k => Lam.run f.lam k gLam [Anf.lamOfFO anfArg]) :=
    hsimLam [vBa] [Anf.lamOfFO anfArg] (.cons (hvr G) .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsFront f))
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO anfArg]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := srcObsFront f) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ h => Lam.Erase.Proof.vr_obs h).refines
      (ClockMono.bind (Src.run_mono f.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam [Anf.lamOfFO anfArg]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlam0]
    exact hbeh
  -- 2. Lam → Anf via `run_refines_fo` + `closures_refines_fo`
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok hanfOf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  have hfoList : ∀ v ∈ [anfArg], Anf.isFirstOrderVal v = true := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hfo
  have hLamPre : Behaviour.Refines Eq
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO anfArg])
      (Anf.behavAt pre 0 [anfArg]) :=
    Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfArg] hfoList
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfArg] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨addr', c', hr', hd'⟩ := declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf : Anf.RefinesFOAt pre f.anf 0 [anfArg] :=
    Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
      [anfArg] hfoList hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsFront f))
      (Anf.behavAt f.anf 0 [anfArg]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 3. Anf → rawFir → f.fir
  have hfirOk := Fir.Proof.lowerArr_ok hfir
  have hfnLt : rootFn < f.anf.size := hfirOk.2.2.2.1 rootFn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lowerArr_global hfir hfnLt
  obtain ⟨fdRaw, hfdRaw, hfunRaw⟩ := (Fir.Proof.arrSetting_of hfir).funs hgd hfnLt
  obtain ⟨_, _, hfpRaw⟩ := Fir.Proof.functionArr_ok hfunRaw
  have hfdLen : fdRaw.params.length = gd.ps.length := by simp [hfpRaw]
  have hrawExp : rootFn ∈ rawFir.exports := by
    rw [(Fir.Proof.lowerArr_fields hfir).2.1]
    exact List.mem_of_getElem? hanf0
  obtain ⟨sf, hsfOpt, hsfLen⟩ := Own.Plain.FirOpt.run_export_fun_params rawFir hrawExp hfdRaw
  rw [hopt] at hsfOpt
  have hltFir : rootFn < f.fir.size := by
    have h1 : rootFn < rawFir.size := by rw [(Fir.Proof.lowerArr_fields hfir).1]; exact hfnLt
    rw [← hopt]
    exact Nat.lt_of_lt_of_le h1 (Own.Plain.FirOpt.run_size_le rawFir)
  have hcfgP : cfgParams f.cfg.base rootFn = sf.params.length :=
    cfg_rc_generate_fun_params hgen hltFir hsfOpt
  have hsf1 : sf.params.length = 1 := hcfgP.symm.trans hcfgP1
  have hgd1 : gd.ps.length = 1 := by omega
  have hAnfRaw : Sim (Fir.Proof.ArrVR f.anf) (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k rootFn [anfArg])
      (fun k => Fir.run rawFir k rootFn [firArg]) :=
    Fir.Proof.arrRun_sim hfir hfnLt hgd (.cons harrVR .nil) (by simp [hgd1])
  have hcanArg : ∀ v ∈ [firArg], Own.Plain.ProjHoist.ValCanonical rawFir v := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact arrVR_valCanonical (Fir.Proof.lowerArr_fields hfir).2.2.1 harrVR
  have hRawOpt : Sim Eq (Own.Plain.FirOpt.callClockMap rawFir rootFn [firArg])
      (fun k => Fir.run rawFir k rootFn [firArg])
      (fun k => Fir.run f.fir k rootFn [firArg]) := by
    rw [← hopt]
    exact Own.Plain.FirOpt.run_export_call_sim rawFir rootFn hrawExp [firArg] hcanArg
  have hAnfFirSim : Sim (Fir.Proof.ArrVR f.anf) _
      (fun k => Anf.run f.anf k rootFn [anfArg])
      (fun k => Fir.run f.fir k rootFn [firArg]) :=
    (hAnfRaw.comp (Fir.run_mono f.fir rootFn [firArg]) hRawOpt).mono
      fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1
  have hAnfFirRef : Behaviour.Refines (SourceArrFirWitness f.anf)
      (Anf.behavAt f.anf 0 [anfArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
    have hbeh0 := hAnfFirSim.refines (Anf.run_mono f.anf rootFn [anfArg]) (Fir.run_mono f.fir rootFn [firArg])
    have hmap : behaviour (fun k => (Anf.run f.anf k rootFn [anfArg]).map Anf.obsV) =
        (behaviour fun k => Anf.run f.anf k rootFn [anfArg]).then (fun v => .ok (Anf.obsV v)) :=
      Sem.behaviour_bind (Anf.run_mono f.anf rootFn [anfArg]) _ (fun _ => by simp)
    unfold Anf.behavAt Anf.runAt
    simp only [hanf0]
    rw [hmap]
    generalize behaviour (fun k => Anf.run f.anf k rootFn [anfArg]) = b1 at hbeh0 ⊢
    generalize behaviour (fun k => Fir.run f.fir k rootFn [firArg]) = b2 at hbeh0 ⊢
    cases hbeh0 with
    | terminates hvr => exact .terminates ⟨_, rfl, .inl hvr⟩
    | diverges => exact .diverges
    | trap => exact .trap
    | stuck => exact .stuck
    | resource fl => exact .resource fl
  exact ⟨sf, hsfOpt, hsf1,
    (hSrcAnf.trans hAnfFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2⟩

/-- Compose `SourceArrFirWitness` (`Src` → `Fir`) with `ViewedArrFirRel` (`Fir` → target)
into viewed `Eq` behavioural refinement (`Src` viewed by `f.view 0` → target). -/
theorem compose_source_viewed {f : Front} {c : Src.CId} {vBa : Src.Value}
    {rootFn : Lir.FunId} {firArg : Fir.Val} {target : Nat → Result (Option Obs)}
    (hSrcFir : Behaviour.Refines (SourceArrFirWitness f.anf)
      (behaviour fun k => (Src.run f.src k c [vBa]).map (srcObsFront f))
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]))
    (hFirTgt : Behaviour.Refines (ViewedArrFirRel f 0)
      (behaviour fun k => Fir.run f.fir k rootFn [firArg])
      (behaviour target)) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k c [vBa]).bind fun v =>
        Sem.viewResult f.view 0 (srcObsFront f v))
      (behaviour target) := by
  have hmono : ClockMono (fun k => (Src.run f.src k c [vBa]).map (srcObsFront f)) :=
    ClockMono.bind (Src.run_mono f.src c [vBa]) fun _ => ClockMono.const _
  have hbind : (fun k => (Src.run f.src k c [vBa]).bind fun v =>
        Sem.viewResult f.view 0 (srcObsFront f v)) =
      (fun k => ((Src.run f.src k c [vBa]).map (srcObsFront f)).bind (Sem.viewResult f.view 0)) := by
    funext k
    cases Src.run f.src k c [vBa] <;> rfl
  rw [hbind, Sem.behaviour_bind hmono _ (fun _ => Sem.viewResult_ne_timeout f.view 0 _)]
  have hcomp := hSrcFir.trans hFirTgt
  generalize behaviour (fun k => (Src.run f.src k c [vBa]).map (srcObsFront f)) = b1 at hcomp ⊢
  generalize behaviour target = b2 at hcomp ⊢
  cases hcomp with
  | terminates rel =>
    obtain ⟨logical, hwit, hview⟩ := rel
    exact (hview _ hwit).toBehaviour
  | diverges => exact .diverges
  | trap => exact .trap
  | stuck => exact .stuck
  | resource fl => exact .resource fl

/-- Extract `64 ≤ D.ctx.toNat` from `D.Ok`. -/
theorem driver_ctx_ge_64 {D : Driver} {n : Nat} (hD : D.Ok n) : 64 ≤ D.ctx.toNat := by
  have hlo : 4096 ≤ D.size.toNat := hD.minSize
  have hfit : D.region.toNat + D.size.toNat < 2 ^ 63 := hD.below
  have hctx : D.ctx.toNat = D.region.toNat + 64 := by
    show (D.region + 64).toNat = D.region.toNat + 64
    rw [UInt64.toNat_add, show (64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unpack `Exe.byteArrLayoutOk` into its 7 boolean checks. -/
theorem byteArrLayoutOk_unpack {art : Recheck.Artifact} {ids : Exe.ByteArrayIds}
    (h : Exe.byteArrLayoutOk art ids = true) :
    let I := Lam.Erase.Input.ofProgram art.src art.checked
    I.hasArray = true ∧ I.arrayPinsOkB = true ∧ I.wordUnboxAtB .w8 = true ∧
    I.unboxesAt0B ids.baMk 1 = true ∧ I.known.arrayMk = some ids.arrMk ∧
    I.known.listNil = some ids.listNil ∧ I.known.listCons = some ids.listCons := by
  unfold Exe.byteArrLayoutOk at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Unpack `Exe.byteListLayoutOk` into `nilInfo` and `consInfo` with all fields needed by
`bytesListEntry_sim_fir` and `arrVR_anfByteList`. -/
theorem byteListLayoutOk_ctors {art : Recheck.Artifact} {ids : Exe.ByteArrayIds}
    (h : Exe.byteListLayoutOk art ids = true) :
    ∃ nilInfo consInfo : Fir.CtorInfo,
      Fir.CtorInfo.ofKey art.cfg.ctors (.src ids.listNil) = some nilInfo ∧
      Fir.CtorInfo.ofKey art.cfg.ctors (.src ids.listCons) = some consInfo ∧
      nilInfo.key = .src ids.listNil ∧
      Rt.Lower.isNatKey (Rt.Lower.tables art.cfg) nilInfo.key = false ∧
      nilInfo.tag = 0 ∧ nilInfo.arity = 0 ∧ nilInfo.fieldless = true ∧
      consInfo.key = .src ids.listCons ∧
      Rt.Lower.isNatKey (Rt.Lower.tables art.cfg) consInfo.key = false ∧
      consInfo.tag = 1 ∧ consInfo.arity = 2 ∧ consInfo.fieldless = false ∧
      consInfo.nobj = 2 ∧ consInfo.nscalar = 0 ∧
      consInfo.fieldKinds = List.replicate 2 .shared := by
  unfold Exe.byteListLayoutOk at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hm := h.2
  cases hdn : art.src.decl? ids.listNil with
  | none => simp [hdn] at hm
  | some dn =>
    cases dn with
    | ctor _ _ _ _ _ nfN _ =>
      cases nfN with
      | succ _ => simp [hdn] at hm
      | zero =>
        cases hdc : art.src.decl? ids.listCons with
        | none => simp [hdn, hdc] at hm
        | some dc =>
          cases dc with
          | ctor _ _ _ _ _ nfC _ =>
            match nfC with
            | 0 | 1 | _ + 3 => simp [hdn, hdc] at hm
            | 2 =>
              simp only [hdn, hdc, Bool.and_eq_true] at hm
              have hct := hm.2
              cases hkn : Fir.CtorInfo.ofKey art.cfg.ctors (.src ids.listNil) with
              | none => simp [hkn] at hct
              | some nilInfo =>
                cases hkc : Fir.CtorInfo.ofKey art.cfg.ctors (.src ids.listCons) with
                | none => simp [hkn, hkc] at hct
                | some consInfo =>
                  simp only [hkn, hkc, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hct
                  obtain ⟨⟨⟨⟨⟨⟨⟨hnTag, hnAr⟩, hnFl⟩, hnNat⟩, hcTag⟩, hcAr⟩, hcFl⟩, hcNat⟩ := hct
                  obtain ⟨hnKey, -, -, -⟩ := ctorInfo_ofKey_fields hkn
                  obtain ⟨hcKey, hcNobj, hcNsc, hcFk⟩ := ctorInfo_ofKey_fields hkc
                  exact ⟨nilInfo, consInfo, rfl, rfl, hnKey, by rw [hnKey]; exact hnNat,
                    hnTag, hnAr, hnFl, hcKey, by rw [hcKey]; exact hcNat,
                    hcTag, hcAr, hcFl, by omega, hcNsc, by rw [hcFk, hcAr]⟩
          | _ => simp [hdn, hdc] at hm
    | _ => simp [hdn] at hm

/-- Lift a `Lir.eval { prog' with main := entryFn }` simulation (over `ViewedArrFirRel`)
through `cx_init`, `layList`, and `Backend.call_sim_export` into `X86.Exe.Bytes.callBytes`
for `RcReplay.runUnifiedBytes`. -/
private theorem callBytes_of_entry_sim {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : ListLayout} {a : Artifact} (h : runUnifiedBytes cfg P c ll = .ok a)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {rootFn : Lir.FunId} {sym : String}
    (hr0 : a.front.lowered.roots[0]? = some (rootFn, sym))
    {prog' : Lir.Program} {entryFn : Lir.FunId}
    (hw : wrapBytesProgram a.front = some (prog', entryFn))
    {bs : List UInt8}
    {cFir : Nat → Result Fir.Val}
    (hEntry : ∀ {mem0 : Memory} {base limit : Word} {bytes' : Word → UInt8} {w : Word},
      Rt.Rc.Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem0 (fun _ => 0)
        D.ctx base base limit [] (fun _ => []) →
      limit.toNat - base.toNat ≤ D.size.toNat →
      layList D mem0.bytes bs = some (bytes', w) →
      ∃ clockMap,
        Sim (fun logical out => ViewedArrFirRel a.front 0 logical
            (({ fn := rootFn, params := 1, ty := a.front.tys 0 } : Rt.Entry).observe
              (D.size.toNat / 8) out.1 out.2))
          clockMap
          cFir
          (fun k => Lir.eval { prog' with main := entryFn } k [w]
            ⟨bytes', mem0.readable, mem0.writable⟩ D.ctx)) :
    ∃ clockMap,
      Sim (ViewedArrFirRel a.front 0) clockMap
        cFir
        (fun k => callBytes (a.linkedAt D s) (rootOf a 0 rootFn sym) bs k) := by
  obtain ⟨hf, prog'', entryFn', xv, xl, hw', hsel, hval, hemit, hapart⟩ := runUnifiedBytes_parts h
  rw [hw] at hw'; simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hlow := (runFrontUnified_spec hf).2.2.2.2.2.2.2.2
  obtain ⟨left, mem', base, limit, hinit0, hpost, hready0, hextent⟩ :=
    unified_init_ready_extent hlow (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  have hinit' : ∀ k, Lir.eval { prog' with main := a.front.lowered.init } k
      [D.size, D.budget] D.lirMem D.ctx = .ok ([left], mem') := fun k =>
    (wrapBytesProgram_eval_transfer hw a.front.lowered.init k [D.size, D.budget] D.lirMem D.ctx
      (by rw [hinit0 k]; simp)).trans (hinit0 k)
  obtain ⟨⟨initF, hinitF, hinitC, hinitP⟩, ⟨entryF, hEntryF, hEntryC, hEntryP⟩,
    -, -, hneI, hneD, hneID⟩ := wrapBytes_init_entry_funcs hf hw hr0
  obtain ⟨xi, hxi, hxic, _⟩ := Backend.xl_func hsel hval hinitF
  obtain ⟨xf, hxf, hxfc, _⟩ := Backend.xl_func hsel hval hEntryF
  let bcfg := { emittedConfigUnified cfg a.front c.base with reps := a.front.repsBytes entryFn }
  have hv' : Xv.Validate.run bcfg.env xv c.base.alloc = .ok xl := hval
  have hrepsInit : mainReps { xl with main := a.front.lowered.init } bcfg.reps = [.word, .word] := by
    simp only [mainReps, hxi, Xv.Stacking.exportReps, bcfg, repsBytes_init a.front entryFn hneI hneID,
      Option.getD_some]
  have hrepsEntry : mainReps { xl with main := entryFn } bcfg.reps = [.word] := by
    simp only [mainReps, hxf, Xv.Stacking.exportReps, bcfg, repsBytes_entry a.front entryFn hneI hneD,
      Option.getD_some]
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret
      [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by rw [hrepsInit]; rfl
      fit := by rw [hrepsInit]; exact X86.Driver.argsFit_words _ }
  have hsim₀ := Backend.call_sim_export hsel hv' hemit hapart hxi (hxic.trans hinitC)
    [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret D.flags hinv₀ hD.retOut
  cases hlay : layList D mem'.bytes bs with
  | none =>
    obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
    generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      refine ⟨id, sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := fl) ?_⟩
      show ((a.linked D).initCall k₀).bind _ = .resource fl
      rw [hb₀]; rfl
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      refine ⟨id, sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := .heap) ?_⟩
      show ((a.linked D).initCall k₀).bind _ = .resource .heap
      rw [hb₀, Result.bind_ok]
      dsimp only [Artifact.linkedAt, Artifact.linked]
      rw [hlay₀]
  | some p =>
    obtain ⟨bytes', w⟩ := p
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    obtain ⟨cm, hSimFirLir⟩ := hEntry hready0 hextent hlay
    have hctxLo : 64 ≤ D.ctx.toNat := driver_ctx_ge_64 hD
    have hBudgetEq := (Rt.Rc.Proof.layList_rc_init (D := D) rfl hctxLo hready0 hlay).2.2.2.2.2.2.2.2.2
    let entry : Rt.Entry := { fn := rootFn, params := 1, ty := a.front.tys 0 }
    let fCont : (Word × Memory) → Nat → Result (Option Obs) := fun v₀ k =>
      match layList D v₀.2.bytes bs with
      | none => .resource .heap
      | some (bytes_m, w_m) =>
        (rootCallWords (a.linkedAt D s) (rootOf a 0 rootFn sym) [w_m] bytes_m k).map fun v' =>
          (a.linked D).observe (rootOf a 0 rootFn sym) v'.1 v'.2
    have hmonoCont : ∀ v₀, ClockMono (fCont v₀) := fun v₀ => by
      dsimp only [fCont]
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hSimBack : Sim Eq (fun k => (a.blocks + 1) * (2 * k + 1))
        (fun k => (Lir.eval { prog' with main := a.front.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx).map fun r' =>
              entry.observe (D.size.toNat / 8) r'.1 r'.2)
        (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) := by
      refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmonoCont fun ⟨wv, m⟩ hlift => ?_
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → m.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hcongr := layList_congr_inLir hD hag bs
      have hnotNone : layList D m.bytes bs ≠ none := fun hnn => by
        rw [hcongr.1.mp hnn] at hlay; cases hlay
      cases hlaym : layList D m.bytes bs with
      | none => exact absurd hlaym hnotNone
      | some pm =>
        obtain ⟨bytes_m, w_m⟩ := pm
        obtain ⟨hwEq, hbytesEq⟩ := hcongr.2 bytes_m bytes' w_m w hlaym hlay
        subst hwEq
        have hbase : Xv.Stacking.Proof.EntryBase ((D.withSite s).core [w_m] bytes_m) (D.withSite s).ret
            mem'' (D.withSite s).ctx := by
          have hr' : mem''.readable = (D.withSite s).inLir := hpost.readable
          have hw' : mem''.writable = (D.withSite s).inLir := hpost.writable
          refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
            (fun x hx => (hbytesEq x hx).symm)
          show bytes_m (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
          have hin48 : D.inLir (D.ctx - 48 + UInt64.ofNat i) = true := by
            show D.lirMem.readable (D.ctx - 48 + UInt64.ofNat i) = true
            rw [← hpost.readable]; exact hpost.budget.readable i hi
          rw [hbytesEq _ hin48]
          have hlt24 : (D.ctx - 48 + UInt64.ofNat i).toNat < D.region.toNat + 24 := by
            have hlo := hD.minSize
            have hfit := hD.below
            have hctxNat : D.ctx.toNat = D.region.toNat + 64 := by
              show (D.region + 64).toNat = D.region.toNat + 64
              rw [UInt64.toNat_add, show (64 : Word).toNat = 64 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hsub : (D.ctx - 48).toNat = D.ctx.toNat - 48 :=
              Rt.Proof.ctx_sub_toNat (by omega) (by decide)
            have hadd : (D.ctx - 48 + UInt64.ofNat i).toNat = (D.ctx - 48).toNat + i := by
              rw [UInt64.toNat_add]
              change ((D.ctx - 48).toNat + i % 2 ^ 64) % 2 ^ 64 = (D.ctx - 48).toNat + i
              rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), hsub, Nat.mod_eq_of_lt (by omega)]
            omega
          exact (hBudgetEq _ hlt24).trans (hpost.budget.bytes i hi)
        have hinv : EntryInv { xl with main := entryFn } bcfg.reps ((D.withSite s).core [w_m] bytes_m)
            (D.withSite s).ret [w_m] mem'' D.ctx :=
          { toEntryBase := hbase
            args := by rw [hrepsEntry, wrapperArgs_one_word]
            fit := by rw [hrepsEntry]; exact argsFit_one_word _ }
        have hsim₁ := (Backend.call_sim_export hsel hv' hemit hapart hxf (hxfc.trans hEntryC)
            [w_m] mem'' D.ctx _ (D.withSite s).base (D.withSite s).ret (D.withSite s).flags
            hinv hsite.retOut).and_source
          (P := fun v => Lir.SamePerms mem'' v.2) fun k v hk => Lir.eval_perms hk
        refine (hsim₁.map_eq (g₁ := fun r' => entry.observe (D.size.toNat / 8) r'.1 r'.2)
          (g₂ := fun v' => (a.linked D).observe (rootOf a 0 rootFn sym) v'.1 v'.2) fun v₁ w₁ hvw => ?_).ofEq
          (fun _ => rfl) (fun k => by simp only [fCont, hlaym]; rfl)
        obtain ⟨hlift₁, hperm₁⟩ := hvw
        have hperm' : Lir.SamePerms D.lirMem v₁.2 :=
          ⟨hperm₁.1.trans hpost.readable, hperm₁.2.trans hpost.writable⟩
        exact observe_eq (e := entry) (r := rootOf a 0 rootFn sym) rfl (a.linked D) rfl hlift₁ hperm'
    have hFirObs : Sim (ViewedArrFirRel a.front 0) cm
        cFir
        (fun k => (Lir.eval { prog' with main := a.front.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx).map fun r' =>
              entry.observe (D.size.toNat / 8) r'.1 r'.2) :=
      (hSimFirLir.map_right fun r' => entry.observe (D.size.toNat / 8) r'.1 r'.2).mono
        (fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1) |>.ofEq (fun _ => rfl) (fun k => by rw [hinit' k, Result.bind_ok])
    have hCallBytesMono : ClockMono (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) :=
      ClockMono.bind (call_mono _ _ _ _ _) hmonoCont
    have hcomp := (hFirObs.comp hCallBytesMono hSimBack).mono (R' := ViewedArrFirRel a.front 0)
      fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1
    exact ⟨_, Sim.ofEq hcomp (fun _ => rfl) (fun _ => rfl)⟩

/-- **End-to-end plain-RC unified `--stdin` soundness (`RcReplay.runUnifiedBytes`)**:
covers BOTH native-array programs (`a.front.fir.hasArrPrim = true`, `Exe.byteArrLayoutOk`)
and array-free programs (`a.front.fir.hasArrPrim = false`, `Exe.byteListLayoutOk`). -/
theorem soundUnified_bytes_at {cfg : Config} {P : Src.Program} {c : Cert} {ll : ListLayout}
    {a : Artifact} (h : runUnifiedBytes cfg P c ll = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    {art : Recheck.Artifact}
    (hsrcEq : art.src = a.front.src) (hchEq : art.checked = a.front.checked)
    (hcfgEq : art.cfg = a.front.cfg.base)
    (hlay : (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk art ids
      else Exe.byteListLayoutOk art ids) = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.front.src ids pArr pList bs = some vBa ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (rootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (srcObsFront a.front v))
        (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, prog', entryFn, _, _, hw, -, -, -, -⟩ := runUnifiedBytes_parts h
  obtain ⟨fn, sym, hsrc0, hlow0, -, -, hanf0, hparams, -, hlinked0⟩ := runUnifiedBytes_head_root h hhead
  obtain ⟨hrp1, _⟩ := rootByteArrayIds?_spec hids
  have hcfgP1 : cfgParams a.front.cfg.base fn = 1 := hparams.symm.trans hrp1
  have hctxLo : 64 ≤ D.ctx.toNat := driver_ctx_ge_64 hD
  cases harr : a.front.fir.hasArrPrim with
  | true =>
    simp only [harr, ↓reduceIte] at hlay
    obtain ⟨hHA, hPins, hW8, hBa, hArrP, hNilP, hConsP⟩ := byteArrLayoutOk_unpack hlay
    rw [hsrcEq, hchEq] at hHA hPins hW8 hBa hArrP hNilP hConsP
    have hVba0 := srcByteArray?_vr_arr (G := fun _ _ => False) hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    obtain ⟨vBa, hvBa, -⟩ := hVba0
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.front.src a.front.checked) G
        vBa (Anf.lamOfFO (anfByteArr bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G) hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'
      rw [lamOfFO_anfByteArr]; exact hvr'
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := src_fir_bytes_unified hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteArr bs) hvrAll (arrVR_anfByteArr a.front.anf bs)
    obtain ⟨cm, hSimBack⟩ := callBytes_of_entry_sim h hD hsite hlow0 hw (bs := bs)
      (cFir := fun k => Fir.run a.front.fir k fn [firByteArr bs]) fun hready0 hextent hlayBs =>
      bytesArrEntry_sim_fir hf harr hw hlow0 hsf hsf1 rfl hctxLo hready0 hextent hlayBs
    have hFirX86 : Behaviour.Refines (ViewedArrFirRel a.front 0)
        (behaviour fun k => Fir.run a.front.fir k fn [firByteArr bs])
        (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) :=
      hSimBack.refines (Fir.run_mono a.front.fir fn [firByteArr bs]) (callBytes_mono _ _ _)
    exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0, compose_source_viewed hSrcFir hFirX86⟩
  | false =>
    simp only [harr, Bool.false_eq_true, ↓reduceIte] at hlay
    obtain ⟨nilInfo, consInfo, hNilK, hConsK, hNilKey, hNilNN, hNilTag, hNilAr, hNilFl,
      hConsKey, hConsNN, hConsTag, hConsAr, hConsFl, hConsNobj, hConsNsc, hConsFk⟩ :=
      byteListLayoutOk_ctors hlay
    rw [hcfgEq] at hNilK hConsK hNilNN hConsNN
    obtain ⟨_, _, _, ⟨rawFir, hfir, hopt⟩, _, hgen, _, _, _⟩ := runFrontUnified_spec hf
    have hctorsEq : a.front.cfg.base.ctors = a.front.anf.ctors := by
      rw [Cfg.Rc.generate_ctors hgen, ← hopt, Own.Plain.FirOpt.run_ctors,
        (Fir.Proof.lowerArr_fields hfir).2.2.1]
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr (G := fun _ _ => False) hlay pArr pList bs
    rw [hsrcEq] at hvBa
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.front.src a.front.checked) G
        vBa (Anf.lamOfFO (anfByteList ids bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr (G := G) hlay pArr pList bs
      rw [hsrcEq] at hvBa'
      rw [hvBa] at hvBa'; cases hvBa'
      rw [hsrcEq, hchEq] at hvr'
      rw [lamOfFO_anfByteList]; exact hvr'
    have harrVR := arrVR_anfByteList (hctorsEq ▸ hNilK) hNilAr (hctorsEq ▸ hConsK) hConsAr bs
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := src_fir_bytes_unified hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteList ids bs) hvrAll harrVR
    obtain ⟨cm, hSimBack⟩ := callBytes_of_entry_sim h hD hsite hlow0 hw (bs := bs)
      (cFir := fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
      fun hready0 hextent hlayBs =>
      bytesListEntry_sim_fir hf harr hw hlow0 hsf hsf1
        (hNilKey.symm ▸ hNilK) hNilNN hNilTag hNilAr hNilFl
        (hConsKey.symm ▸ hConsK) hConsNN hConsTag hConsAr hConsFl hConsNobj hConsNsc hConsFk
        (by rw [hNilKey]; exact fun h => Key.CtorKey.noConfusion h)
        (by rw [hConsKey]; exact fun h => Key.CtorKey.noConfusion h)
        rfl hctxLo hready0 hextent hlayBs
    have hFirX86 : Behaviour.Refines (ViewedArrFirRel a.front 0)
        (behaviour fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
        (behaviour fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) :=
      hSimBack.refines (Fir.run_mono a.front.fir fn [firByteList nilInfo consInfo bs])
        (callBytes_mono _ _ _)
    exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0, compose_source_viewed hSrcFir hFirX86⟩

/-- **Algebraic plain-RC `--stdin` soundness (`RcReplay.runRawFullBytes`)**: 1-line corollary
of `soundUnified_bytes_at` via `runRawFullBytes_to_runUnifiedBytes`. -/
theorem soundRawFull_bytes_at {cfg : Config} {P : Src.Program} {c : RcRawCert}
    {rf : RawFull} (h : runRawFullBytes cfg P c = .ok rf)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : rf.artifact.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? rf.artifact.front.src r = some ids)
    (hlay : (if rf.artifact.front.fir.hasArrPrim then Exe.byteArrLayoutOk rf.toRecheckArtifact ids
      else Exe.byteListLayoutOk rf.toRecheckArtifact ids) = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok rf.artifact.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok rf.artifact.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      rf.artifact.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? rf.artifact.front.src ids pArr pList bs = some vBa ∧
      rf.artifact.front.lowered.roots[0]? = some (fn, sym) ∧
      rf.artifact.linkedRoots[0]? = some (rootOf rf.artifact 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run rf.artifact.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult rf.artifact.front.view 0 (srcObsFront rf.artifact.front v))
        (behaviour fun k => callBytes (rf.artifact.linkedAt D s) (rootOf rf.artifact 0 fn sym) bs k) :=
  soundUnified_bytes_at (runRawFullBytes_to_runUnifiedBytes h).1 hhead hids rfl rfl rfl hlay
    hD hsite pArr pList bs

end RcReplay

/-! ## Section 2: Zero-RC / Immortal `--opt --stdin` Soundness (`OptReplay.soundOpt_bytes_at`) -/

namespace OptReplay

open IxCC.Recheck.RcReplay (wrapBytesProgram driver_ctx_ge_64 byteArrLayoutOk_unpack
  byteListLayoutOk_ctors)

/-- Linked root descriptor for `OptArtifact` at root index `r`. -/
def optBytesRootOf (a : OptArtifact) (r fn : Nat) (sym : String) : X86.Linked.Root :=
  { symbol := sym, params := Recheck.cfgParams a.front.cfg fn, ty := a.front.tys r }

private def optBytesEntryOf (a : OptArtifact) (r fn : Nat) : Rt.Entry :=
  { fn, params := Recheck.cfgParams a.front.cfg fn, ty := a.front.tys r }

theorem runOptBytes_parts {cfg : Config} {P : Src.Program} {cert : OptReplayCert} {a : OptArtifact}
    (h : runOptBytes cfg P cert = .ok a) :
    Recheck.runLir cfg P cert.base = .ok a.front ∧
    checkOptCert (Lir.Opt.run a.front.lowered.program) cert.optLir cert.optPlan = .ok a.optLir ∧
    Xv.Select.select a.optLir = .ok a.xv ∧
    Xv.Validate.run (Recheck.replayEnv cfg cert.base) a.xv cert.base.alloc = .ok a.xl ∧
    Backend.emit a.xl (optBackendConfigBytes cfg a.front cert.base) = .ok a.backend ∧
    Backend.SymbolsApart a.backend ∧
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.exports.zip a.front.lowered.roots))) := by
  unfold runOptBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : Recheck.runLir cfg P cert.base with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : checkOptCert (Lir.Opt.run f.lowered.program) cert.optLir cert.optPlan with
    | error e => simp [ho] at h
    | ok optLir =>
      simp only [ho] at h
      cases hs : Xv.Select.select optLir with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (Recheck.replayEnv cfg cert.base) xv cert.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv cert.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (optBackendConfigBytes cfg f cert.base) with
            | error e => simp [hl] at h
            | ok tup =>
              obtain ⟨stacked, program, exports⟩ := tup
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports (optProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  refine ⟨rfl, ho, hs, ?_, ?_, ?_, rfl⟩
                  · unfold Xv.Validate.run; rw [hv]; exact ha
                  · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                      unfold Recheck.checkSymbols at hsym
                      unfold Backend.checkSymbols
                      split at hsym
                      · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                      · cases hsym
                    exact Backend.emit_of_lay_finish rfl hl hsym' hfin
                  · have hnd := Recheck.checkSymbols_ok hsym
                    have hst := Recheck.finish_stacked hfin
                    show (backend.stacked.exports.map (·.symbol)).Nodup
                    rw [hst]; exact hnd

theorem runOptBytes_head_root {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOptBytes cfg P cert = .ok a)
    {r : Root} (hhead : a.roots.head? = some r) :
    ∃ fn sym,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.front.cfg.exports[0]? = some fn ∧
      a.front.fir.exports[0]? = some fn ∧
      a.front.anf.roots[0]? = some fn ∧
      r.params = cfgParams a.front.cfg fn ∧
      r.symbol = sym ∧
      a.linkedRoots[0]? = some (optBytesRootOf a 0 fn sym) := by
  obtain ⟨hf, -, -, -, -, -, hroots⟩ := runOptBytes_parts h
  obtain ⟨-, -, -, hfir, hown, hcfg, -, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold rootsOf at hhead
  cases hsr : a.front.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hlr : a.front.lowered.roots with
    | nil => simp [hsr, hlr] at hhead
    | cons q0 lrRest =>
      obtain ⟨addr0, const0⟩ := p0
      obtain ⟨fn, sym⟩ := q0
      have hcfgExp : a.front.cfg.exports[0]? = some fn := by
        rw [← hshape.2, hlr]; rfl
      cases hce : a.front.cfg.exports with
      | nil => simp [hce] at hcfgExp
      | cons e0 ceRest =>
        rw [hce, List.getElem?_cons_zero, Option.some.injEq] at hcfgExp
        subst e0
        simp only [hsr, hlr, hce, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        have hcfgExp' : a.front.cfg.exports[0]? = some fn := by simp [hce]
        have hfirExp : a.front.fir.exports[0]? = some fn := by
          have : a.front.cfg.exports = a.front.fir.exports := by rw [hcfg, hown]; rfl
          rw [← this]; exact hcfgExp'
        have hanfR : a.front.anf.roots[0]? = some fn := by
          have : a.front.fir.exports = a.front.anf.roots := (Fir.Proof.lower_fields hfir).2.1
          rw [← this]; exact hfirExp
        have hlinked : a.linkedRoots[0]? = some (optBytesRootOf a 0 fn sym) := by
          unfold OptArtifact.linkedRoots
          rw [hlr]
          simp only [List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Option.some.injEq]
          unfold optBytesRootOf Recheck.Front.tys
          rw [hsr]
        exact ⟨fn, sym, rfl, rfl, rfl, hfirExp, hanfR, rfl, rfl, hlinked⟩

private theorem refines_view_opt {c₁ c₂ : Nat → Result (Option Obs)}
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

/-- Backend byte-input simulation for `OptReplay.runOptBytes` (`Fir` → x86-64 `callBytes`). -/
theorem callBytes_sim_fir_opt {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOptBytes cfg P cert = .ok a)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {fn : Nat} {sym : String} (hr : a.front.lowered.roots[0]? = some (fn, sym))
    {nilInfo consInfo : Fir.CtorInfo}
    (hNilOk : CtorOk (Rt.Lower.tables a.front.cfg) nilInfo) (hNilTag : nilInfo.tag = 0)
    (hNilFl : nilInfo.fieldless = true)
    (hConsOk : CtorOk (Rt.Lower.tables a.front.cfg) consInfo) (hConsTag : consInfo.tag = 1)
    (hConsAr : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    (bs : List UInt8) :
    Sim Eq (fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)) + 1)
      (fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv))
      (fun k => callBytes (a.linkedAt D s) (optBytesRootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, ho, hs, hv, he, hapart, -⟩ := runOptBytes_parts h
  obtain ⟨-, -, -, hfir, hown, hcfg, hsw, hlow⟩ := Recheck.runLir_spec hf
  have hshape := Rt.lower_shape hlow
  have hinitF := Rt.lower_cxInit hlow
  rw [← hshape.1] at hinitF
  have hinitLt : a.front.lowered.init < a.front.lowered.program.funcs.size :=
    (Array.getElem?_eq_some_iff.1 hinitF).1
  have hexMem : fn ∈ a.front.cfg.exports := by
    rw [← hshape.2]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? hr, rfl⟩
  have hfnLtCfg := Recheck.runLir_exports_lt hf fn hexMem
  obtain ⟨fd, F, hfd, hF, hFconv, hFpar⟩ := Rt.Proof.lower_root_func hlow hr hfnLtCfg
  have hfnLt : fn < a.front.lowered.program.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  have hfnNeInit : fn ≠ a.front.lowered.init := by rw [hshape.1]; exact Nat.ne_of_lt hfnLtCfg
  obtain ⟨Gi, hGi, hGiconv, _, -⟩ := checkOptCert_run_func ho hinitF
  obtain ⟨xi, hxi, hxic, _⟩ := Backend.xl_func hs hv hGi
  obtain ⟨Gf, hGf, hGfconv, _, -⟩ := checkOptCert_run_func ho hF
  obtain ⟨xf, hxf, hxfc, _⟩ := Backend.xl_func hs hv hGf
  obtain ⟨left, mem', hinit, hpost, -⟩ :=
    Rt.init_correct_checked_lir hlow hsw (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  let bcfg := optBackendConfigBytes cfg a.front cert.base
  have hv' : Xv.Validate.run bcfg.env a.xv cert.base.alloc = .ok a.xl := hv
  have hinit' : ∀ k, Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k
      [D.size, D.budget] D.lirMem D.ctx = .ok ([left], mem') := by rw [hshape.1]; exact hinit
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret
      [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := a.front.lowered.init } a.front.lowered.repsBytes) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.repsBytes, beq_self_eq_true, ite_true, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := a.front.lowered.init } a.front.lowered.repsBytes) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.repsBytes, beq_self_eq_true, ite_true, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt_run (isa := none) ho hinitLt hs hv' he hapart hxi (hxic.trans hGiconv)
    [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret D.flags hinv₀ hD.retOut
  have hreps : mainReps { a.xl with main := fn } bcfg.reps = [.word] := by
    show mainReps { a.xl with main := fn } a.front.lowered.repsBytes = [.word]
    have hhead : a.front.lowered.roots.head? = some (fn, sym) := by
      rw [List.head?_eq_getElem?]; exact hr
    simp only [mainReps, hxf, Xv.Stacking.exportReps, Rt.Lowered.repsBytes,
      beq_false_of_ne hfnNeInit, Bool.false_eq_true, ↓reduceIte, hhead, beq_self_eq_true, Option.getD_some]
  cases hlay : layList D mem'.bytes bs with
  | none =>
    obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
    generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      refine sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := fl) ?_
      show ((a.linked D).initCall k₀).bind _ = .resource fl
      rw [hb₀]; rfl
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      refine sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := .heap) ?_
      show ((a.linked D).initCall k₀).bind _ = .resource .heap
      rw [hb₀, Result.bind_ok]
      dsimp only [OptArtifact.linkedAt, OptArtifact.linked]
      rw [hlay₀]
  | some p =>
    obtain ⟨bytes', w⟩ := p
    obtain ⟨H, Pw, v, bump', limit, hImm, hDen, hVal, hHeap, hBudget⟩ :=
      layList_heapAt hNilOk hNilTag hNilFl hConsOk hConsTag hConsAr hConsFl hD hpost hlay
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    have hbools : Own.Proof.BoolsOk a.front.fir := Cfg.Proof.bools_of_lower hfir
    have hgood : Cfg.Proof.Good a.front.own := by rw [hown]; exact Cfg.Proof.immortal_good hfir
    have hSimOwn : Sim (Own.ImmRes H) id
        (fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Own.run .immortal a.front.own k fn [v] H) := by
      rw [hown]; exact Own.immortal_refines hbools fn hImm (.cons hDen .nil)
    have hSimCfg : Sim Eq id
        (fun k => Own.run .immortal a.front.own k fn [v] H)
        (fun k => Cfg.run .immortal a.front.cfg k fn [v] H) := by
      rw [hcfg]; exact Cfg.lower_correct hgood fn [v] H
    have hCfgOrd : Cfg.Ordered a.front.cfg := by rw [hcfg]; exact Cfg.Proof.lower_ordered _
    have hSimFirCfg : Sim (fun fv p => Fir.obsV fv = Own.obsV p) id
        (fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Cfg.run .immortal a.front.cfg k fn [v] H) :=
      (hSimOwn.comp (Cfg.run_mono .immortal hCfgOrd fn [v] H) hSimCfg).mono fun fv p ⟨p', hp', heq⟩ => by
        subst heq; exact (Own.obsV_den hp'.1).symm
    have hSimLir0 : Sim (Rt.Proof.Res a.front.cfg D.ctx) (· + 1)
        (fun k => Cfg.run .immortal a.front.cfg k fn [v] H)
        (fun k => Lir.eval { a.front.lowered.program with main := fn } k [w] mem'' D.ctx) :=
      Rt.lower_correct_checked hlow hsw (.cons hVal .nil) ⟨bump', limit, hHeap⟩
    have hSimFirLir : Sim (fun fv r =>
          ∃ p, Fir.obsV fv = Own.obsV p ∧ Rt.Proof.Res a.front.cfg D.ctx p r)
        (· + 1)
        (fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Lir.eval { a.front.lowered.program with main := fn } k [w] mem'' D.ctx) :=
      (hSimFirCfg.comp (Lir.eval_mono _ [w] mem'' D.ctx) hSimLir0).mono fun fv r ⟨p, h1, h2⟩ => ⟨p, h1, h2⟩
    let fCont : (Word × Memory) → Nat → Result (Option Obs) := fun v₀ k =>
      match layList D v₀.2.bytes bs with
      | none => .resource .heap
      | some (bytes_m, w_m) =>
        (rootCallWords (a.linkedAt D s) (optBytesRootOf a 0 fn sym) [w_m] bytes_m k).map fun v' =>
          (a.linked D).observe (optBytesRootOf a 0 fn sym) v'.1 v'.2
    have hmonoCont : ∀ v₀, ClockMono (fCont v₀) := fun v₀ => by
      dsimp only [fCont]
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hSimBack : Sim Eq (fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)))
        (fun k => (Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k
          [D.size, D.budget] D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { a.front.lowered.program with main := fn } k [w] mem'' D.ctx).map fun r' =>
              (optBytesEntryOf a 0 fn).observe (model D).fuel r'.1 r'.2)
        (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) := by
      refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmonoCont fun ⟨wv, m⟩ hlift => ?_
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → m.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hcongr := layList_congr_inLir hD hag bs
      have hnotNone : layList D m.bytes bs ≠ none := fun hnn => by
        rw [hcongr.1.mp hnn] at hlay; cases hlay
      cases hlaym : layList D m.bytes bs with
      | none => exact absurd hlaym hnotNone
      | some pm =>
        obtain ⟨bytes_m, w_m⟩ := pm
        obtain ⟨hwEq, hbytesEq⟩ := hcongr.2 bytes_m bytes' w_m w hlaym hlay
        subst hwEq
        have hbase : Xv.Stacking.Proof.EntryBase ((D.withSite s).core [w_m] bytes_m) (D.withSite s).ret
            mem'' (D.withSite s).ctx := by
          have hr' : mem''.readable = (D.withSite s).inLir := hpost.readable
          have hw' : mem''.writable = (D.withSite s).inLir := hpost.writable
          refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
            (fun x hx => (hbytesEq x hx).symm)
          show bytes_m (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
          have hin48 : D.inLir (D.ctx - 48 + UInt64.ofNat i) = true := by
            show D.lirMem.readable (D.ctx - 48 + UInt64.ofNat i) = true
            rw [← hpost.readable]; exact hpost.budget.readable i hi
          rw [hbytesEq _ hin48]
          exact hBudget i hi
        have hinv : EntryInv { a.xl with main := fn } bcfg.reps ((D.withSite s).core [w_m] bytes_m)
            (D.withSite s).ret [w_m] mem'' D.ctx :=
          { toEntryBase := hbase
            args := by rw [hreps, wrapperArgs_one_word]
            fit := by rw [hreps]; exact argsFit_one_word _ }
        have hsim₁ := (call_sim_export_opt_run (isa := none) ho hfnLt hs hv' he hapart hxf
            (hxfc.trans (hGfconv.trans hFconv)) [w_m] mem'' D.ctx _ (D.withSite s).base
            (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
          (P := fun v => Lir.SamePerms mem'' v.2) fun k v hk => Lir.eval_perms hk
        refine (hsim₁.map_eq (g₁ := fun r' => (optBytesEntryOf a 0 fn).observe (model D).fuel r'.1 r'.2)
          (g₂ := fun v' => (a.linked D).observe (optBytesRootOf a 0 fn sym) v'.1 v'.2) fun v₁ w₁ hvw => ?_).ofEq
          (fun _ => rfl) (fun k => by simp only [fCont, hlaym]; rfl)
        obtain ⟨hlift₁, hperm₁⟩ := hvw
        have hperm' : Lir.SamePerms D.lirMem v₁.2 :=
          ⟨hperm₁.1.trans hpost.readable, hperm₁.2.trans hpost.writable⟩
        exact observe_eq rfl (a.linked D) rfl hlift₁ hperm'
    have hSimFirObs : Sim Eq (· + 1)
        (fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
          Sem.viewResult a.front.view 0 (Fir.obsV fv))
        (fun k => (Lir.eval { a.front.lowered.program with main := a.front.lowered.init } k
          [D.size, D.budget] D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { a.front.lowered.program with main := fn } k [w] mem'' D.ctx).map fun r' =>
              (optBytesEntryOf a 0 fn).observe (model D).fuel r'.1 r'.2) := by
      have hmap := hSimFirLir.map_right fun r' => (optBytesEntryOf a 0 fn).observe (model D).fuel r'.1 r'.2
      refine Sim.ofEq (hmap.bind_left ?_ fun _ => Sem.viewResult_ne_timeout _ _ _)
        (fun _ => rfl) (fun k => by rw [hinit' k, Result.bind_ok])
      intro fv o ⟨r', ⟨p, hobs, hres⟩, ho'⟩
      subst ho'
      unfold Sem.viewResult
      cases hview : a.front.view 0 (Fir.obsV fv) with
      | none => exact .stuck
      | some o' =>
        rw [hobs] at hview
        have hvo := Rt.view_observe (C := a.front.cfg) (ctx := D.ctx) (tys := a.front.tys) (r := 0)
          fn (cfgParams a.front.cfg fn) (model D).fuel hres hview
        exact .ok hvo.symm
    have hCallBytesMono : ClockMono (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) :=
      ClockMono.bind (call_mono _ _ _ _ _) hmonoCont
    have hcomp := (hSimFirObs.comp hCallBytesMono hSimBack).mono (R' := Eq) fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
    exact Sim.ofEq hcomp (fun _ => rfl) (fun _ => rfl)

/-- **End-to-end zero-RC / immortal `--opt --stdin` soundness (`OptReplay.runOptBytes`)**. -/
theorem soundOpt_bytes_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {a : OptArtifact} (h : runOptBytes cfg P cert = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (hlay : Exe.byteListLayoutOk a.toRecheckArtifact ids = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.front.src ids pArr pList bs = some vBa ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (optBytesRootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (Recheck.srcObs a.toRecheckArtifact v))
        (behaviour fun k => callBytes (a.linkedAt D s) (optBytesRootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, -, -, -, -, -, -⟩ := runOptBytes_parts h
  obtain ⟨-, ⟨st, herase⟩, hanfOf, hfir, hown, hcfg, -, -⟩ := Recheck.runLir_spec hf
  have hctors : a.front.cfg.ctors = a.front.anf.ctors := Recheck.runLir_ctors hf
  obtain ⟨fn, sym, hsrc0, hlow0, -, -, hanf0, hparams, -, hlinked0⟩ := runOptBytes_head_root h hhead
  obtain ⟨hrp1, hdecl1⟩ := rootByteArrayIds?_spec hids
  obtain ⟨nilInfo, consInfo, hNilK, hConsK, hNilKey, hNilNN, hNilTag, hNilAr, hNilFl,
    hConsKey, hConsNN, hConsTag, hConsAr, hConsFl, -, -, -⟩ := byteListLayoutOk_ctors hlay
  have hNilOk : CtorOk (Rt.Lower.tables a.front.cfg) nilInfo :=
    ⟨hNilKey.symm ▸ hNilK, hNilNN, by rw [hNilTag]; decide⟩
  have hConsOk : CtorOk (Rt.Lower.tables a.front.cfg) consInfo :=
    ⟨hConsKey.symm ▸ hConsK, hConsNN, by rw [hConsTag]; decide⟩
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  obtain ⟨vBa, hvBa, hvrBa⟩ := srcByteArray?_vr (G := G) hlay pArr pList bs
  have hmap0 : (a.front.src.roots.map (·.2))[0]? = some r.const := by simp [hsrc0]
  obtain ⟨gLam, hlam0, hsimLam⟩ := forall2_getElem?_zero hF2 hmap0
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.front.src a.front.checked) G) id
      (fun k => Src.run a.front.src k r.const [vBa])
      (fun k => Lam.run a.front.lam k gLam [lamByteList ids bs]) :=
    hsimLam [vBa] [lamByteList ids bs] (.cons hvrBa .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.front.src k r.const [vBa]).map (Recheck.srcObs a.toRecheckArtifact))
      (Anf.lamBehavAt a.front.lam 0 [lamByteList ids bs]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := Recheck.srcObs a.toRecheckArtifact) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ hvr => Lam.Erase.Proof.vr_obs hvr).refines
      (ClockMono.bind (Src.run_mono a.front.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := a.front.lam) gLam [lamByteList ids bs]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlam0]
    exact hbeh
  -- 2. Lam → Anf
  obtain ⟨pre, hpre, hcl⟩ := Recheck.anfOf_ok hanfOf
  obtain ⟨decl, hdecl, hclos⟩ := Recheck.closuresOf_ok hcl
  have hfo : ∀ v ∈ [anfByteList ids bs], Anf.isFirstOrderVal v = true := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv
    exact isFirstOrderVal_anfByteList ids bs
  have hLamPre : Behaviour.Refines Eq
      (Anf.lamBehavAt a.front.lam 0 [lamByteList ids bs])
      (Anf.behavAt pre 0 [anfByteList ids bs]) := by
    have := Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfByteList ids bs] hfo
    simpa [lamOfFO_anfByteList] using this
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfByteList ids bs] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨addr', c', hr', hd'⟩ := Recheck.declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf : Anf.RefinesFOAt pre a.front.anf 0 [anfByteList ids bs] :=
    Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
      [anfByteList ids bs] hfo hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.front.src k r.const [vBa]).map (Recheck.srcObs a.toRecheckArtifact))
      (Anf.behavAt a.front.anf 0 [anfByteList ids bs]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 3. Anf → Fir
  have hfirOk := Fir.Proof.lower_ok hfir
  have hfnLt : fn < a.front.anf.size := hfirOk.2.2.1 fn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hfnLt
  have hgdLen : gd.ps.length = 1 := by
    obtain ⟨fd, hfd, hfun⟩ := Fir.Proof.lower_fun hfir hgd hfnLt
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    have hflen : fd.params.length = gd.ps.length := by simp [hfp]
    have hfnOwn : fn < (Own.immortal a.front.fir).size := by
      show fn < a.front.fir.size; rw [(Fir.Proof.lower_fields hfir).1]; exact hfnLt
    have hcfgP : cfgParams a.front.cfg fn = fd.params.length := by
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
  have hFirVR : ∀ bs', Fir.Proof.VR a.front.anf (anfByteList ids bs') (firByteList nilInfo consInfo bs') := by
    intro bs'
    induction bs' with
    | nil => exact .con (hctors ▸ hNilK) .nil hNilAr.symm
    | cons b tl ih =>
      exact .con (hctors ▸ hConsK) (.cons (.lit (.nat b.toNat)) (.cons ih .nil)) (by simp [hConsAr])
  have hAnfFirSim := Fir.Proof.run_sim hfir hfnLt hgd (.cons (hFirVR bs) .nil) (by simp [hgdLen])
  have hAnfFir : Behaviour.Refines Eq
      (Anf.behavAt a.front.anf 0 [anfByteList ids bs])
      (behaviour fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).map Fir.obsV) := by
    have hbeh := (hAnfFirSim.map_eq fun _ _ hvr => Fir.Proof.vr_obs hvr).refines
      (ClockMono.bind (Anf.run_mono a.front.anf fn [anfByteList ids bs]) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono a.front.fir fn [firByteList nilInfo consInfo bs]) fun _ => ClockMono.const _)
    unfold Anf.behavAt Anf.runAt
    simp only [hanf0]
    exact hbeh
  have hSrcFir : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.front.src k r.const [vBa]).map (Recheck.srcObs a.toRecheckArtifact))
      (behaviour fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).map Fir.obsV) :=
    (hSrcAnf.trans hAnfFir).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 4. Apply `a.front.view 0`
  have hSrcFirViewed : Behaviour.Refines Eq
      (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
        Sem.viewResult a.front.view 0 (Recheck.srcObs a.toRecheckArtifact v))
      (behaviour fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv)) := by
    have hv := refines_view_opt
      (ClockMono.bind (Src.run_mono a.front.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono a.front.fir fn [firByteList nilInfo consInfo bs]) fun _ => ClockMono.const _)
      hSrcFir a.front.view 0
    have hbind : ∀ {α β γ : Type} (r : Result α) (f : α → β) (g : β → Result γ),
        (r.bind fun x => Result.ok (f x)).bind g = r.bind fun x => g (f x) := fun r f g => by cases r <;> rfl
    have heq1 : (fun k => ((Src.run a.front.src k r.const [vBa]).bind fun v => Result.ok (Recheck.srcObs a.toRecheckArtifact v)).bind
        (Sem.viewResult a.front.view 0)) =
        (fun k => (Src.run a.front.src k r.const [vBa]).bind fun v => Sem.viewResult a.front.view 0 (Recheck.srcObs a.toRecheckArtifact v)) :=
      funext fun k => hbind _ _ _
    have heq2 : (fun k => ((Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind
        fun v => Result.ok (Fir.obsV v)).bind (Sem.viewResult a.front.view 0)) =
        (fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
          Sem.viewResult a.front.view 0 (Fir.obsV fv)) :=
      funext fun k => hbind _ _ _
    rw [heq1, heq2] at hv
    exact hv
  -- 5. Fir (viewed) → X86 `callBytes` via `callBytes_sim_fir_opt`
  have hFirX86Sim := callBytes_sim_fir_opt h hD hsite hlow0
    hNilOk hNilTag hNilFl hConsOk hConsTag hConsAr hConsFl bs
  have hFirX86 : Behaviour.Refines Eq
      (behaviour fun k => (Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv))
      (behaviour fun k => callBytes (a.linkedAt D s) (optBytesRootOf a 0 fn sym) bs k) :=
    hFirX86Sim.refines
      (ClockMono.bind (Fir.run_mono a.front.fir fn [firByteList nilInfo consInfo bs]) fun _ => ClockMono.const _)
      (callBytes_mono _ _ _)
  exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0,
    (hSrcFirViewed.trans hFirX86).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2⟩

theorem runOptWithContractsBytes_runOptBytes {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {params : Nat} {a : OptArtifact} (h : runOptWithContractsBytes cfg P cert params = .ok a) :
    runOptBytes cfg P cert = .ok a := by
  unfold runOptWithContractsBytes at h
  obtain ⟨a', ha', hrest⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨_, _, hrest⟩ := Lam.ModesOk.bind_ok hrest
  split at hrest
  · cases hrest; exact ha'
  · cases hrest

/-- **`.zeroRc` `--opt --stdin` soundness (`OptReplay.runOptWithContractsBytes`)**. -/
theorem soundOptWithContracts_bytes_at {cfg : Config} {P : Src.Program} {cert : OptReplayCert}
    {params : Nat} {a : OptArtifact} (h : runOptWithContractsBytes cfg P cert params = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (hlay : Exe.byteListLayoutOk a.toRecheckArtifact ids = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.front.src ids pArr pList bs = some vBa ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (optBytesRootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (Recheck.srcObs a.toRecheckArtifact v))
        (behaviour fun k => callBytes (a.linkedAt D s) (optBytesRootOf a 0 fn sym) bs k) :=
  soundOpt_bytes_at (runOptWithContractsBytes_runOptBytes h) hhead hids hlay hD hsite pArr pList bs

/-! ## Section 3: Plain-RC `--opt --stdin` Soundness (`OptReplay.soundOptRc_bytes_at`) -/

/-- Linked root descriptor for `RcOptArtifact` at root index `r`. -/
def rcOptBytesRootOf (a : RcOptArtifact) (r fn : Nat) (sym : String) : X86.Linked.Root :=
  { symbol := sym, params := Recheck.cfgParams a.front.cfg.base fn, ty := a.front.tys r }

theorem runOptRcBytes_parts {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRcBytes cfg P cert = .ok a) :
    RcReplay.runFrontUnified cfg P cert.rc = .ok a.front ∧
    ∃ prog' entryFn,
      wrapBytesProgram a.front = some (prog', entryFn) ∧
      checkOptCert (Lir.Opt.run prog') cert.optLir cert.optPlan = .ok a.optLir ∧
      Xv.Select.select a.optLir = .ok a.xv ∧
      Xv.Validate.run (rcOptEnv cfg a.front cert.rc.base) a.xv cert.rc.base.alloc = .ok a.xl ∧
      Backend.emit a.xl (rcOptBackendConfigBytes cfg a.front entryFn cert.rc.base) = .ok a.backend ∧
      Backend.SymbolsApart a.backend ∧
      a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg.base a.front.lowered
        ((List.range a.front.src.roots.length).zip
          (a.front.src.roots.zip (a.front.cfg.base.exports.zip a.front.lowered.roots))) := by
  unfold runOptRcBytes runOptRcBytesFrom at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : RcReplay.runFrontUnified cfg P cert.rc with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapBytesProgram f with
    | none => simp [hw] at h
    | some pair =>
      obtain ⟨prog', entryFn⟩ := pair
      simp only [hw] at h
      cases ho : checkOptCert (Lir.Opt.run prog') cert.optLir cert.optPlan with
      | error e => simp [ho] at h
      | ok optLir =>
        simp only [ho] at h
        cases hs : Xv.Select.select optLir with
        | error e => simp [hs] at h
        | ok xv =>
          simp only [hs] at h
          cases hv : Xv.Validate.program (rcOptEnv cfg f cert.rc.base) xv cert.rc.base.alloc with
          | error e => simp [hv] at h
          | ok u =>
            simp only [hv] at h
            cases ha : Xv.Alloc.applyProgram xv cert.rc.base.alloc with
            | error e => simp [ha] at h
            | ok xl =>
              simp only [ha] at h
              cases hl : Backend.lay xl (rcOptBackendConfigBytes cfg f entryFn cert.rc.base) with
              | error e => simp [hl] at h
              | ok tup =>
                obtain ⟨stacked, program, exports⟩ := tup
                simp only [hl] at h
                cases hsym : Recheck.checkSymbols stacked.exports with
                | error e => simp [hsym] at h
                | ok u' =>
                  simp only [hsym] at h
                  cases hfin : Backend.finish xl.main stacked program exports (rcOptProvenance cfg f) with
                  | error e => simp [hfin] at h
                  | ok backend =>
                    simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    refine ⟨rfl, prog', entryFn, hw, ho, hs, ?_, ?_, ?_, rfl⟩
                    · unfold Xv.Validate.run; rw [hv]; exact ha
                    · have hsym' : Backend.checkSymbols stacked.exports = .ok () := by
                        unfold Recheck.checkSymbols at hsym
                        unfold Backend.checkSymbols
                        split at hsym
                        · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
                        · cases hsym
                      exact Backend.emit_of_lay_finish rfl hl hsym' hfin
                    · have hnd := Recheck.checkSymbols_ok hsym
                      have hst := Recheck.finish_stacked hfin
                      show (backend.stacked.exports.map (·.symbol)).Nodup
                      rw [hst]; exact hnd

theorem runOptRcBytes_head_root {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRcBytes cfg P cert = .ok a)
    {r : Root} (hhead : a.roots.head? = some r) :
    ∃ fn sym,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.front.cfg.base.exports[0]? = some fn ∧
      a.front.fir.exports[0]? = some fn ∧
      a.front.anf.roots[0]? = some fn ∧
      r.params = cfgParams a.front.cfg.base fn ∧
      r.symbol = sym ∧
      a.linkedRoots[0]? = some (rcOptBytesRootOf a 0 fn sym) := by
  obtain ⟨hf, _, _, _, _, _, _, _, _, hroots⟩ := runOptRcBytes_parts h
  obtain ⟨_, _, _, ⟨rawFir, hfir, hopt⟩, _, hgen, _, _, hlow⟩ := RcReplay.runFrontUnified_spec hf
  have hshape := RcReplay.unified_public_roots hlow
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold rootsOf at hhead
  cases hsr : a.front.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hlr : a.front.lowered.roots with
    | nil => simp [hsr, hlr] at hhead
    | cons q0 lrRest =>
      obtain ⟨addr0, const0⟩ := p0
      obtain ⟨fn, sym⟩ := q0
      have hcfgExp : a.front.cfg.base.exports[0]? = some fn := by
        rw [← hshape, hlr]; rfl
      cases hce : a.front.cfg.base.exports with
      | nil => simp [hce] at hcfgExp
      | cons e0 ceRest =>
        rw [hce, List.getElem?_cons_zero, Option.some.injEq] at hcfgExp
        subst e0
        simp only [hsr, hlr, hce, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        have hcfgExp' : a.front.cfg.base.exports[0]? = some fn := by simp [hce]
        have hfirExp : a.front.fir.exports[0]? = some fn := by
          rw [← Cfg.Rc.generate_exports hgen]; exact hcfgExp'
        have hanfR : a.front.anf.roots[0]? = some fn := by
          have h1 : a.front.fir.exports = rawFir.exports := by
            rw [← hopt]; exact Own.Plain.FirOpt.run_exports rawFir
          have h2 : rawFir.exports = a.front.anf.roots := (Fir.Proof.lowerArr_fields hfir).2.1
          rw [← h2, ← h1]; exact hfirExp
        have hlinked : a.linkedRoots[0]? = some (rcOptBytesRootOf a 0 fn sym) := by
          unfold RcOptArtifact.linkedRoots
          rw [hlr]
          simp only [List.zipIdx_cons, List.map_cons, List.getElem?_cons_zero, Option.some.injEq]
          unfold rcOptBytesRootOf RcReplay.Front.tys
          rw [hsr]
        exact ⟨fn, sym, rfl, rfl, rfl, hfirExp, hanfR, rfl, rfl, hlinked⟩

/-- Lift a `Lir.eval { prog' with main := entryFn }` simulation (over `ViewedArrFirRel`)
through `cx_init`, `layList`, and `OptReplay.call_sim_export_opt_run` into `callBytes`
for `OptReplay.runOptRcBytes`. -/
private theorem optRc_callBytes_of_entry_sim {cfg : Config} {P : Src.Program}
    {cert : RcOptReplayCert} {a : RcOptArtifact} (h : runOptRcBytes cfg P cert = .ok a)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {rootFn : Lir.FunId} {sym : String}
    (hr0 : a.front.lowered.roots[0]? = some (rootFn, sym))
    {prog' : Lir.Program} {entryFn : Lir.FunId}
    (hw : wrapBytesProgram a.front = some (prog', entryFn))
    {bs : List UInt8}
    {cFir : Nat → Result Fir.Val}
    (hEntry : ∀ {mem0 : Memory} {base limit : Word} {bytes' : Word → UInt8} {w : Word},
      Rt.Rc.Gen.AllocatorReady Rt.Rc.maxClass ({} : Own.Heap) (fun _ => none) mem0 (fun _ => 0)
        D.ctx base base limit [] (fun _ => []) →
      limit.toNat - base.toNat ≤ D.size.toNat →
      layList D mem0.bytes bs = some (bytes', w) →
      ∃ clockMap,
        Sim (fun logical out => RcReplay.ViewedArrFirRel a.front 0 logical
            (({ fn := rootFn, params := 1, ty := a.front.tys 0 } : Rt.Entry).observe
              (D.size.toNat / 8) out.1 out.2))
          clockMap
          cFir
          (fun k => Lir.eval { prog' with main := entryFn } k [w]
            ⟨bytes', mem0.readable, mem0.writable⟩ D.ctx)) :
    ∃ clockMap,
      Sim (RcReplay.ViewedArrFirRel a.front 0) clockMap
        cFir
        (fun k => callBytes (a.linkedAt D s) (rcOptBytesRootOf a 0 rootFn sym) bs k) := by
  obtain ⟨hf, prog'', entryFn', hw', ho, hsel, hval, hemit, hapart, -⟩ := runOptRcBytes_parts h
  rw [hw] at hw'; simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hlow := (RcReplay.runFrontUnified_spec hf).2.2.2.2.2.2.2.2
  obtain ⟨left, mem', base, limit, hinit0, hpost, hready0, hextent⟩ :=
    RcReplay.unified_init_ready_extent hlow (budget := D.budget)
      (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  have hinit' : ∀ k, Lir.eval { prog' with main := a.front.lowered.init } k
      [D.size, D.budget] D.lirMem D.ctx = .ok ([left], mem') := fun k =>
    (wrapBytesProgram_eval_transfer hw a.front.lowered.init k [D.size, D.budget] D.lirMem D.ctx
      (by rw [hinit0 k]; simp)).trans (hinit0 k)
  obtain ⟨⟨initF, hinitF, hinitC, _⟩, ⟨entryF, hEntryF, hEntryC, _⟩,
    hinitLt, hEntryLt, hneI, hneD, hneID⟩ := RcReplay.wrapBytes_init_entry_funcs hf hw hr0
  obtain ⟨Gi, hGi, hGiconv, _, -⟩ := checkOptCert_run_func ho hinitF
  obtain ⟨xi, hxi, hxic, _⟩ := Backend.xl_func hsel hval hGi
  obtain ⟨Gf, hGf, hGfconv, _, -⟩ := checkOptCert_run_func ho hEntryF
  obtain ⟨xf, hxf, hxfc, _⟩ := Backend.xl_func hsel hval hGf
  let bcfg := rcOptBackendConfigBytes cfg a.front entryFn cert.rc.base
  have hv' : Xv.Validate.run bcfg.env a.xv cert.rc.base.alloc = .ok a.xl := hval
  have hrepsInit : mainReps { a.xl with main := a.front.lowered.init } bcfg.reps = [.word, .word] := by
    simp only [mainReps, hxi, Xv.Stacking.exportReps, bcfg, rcOptBackendConfigBytes,
      RcReplay.repsBytes_init a.front entryFn hneI hneID, Option.getD_some]
  have hrepsEntry : mainReps { a.xl with main := entryFn } bcfg.reps = [.word] := by
    simp only [mainReps, hxf, Xv.Stacking.exportReps, bcfg, rcOptBackendConfigBytes,
      RcReplay.repsBytes_entry a.front entryFn hneI hneD, Option.getD_some]
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := a.front.lowered.init } bcfg.reps core₀ D.ret
      [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by rw [hrepsInit]; rfl
      fit := by rw [hrepsInit]; exact X86.Driver.argsFit_words _ }
  have hsim₀ := call_sim_export_opt_run (isa := none) ho hinitLt hsel hv' hemit hapart hxi
    (hxic.trans (hGiconv.trans hinitC)) [D.size, D.budget] D.lirMem D.ctx
    core₀ D.base D.ret D.flags hinv₀ hD.retOut
  cases hlay : layList D mem'.bytes bs with
  | none =>
    obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
    generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      refine ⟨id, sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := fl) ?_⟩
      show ((a.linked D).initCall k₀).bind _ = .resource fl
      rw [hb₀]; rfl
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      refine ⟨id, sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := .heap) ?_⟩
      show ((a.linked D).initCall k₀).bind _ = .resource .heap
      rw [hb₀, Result.bind_ok]
      dsimp only [RcOptArtifact.linkedAt, RcOptArtifact.linked]
      rw [hlay₀]
  | some p =>
    obtain ⟨bytes', w⟩ := p
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    obtain ⟨cm, hSimFirLir⟩ := hEntry hready0 hextent hlay
    have hctxLo : 64 ≤ D.ctx.toNat := driver_ctx_ge_64 hD
    have hBudgetEq := (Rt.Rc.Proof.layList_rc_init (D := D) rfl hctxLo hready0 hlay).2.2.2.2.2.2.2.2.2
    let entry : Rt.Entry := { fn := rootFn, params := 1, ty := a.front.tys 0 }
    let fCont : (Word × Memory) → Nat → Result (Option Obs) := fun v₀ k =>
      match layList D v₀.2.bytes bs with
      | none => .resource .heap
      | some (bytes_m, w_m) =>
        (rootCallWords (a.linkedAt D s) (rcOptBytesRootOf a 0 rootFn sym) [w_m] bytes_m k).map fun v' =>
          (a.linked D).observe (rcOptBytesRootOf a 0 rootFn sym) v'.1 v'.2
    have hmonoCont : ∀ v₀, ClockMono (fCont v₀) := fun v₀ => by
      dsimp only [fCont]
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hSimBack : Sim Eq (fun k => Lir.Opt.runClock ((a.blocks + 1) * (2 * k + 1)))
        (fun k => (Lir.eval { prog' with main := a.front.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx).map fun r' =>
              entry.observe (D.size.toNat / 8) r'.1 r'.2)
        (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) := by
      refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmonoCont fun ⟨wv, m⟩ hlift => ?_
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → m.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hcongr := layList_congr_inLir hD hag bs
      have hnotNone : layList D m.bytes bs ≠ none := fun hnn => by
        rw [hcongr.1.mp hnn] at hlay; cases hlay
      cases hlaym : layList D m.bytes bs with
      | none => exact absurd hlaym hnotNone
      | some pm =>
        obtain ⟨bytes_m, w_m⟩ := pm
        obtain ⟨hwEq, hbytesEq⟩ := hcongr.2 bytes_m bytes' w_m w hlaym hlay
        subst hwEq
        have hbase : Xv.Stacking.Proof.EntryBase ((D.withSite s).core [w_m] bytes_m) (D.withSite s).ret
            mem'' (D.withSite s).ctx := by
          have hr' : mem''.readable = (D.withSite s).inLir := hpost.readable
          have hw' : mem''.writable = (D.withSite s).inLir := hpost.writable
          refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
            (fun x hx => (hbytesEq x hx).symm)
          show bytes_m (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
          have hin48 : D.inLir (D.ctx - 48 + UInt64.ofNat i) = true := by
            show D.lirMem.readable (D.ctx - 48 + UInt64.ofNat i) = true
            rw [← hpost.readable]; exact hpost.budget.readable i hi
          rw [hbytesEq _ hin48]
          have hlt24 : (D.ctx - 48 + UInt64.ofNat i).toNat < D.region.toNat + 24 := by
            have hlo := hD.minSize
            have hfit := hD.below
            have hctxNat : D.ctx.toNat = D.region.toNat + 64 := by
              show (D.region + 64).toNat = D.region.toNat + 64
              rw [UInt64.toNat_add, show (64 : Word).toNat = 64 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hsub : (D.ctx - 48).toNat = D.ctx.toNat - 48 :=
              Rt.Proof.ctx_sub_toNat (by omega) (by decide)
            have hadd : (D.ctx - 48 + UInt64.ofNat i).toNat = (D.ctx - 48).toNat + i := by
              rw [UInt64.toNat_add]
              change ((D.ctx - 48).toNat + i % 2 ^ 64) % 2 ^ 64 = (D.ctx - 48).toNat + i
              rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), hsub, Nat.mod_eq_of_lt (by omega)]
            omega
          exact (hBudgetEq _ hlt24).trans (hpost.budget.bytes i hi)
        have hinv : EntryInv { a.xl with main := entryFn } bcfg.reps ((D.withSite s).core [w_m] bytes_m)
            (D.withSite s).ret [w_m] mem'' D.ctx :=
          { toEntryBase := hbase
            args := by rw [hrepsEntry, wrapperArgs_one_word]
            fit := by rw [hrepsEntry]; exact argsFit_one_word _ }
        have hsim₁ := (call_sim_export_opt_run (isa := none) ho hEntryLt hsel hv' hemit hapart hxf
            (hxfc.trans (hGfconv.trans hEntryC)) [w_m] mem'' D.ctx _ (D.withSite s).base
            (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
          (P := fun v => Lir.SamePerms mem'' v.2) fun k v hk => Lir.eval_perms hk
        refine (hsim₁.map_eq (g₁ := fun r' => entry.observe (D.size.toNat / 8) r'.1 r'.2)
          (g₂ := fun v' => (a.linked D).observe (rcOptBytesRootOf a 0 rootFn sym) v'.1 v'.2) fun v₁ w₁ hvw => ?_).ofEq
          (fun _ => rfl) (fun k => by simp only [fCont, hlaym]; rfl)
        obtain ⟨hlift₁, hperm₁⟩ := hvw
        have hperm' : Lir.SamePerms D.lirMem v₁.2 :=
          ⟨hperm₁.1.trans hpost.readable, hperm₁.2.trans hpost.writable⟩
        exact observe_eq (e := entry) (r := rcOptBytesRootOf a 0 rootFn sym) rfl (a.linked D) rfl hlift₁ hperm'
    have hFirObs : Sim (RcReplay.ViewedArrFirRel a.front 0) cm
        cFir
        (fun k => (Lir.eval { prog' with main := a.front.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx).map fun r' =>
              entry.observe (D.size.toNat / 8) r'.1 r'.2) :=
      (hSimFirLir.map_right fun r' => entry.observe (D.size.toNat / 8) r'.1 r'.2).mono
        (fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1) |>.ofEq (fun _ => rfl) (fun k => by rw [hinit' k, Result.bind_ok])
    have hCallBytesMono : ClockMono (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) :=
      ClockMono.bind (call_mono _ _ _ _ _) hmonoCont
    have hcomp := (hFirObs.comp hCallBytesMono hSimBack).mono (R' := RcReplay.ViewedArrFirRel a.front 0)
      fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1
    exact ⟨_, Sim.ofEq hcomp (fun _ => rfl) (fun _ => rfl)⟩

/-- **End-to-end plain-RC `--opt --stdin` soundness (`OptReplay.runOptRcBytes`)**:
covers BOTH native-array programs (`a.front.fir.hasArrPrim = true`, `Exe.byteArrLayoutOk`)
and array-free programs (`a.front.fir.hasArrPrim = false`, `Exe.byteListLayoutOk`). -/
theorem soundOptRc_bytes_at {cfg : Config} {P : Src.Program} {cert : RcOptReplayCert}
    {a : RcOptArtifact} (h : runOptRcBytes cfg P cert = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (hlay : (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk a.toRecheckArtifact ids
      else Exe.byteListLayoutOk a.toRecheckArtifact ids) = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.front.src ids pArr pList bs = some vBa ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (rcOptBytesRootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (RcReplay.srcObsFront a.front v))
        (behaviour fun k => callBytes (a.linkedAt D s) (rcOptBytesRootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, prog', entryFn, hw, -, -, -, -, -, -⟩ := runOptRcBytes_parts h
  obtain ⟨fn, sym, hsrc0, hlow0, -, -, hanf0, hparams, -, hlinked0⟩ := runOptRcBytes_head_root h hhead
  obtain ⟨hrp1, _⟩ := rootByteArrayIds?_spec hids
  have hcfgP1 : cfgParams a.front.cfg.base fn = 1 := hparams.symm.trans hrp1
  have hctxLo : 64 ≤ D.ctx.toNat := driver_ctx_ge_64 hD
  cases harr : a.front.fir.hasArrPrim with
  | true =>
    simp only [harr, ↓reduceIte] at hlay
    obtain ⟨hHA0, hPins0, hW80, hBa0, hArrP0, hNilP0, hConsP0⟩ := byteArrLayoutOk_unpack hlay
    have hHA : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).hasArray = true := hHA0
    have hPins : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).arrayPinsOkB = true := hPins0
    have hW8 : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).wordUnboxAtB .w8 = true := hW80
    have hBa : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).unboxesAt0B ids.baMk 1 = true := hBa0
    have hArrP : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).known.arrayMk = some ids.arrMk := hArrP0
    have hNilP : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).known.listNil = some ids.listNil := hNilP0
    have hConsP : (Lam.Erase.Input.ofProgram a.front.src a.front.checked).known.listCons = some ids.listCons := hConsP0
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr_arr (G := fun _ _ => False)
      hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.front.src a.front.checked) G
        vBa (Anf.lamOfFO (anfByteArr bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G) hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'
      rw [lamOfFO_anfByteArr]; exact hvr'
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := RcReplay.src_fir_bytes_unified hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteArr bs) hvrAll (arrVR_anfByteArr a.front.anf bs)
    obtain ⟨cm, hSimBack⟩ := optRc_callBytes_of_entry_sim h hD hsite hlow0 hw (bs := bs)
      (cFir := fun k => Fir.run a.front.fir k fn [firByteArr bs]) fun hready0 hextent hlayBs =>
      bytesArrEntry_sim_fir hf harr hw hlow0 hsf hsf1 rfl hctxLo hready0 hextent hlayBs
    have hFirX86 : Behaviour.Refines (RcReplay.ViewedArrFirRel a.front 0)
        (behaviour fun k => Fir.run a.front.fir k fn [firByteArr bs])
        (behaviour fun k => callBytes (a.linkedAt D s) (rcOptBytesRootOf a 0 fn sym) bs k) :=
      hSimBack.refines (Fir.run_mono a.front.fir fn [firByteArr bs]) (callBytes_mono _ _ _)
    exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0, RcReplay.compose_source_viewed hSrcFir hFirX86⟩
  | false =>
    simp only [harr, Bool.false_eq_true, ↓reduceIte] at hlay
    obtain ⟨nilInfo, consInfo, hNilK0, hConsK0, hNilKey, hNilNN0, hNilTag, hNilAr, hNilFl,
      hConsKey, hConsNN0, hConsTag, hConsAr, hConsFl, hConsNobj, hConsNsc, hConsFk⟩ :=
      byteListLayoutOk_ctors hlay
    have hNilK : Fir.CtorInfo.ofKey a.front.cfg.base.ctors (.src ids.listNil) = some nilInfo := hNilK0
    have hConsK : Fir.CtorInfo.ofKey a.front.cfg.base.ctors (.src ids.listCons) = some consInfo := hConsK0
    have hNilNN : Rt.Lower.isNatKey (Rt.Lower.tables a.front.cfg.base) nilInfo.key = false := hNilNN0
    have hConsNN : Rt.Lower.isNatKey (Rt.Lower.tables a.front.cfg.base) consInfo.key = false := hConsNN0
    obtain ⟨_, _, _, ⟨rawFir, hfir, hopt⟩, _, hgen, _, _, _⟩ := RcReplay.runFrontUnified_spec hf
    have hctorsEq : a.front.cfg.base.ctors = a.front.anf.ctors := by
      rw [Cfg.Rc.generate_ctors hgen, ← hopt, Own.Plain.FirOpt.run_ctors,
        (Fir.Proof.lowerArr_fields hfir).2.2.1]
    obtain ⟨vBa, hvBa0, -⟩ := srcByteArray?_vr (G := fun _ _ => False) hlay pArr pList bs
    have hvBa : srcByteArray? a.front.src ids pArr pList bs = some vBa := hvBa0
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.front.src a.front.checked) G
        vBa (Anf.lamOfFO (anfByteList ids bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr (G := G) hlay pArr pList bs
      have hvBa'' : srcByteArray? a.front.src ids pArr pList bs = some vBa' := hvBa'
      rw [hvBa] at hvBa''; cases hvBa''
      rw [lamOfFO_anfByteList]; exact hvr'
    have harrVR := arrVR_anfByteList (hctorsEq ▸ hNilK) hNilAr (hctorsEq ▸ hConsK) hConsAr bs
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := RcReplay.src_fir_bytes_unified hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteList ids bs) hvrAll harrVR
    obtain ⟨cm, hSimBack⟩ := optRc_callBytes_of_entry_sim h hD hsite hlow0 hw (bs := bs)
      (cFir := fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
      fun hready0 hextent hlayBs =>
      bytesListEntry_sim_fir hf harr hw hlow0 hsf hsf1
        (hNilKey.symm ▸ hNilK) hNilNN hNilTag hNilAr hNilFl
        (hConsKey.symm ▸ hConsK) hConsNN hConsTag hConsAr hConsFl hConsNobj hConsNsc hConsFk
        (by rw [hNilKey]; exact fun h => Key.CtorKey.noConfusion h)
        (by rw [hConsKey]; exact fun h => Key.CtorKey.noConfusion h)
        rfl hctxLo hready0 hextent hlayBs
    have hFirX86 : Behaviour.Refines (RcReplay.ViewedArrFirRel a.front 0)
        (behaviour fun k => Fir.run a.front.fir k fn [firByteList nilInfo consInfo bs])
        (behaviour fun k => callBytes (a.linkedAt D s) (rcOptBytesRootOf a 0 fn sym) bs k) :=
      hSimBack.refines (Fir.run_mono a.front.fir fn [firByteList nilInfo consInfo bs])
        (callBytes_mono _ _ _)
    exact ⟨fn, sym, vBa, hsrc0, hvBa, hlow0, hlinked0, RcReplay.compose_source_viewed hSrcFir hFirX86⟩

/-- **Algebraic plain-RC `--opt --stdin` soundness (`OptReplay.runOptRcRawBytes`)**: 1-line
corollary of `soundOptRc_bytes_at` via `runOptRcRawBytes_to_runOptRcBytes`. -/
theorem soundOptRcRaw_bytes_at {cfg : Config} {P : Src.Program} {c : RcOptRawCert}
    {a : RcOptArtifact} (h : runOptRcRawBytes cfg P c = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (hlay : (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk a.toRecheckArtifact ids
      else Exe.byteListLayoutOk a.toRecheckArtifact ids) = true)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ fn sym vBa,
      a.front.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.front.src ids pArr pList bs = some vBa ∧
      a.front.lowered.roots[0]? = some (fn, sym) ∧
      a.linkedRoots[0]? = some (rcOptBytesRootOf a 0 fn sym) ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.front.src k r.const [vBa]).bind fun v =>
          Sem.viewResult a.front.view 0 (RcReplay.srcObsFront a.front v))
        (behaviour fun k => callBytes (a.linkedAt D s) (rcOptBytesRootOf a 0 fn sym) bs k) :=
  soundOptRc_bytes_at (runOptRcRawBytes_to_runOptRcBytes h) hhead hids hlay hD hsite pArr pList bs

end OptReplay

end IxCC.Recheck
