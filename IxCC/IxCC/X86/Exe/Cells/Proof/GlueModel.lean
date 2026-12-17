import IxCC.X86.ByteMask
import IxCC.Rt.Proof.ReadbackCongr
import IxCC.X86.Exe.Cells.Proof.RunResult
import IxCC.X86.Exe.Cells.Proof.Render
import IxCC.X86.Exe.Plain.Proof.Shell

/-!
# The cells shell's model side

What the shell's soundness theorem needs of the model (`PlainShowsBig`) beyond the machine runs:

* `CallArms`: the arms of `PlainShowsBig` for parsed arguments; every one holds of the empty
  trace for the model's own outcome (`callArms_nil`), which is what a run stopped by a memory
  fault leaves;
* the root's call depends only on the bytes in its driver's mapping, observation included
  (`rootCall_map_congr`, from `ByteMask.call_congr_mapped`): the shell's slot words, above the
  call stack, do not change it;
* the observation of a returned word at the root's result kind (`obs_*`), a canonical limb list
  is at least `2 ^ 63` (`canonical_ge`), the object's text in the file (`cells_file_text`) and the
  render blocks at the driver's region (`cells_renderAt_driver`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs)
open IxCC.X86.Exe.Plain (PlainCallMatchesBig PlainCallMatches objPlainCallBig PrintsResult ReportsMsg
  PlainOutcome writeSeq_nil PlainRootMatches readback_enum_iff plainResultOk)

/-! ## The arms of `PlainShowsBig` -/

/-- The arms of `PlainShowsBig` once the arguments parse as `ns`. -/
def CallArms (linked : Driver → Driver.Site → LinkedAt) (textSize arity : Nat) (result : ResultKind)
    (ns : List Nat) (ρ : List Sys) : Prop :=
  (∃ v, objPlainCallBig linked textSize result ns (.value v) ∧
    (PrintsResult result v ρ ∨ 2 ^ 63 ≤ v ∧ ReportsMsg arity .heap ρ)) ∨
  (objPlainCallBig linked textSize result ns .notValue ∧ ReportsMsg arity .notValue ρ) ∨
  (∃ m, objPlainCallBig linked textSize result ns (.fail m) ∧ ReportsMsg arity m ρ) ∨
  (objPlainCallBig linked textSize result ns .timeout ∧ ρ = []) ∨
  objPlainCallBig linked textSize result ns .stuck

/-- **The empty trace**: every outcome of the model's call has an arm that holds of `[]`. -/
theorem callArms_nil {linked : Driver → Driver.Site → LinkedAt} {textSize arity : Nat}
    {result : ResultKind} {ns : List Nat} (D : Driver) (site : Driver.Site) {r : Linked.Root} (k : Nat)
    (hroot : (linked D site).linked.roots[0]? = some r)
    (hD1 : D.Ok textSize) (hD2 : (D.withSite site).Ok textSize) :
    CallArms linked textSize arity result ns [] := by
  have hmk : ∀ out, PlainCallMatchesBig result ((linked D site).callBig r ns k) out →
      objPlainCallBig linked textSize result ns out :=
    fun out hm => ⟨D, site, r, k, hroot, hD1, hD2, hm⟩
  cases hres : (linked D site).callBig r ns k with
  | timeout => exact .inr (.inr (.inr (.inl ⟨hmk .timeout hres, rfl⟩)))
  | stuck => exact .inr (.inr (.inr (.inr (hmk .stuck hres))))
  | trap => exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hres, writeSeq_nil 2 _ _⟩))
  | resource f =>
    cases f with
    | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hres, writeSeq_nil 2 _ _⟩))
    | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hres, writeSeq_nil 2 _ _⟩))
    | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hres, writeSeq_nil 2 _ _⟩))
  | ok o =>
    cases o with
    | none =>
      refine .inr (.inl ⟨hmk .notValue ?_, writeSeq_nil 2 _ _⟩)
      cases result <;> exact .inl hres
    | some obs =>
      cases result with
      | nat =>
        cases obs with
        | nat v => exact .inl ⟨v, hmk (.value v) hres, .inl (writeSeq_nil 1 0 _)⟩
        | ctor c fs =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.ctor c fs, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.word w, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | bytes bs =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.bytes bs, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.arr es, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
      | enum n =>
        cases obs with
        | ctor c fs =>
          by_cases hck : fs = [] ∧ c < n
          · obtain ⟨rfl, hclt⟩ := hck
            exact .inl ⟨c, hmk (.value c) ⟨hres, hclt⟩, .inl (writeSeq_nil 1 0 _)⟩
          · exact .inr (.inl ⟨hmk .notValue (.inr ⟨.ctor c fs, hres, fun c' hc' heq => by
              cases heq; exact hck ⟨rfl, hc'⟩⟩), writeSeq_nil 2 _ _⟩)
        | nat v =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.nat v, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.word w, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | bytes bs =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.bytes bs, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.arr es, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)

/-! ## The root's call sees only the mapped bytes -/

theorem driver_core_readable (D : Driver) (args : List Word) (b : Word → UInt8) :
    (D.core args b).memory.readable = D.mapped :=
  (ByteAgree.writeLittle_perms _ _ _ _).1

theorem inLir_mapped {D : Driver} {a : Word} (h : D.inLir a = true) : D.mapped a = true := by
  simp only [Driver.inLir, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Driver.mapped, Driver.inRegion, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inl ⟨by omega, h.2⟩

/-- A returned word reads back alike from two memories with the same mask, the first's
readable bytes the driver's mapping. -/
theorem observeBig_congr (L : Linked) (r : Linked.Root) (w : Word) {m₁ m₂ : Memory}
    (hm : m₁.mask = m₂.mask) (hr : m₁.readable = L.driver.mapped) :
    L.observeBig r w m₁ = L.observeBig r w m₂ := by
  have hs : Rt.SameReadable (L.driver.lirView m₁) (L.driver.lirView m₂) :=
    ⟨rfl, fun a ha => ByteMask.bytes_of_mask_eq hm (by rw [hr]; exact inLir_mapped ha)⟩
  unfold Linked.observeBig
  split
  · exact Rt.readbackBig_congr_read64 (fun a => hs.read? .w64 a) _
      (fun fuel t w' => Rt.readback_congr hs _ fuel (.arr t) w') _ _ _
  · rfl

/-- **The root's call, observed, depends only on the bytes in the mapping.** -/
theorem rootCall_map_congr (L : Linked) (r : Linked.Root) (o : ByteArray) (name : String) {D : Driver}
    (hmap : D.mapped = L.driver.mapped) (ws : List Word) {b₁ b₂ : Word → UInt8}
    (h : ∀ a, D.mapped a = true → b₁ a = b₂ a) (k : Nat) :
    (ObjectEval.call o name D.base (D.core ws b₁) D.flags k).map (fun v => L.observeBig r v.1 v.2) =
      (ObjectEval.call o name D.base (D.core ws b₂) D.flags k).map (fun v => L.observeBig r v.1 v.2) := by
  have hc := ByteMask.call_congr_mapped o name ws h k
  cases h₁ : ObjectEval.call o name D.base (D.core ws b₁) D.flags k with
  | ok p₁ =>
    cases h₂ : ObjectEval.call o name D.base (D.core ws b₂) D.flags k with
    | ok p₂ =>
      rw [h₁, h₂] at hc
      simp only [Result.map, Result.bind, Result.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨hw, hm⟩ := hc
      have hp := (ByteMask.call_ok_perms h₁).1
      rw [driver_core_readable, hmap] at hp
      show Result.ok (L.observeBig r p₁.1 p₁.2) = Result.ok (L.observeBig r p₂.1 p₂.2)
      rw [hw, observeBig_congr L r p₂.1 hm hp]
    | _ =>
      rw [h₁, h₂] at hc
      simp [Result.map, Result.bind] at hc
  | _ =>
    cases h₂ : ObjectEval.call o name D.base (D.core ws b₂) D.flags k <;> rw [h₁, h₂] at hc <;>
      simp_all [Result.map, Result.bind]

/-! ## Observations at the root's result kind -/

theorem shr1_toNat (w : Word) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]

theorem readbackNatWord_odd (m : Memory) {w : Word} (hodd : w.toNat % 2 = 1) :
    Rt.readbackNatWord m w = some (w.toNat / 2) := by
  have hand : (w &&& 1).toNat = w.toNat % 2 := by simp
  have h1 : (w &&& 1 == 1) = true := by
    rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hand]; exact hodd)
  simp [Rt.readbackNatWord, h1, Nat.shiftRight_eq_div_pow]

theorem readbackBig_enum_iff {sig : Rt.Sig} {idx n : Nat} {ctors : List (List Rt.FoTy)}
    (hinds : sig.inds[idx]? = some ctors) (hlen : ctors.length = n)
    (hemp : ctors.all List.isEmpty = true) (fuel : Nat) (m : Memory) (w : Word) :
    ((w.toNat % 2 = 1 ∧ w.toNat / 2 < n) →
      Rt.readbackBig sig fuel m (.ind idx) w = some (.ctor (w.toNat / 2) [])) ∧
    (¬ (w.toNat % 2 = 1 ∧ w.toNat / 2 < n) →
      Rt.readbackBig sig fuel m (.ind idx) w = none) := by
  have hand : (w &&& 1).toNat = w.toNat % 2 := by simp
  have hshr := shr1_toNat w
  have hctor_empty : ∀ tag, tag < n → sig.ctor? idx tag = some [] := by
    intro tag htag
    unfold Rt.Sig.ctor?
    rw [hinds]
    have hlt : tag < ctors.length := hlen ▸ htag
    simp only [Option.bind_some, List.getElem?_eq_getElem hlt]
    have hmem : ctors[tag] ∈ ctors := List.getElem_mem hlt
    have hem := List.all_eq_true.mp hemp ctors[tag] hmem
    cases hc : ctors[tag] with
    | nil => rfl
    | cons _ _ => simp [hc] at hem
  constructor
  · rintro ⟨hodd, hlt⟩
    have h1 : (w &&& 1 == 1) = true := by
      rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hand]; exact hodd)
    unfold Rt.readbackBig
    simp only [h1, ↓reduceIte, hshr, hctor_empty _ hlt]
  · intro hnot
    by_cases hodd : w.toNat % 2 = 1
    · have hge : n ≤ w.toNat / 2 := by omega
      have h1 : (w &&& 1 == 1) = true := by
        rw [beq_iff_eq]; exact UInt64.toNat_inj.mp (by rw [hand]; exact hodd)
      have hnone : sig.ctor? idx (w.toNat / 2) = none := by
        unfold Rt.Sig.ctor?
        rw [hinds, Option.bind_some, List.getElem?_eq_none (by omega)]
      unfold Rt.readbackBig
      simp only [h1, ↓reduceIte, hshr, hnone]
    · have h0 : (w &&& 1 == 1) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hodd (by rw [← hand, heq]; rfl)
      cases fuel with
      | zero => unfold Rt.readbackBig; simp only [h0, Bool.false_eq_true, ↓reduceIte]
      | succ fuel' =>
        unfold Rt.readbackBig
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases m.read64? w with
        | error _ => rfl
        | ok h =>
          dsimp only
          cases hct : sig.ctor? idx ((h >>> 16) &&& 0xFFFF).toNat with
          | none => rfl
          | some tys =>
            have htysNil : tys = [] := by
              unfold Rt.Sig.ctor? at hct
              rw [hinds, Option.bind_some] at hct
              have hmem : tys ∈ ctors := List.mem_of_getElem? hct
              have hem := List.all_eq_true.mp hemp tys hmem
              cases tys with
              | nil => rfl
              | cons _ _ => simp at hem
            subst htysNil
            have hcondF : ((0 == (h &&& 0xFF).toNat) && decide (0 < (h &&& 0xFF).toNat)) = false := by
              cases hsc : (h &&& 0xFF).toNat with
              | zero => simp
              | succ _ => simp
            simp only [List.length_nil, hcondF, Bool.false_eq_true, ↓reduceIte]

section
variable {input : X86.Exe.Input} {r : Linked.Root} (hrm : PlainRootMatches input r) (L : Linked)

include hrm in
/-- An odd word the shell prints is the model's value. -/
theorem obs_value {w : Word} (m : Memory) (hv : plainResultOk input.result w = true) :
    PlainCallMatchesBig input.result (.ok (L.observeBig r w m)) (.value (w.toNat / 2)) := by
  obtain ⟨_, _, htyM⟩ := hrm
  unfold plainResultOk at hv
  cases hkind : input.result with
  | nat =>
    rw [hkind] at htyM
    obtain ⟨sig, hty⟩ := htyM
    have hodd : w.toNat % 2 = 1 := by simpa [hkind] using hv
    show Result.ok (L.observeBig r w m) = Result.ok (some (.nat (w.toNat / 2)))
    simp only [Linked.observeBig, hty, Rt.readbackBig, readbackNatWord_odd _ hodd, Option.map_some]
  | enum cnt =>
    rw [hkind] at htyM hv
    obtain ⟨sig, idx, ctors, hty, hinds, hlen, hemp⟩ := htyM
    have hv' : w.toNat % 2 = 1 ∧ w.toNat / 2 < cnt := by simpa using hv
    refine ⟨?_, hv'.2⟩
    simp only [Linked.observeBig, hty, (readbackBig_enum_iff hinds hlen hemp _ _ w).1 hv']

include hrm in
/-- An odd word the shell refuses is no value of the model. -/
theorem obs_notValue_odd {w : Word} (m : Memory) (hodd : w.toNat % 2 = 1)
    (hv : plainResultOk input.result w = false) :
    PlainCallMatchesBig input.result (.ok (L.observeBig r w m)) .notValue := by
  obtain ⟨_, _, htyM⟩ := hrm
  unfold plainResultOk at hv
  cases hkind : input.result with
  | nat =>
    simp [hkind, hodd] at hv
  | enum cnt =>
    rw [hkind] at htyM hv
    obtain ⟨sig, idx, ctors, hty, hinds, hlen, hemp⟩ := htyM
    refine .inl ?_
    have hnot : ¬ (w.toNat % 2 = 1 ∧ w.toNat / 2 < cnt) := by
      intro h; simp [h.1, h.2] at hv
    simp only [Linked.observeBig, hty, (readbackBig_enum_iff hinds hlen hemp _ _ w).2 hnot]

include hrm in
/-- An even word at an enumeration is no value of the model. -/
theorem obs_notValue_enum {w : Word} (m : Memory) (heven : w.toNat % 2 = 0) (hne : input.result ≠ .nat) :
    PlainCallMatchesBig input.result (.ok (L.observeBig r w m)) .notValue := by
  obtain ⟨_, _, htyM⟩ := hrm
  cases hkind : input.result with
  | nat => exact absurd hkind hne
  | enum cnt =>
    rw [hkind] at htyM
    obtain ⟨sig, idx, ctors, hty, hinds, hlen, hemp⟩ := htyM
    refine .inl ?_
    have hnot : ¬ (w.toNat % 2 = 1 ∧ w.toNat / 2 < cnt) := by omega
    simp only [Linked.observeBig, hty, (readbackBig_enum_iff hinds hlen hemp _ _ w).2 hnot]

include hrm in
/-- At `Nat`, the model reads a word back as `readbackNatWord` over Lir's view. -/
theorem obs_nat (hkind : input.result = .nat) (w : Word) (m : Memory) :
    L.observeBig r w m = (Rt.readbackNatWord (L.driver.lirView m) w).map .nat := by
  obtain ⟨_, _, htyM⟩ := hrm
  rw [hkind] at htyM
  obtain ⟨sig, hty⟩ := htyM
  simp only [Linked.observeBig, hty, Rt.readbackBig]

end

/-! ## Numbers -/

/-- A canonical limb list is at least `2 ^ 63`. -/
theorem canonical_ge : ∀ {ls : List Word}, Rt.isCanonicalLimbsList ls = true → 2 ^ 63 ≤ Rt.limbsToNatList ls
  | [], h => by simp [Rt.isCanonicalLimbsList] at h
  | [w], h => by
    have h' : decide (Rt.natLimit ≤ w.toNat) = true := h
    have hw := of_decide_eq_true h'
    simp only [Rt.limbsToNatList]
    unfold Rt.natLimit at hw
    omega
  | a :: b :: rest, h => by
    obtain ⟨-, ht⟩ := canonical_top h
    have hge := ge_of_topNonzero (by simp) ht
    have hl : 64 ≤ 64 * ((a :: b :: rest).length - 1) := by simp; omega
    have hp : 2 ^ 63 ≤ 2 ^ (64 * ((a :: b :: rest).length - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-- The object's text in the cells executable's file. -/
theorem cells_file_text :
    ∃ text, ELFRead.text? input.object = some text ∧
      (∀ i < text.size, ce.bytes[ce.plan.placement.textOffset + i]? = text[i]?) ∧
      ce.plan.placement.textOffset + text.size ≤ 2 ^ 64 := by
  have ff := cellsFileFacts ce
  obtain ⟨parsed, hp, hsize, htext⟩ := ff.text
  have hd : dataBase = 268435456 := rfl
  have := ff.below; have := ff.textEnd; have := ff.dataEnd; have := ff.size
  refine ⟨parsed.text, by simp [ELFRead.text?, hp], fun i hi => htext i (hsize ▸ hi), ?_⟩
  have hfs : ce.plan.placement.fileSize = ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  omega

theorem cellsInitDriver_region (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).region.toNat = input.layout.regionStart ∧
      (cellsInitDriver ce s₀).size.toNat = input.layout.region := by
  have hL := cellsLayout_numbers ce
  simp only at hL
  exact ⟨toNat_small (by omega), toNat_small (by omega)⟩

/-- The render blocks at the region of `cx_init`'s driver. -/
theorem cells_renderAt_driver (s₀ : ByteEval.State) :
    RenderAt (cellsAt ce) B.render0 cellsTargets (cellsInitDriver ce s₀).region.toNat
      ((cellsInitDriver ce s₀).region.toNat + (cellsInitDriver ce s₀).size.toNat) := by
  obtain ⟨h1, h2⟩ := cellsInitDriver_region ce s₀
  rw [h1, h2]
  exact cells_renderAt ce

theorem cellsInitDriver_end (s₀ : ByteEval.State) :
    (cellsInitDriver ce s₀).region.toNat + (cellsInitDriver ce s₀).size.toNat < 2 ^ 62 := by
  obtain ⟨h1, h2⟩ := cellsInitDriver_region ce s₀
  have hL := cellsLayout_numbers ce
  simp only at hL
  omega

end

end IxCC.X86.Exe.Cells
