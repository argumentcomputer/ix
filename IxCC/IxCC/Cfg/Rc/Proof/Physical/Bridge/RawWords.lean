import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Cfg.Rc.Proof.Environment
import IxCC.Cfg.Rc.Raw
import IxCC.Rt.Proof.WordArith

/-!
# Raw 64-bit registers in the physical relation

A register the lowering's tables name raw (`Rt.Lower.Tables.rawVar fn`) holds the untagged word
`n` of a `Nat` literal `n < 2^64` (`RawVal`), not the tagged word `valueWord` gives. The tagged
relation (`FusedWords`) omits it, with the fused comparisons (`Omit`); `RawWords` states what
it holds. A function the flow check lets hold a raw register has no heap-cell instruction
(`Cfg.Rc.Raw.rawOk`), so in a function with a heap-cell instruction `RawWords` is vacuous
(`RawWords.of_noRaw`) and `Omit` is the fused comparisons alone (`FusedWords.toFused`,
`FusedWords.ofFused`).
-/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC IxCC.Rt.Rc.Procs
open IxCC.Rt.Lower (Tables)
open IxCC.Rt.Proof (Fused ListRel)

/-- Registers the tagged relation omits: the fused comparisons and the raw registers. -/
def Omit (T : Tables) (fn : Nat) (fd : Cfg.Fun) (y : Nat) : Prop :=
  Fused T fd y ∨ T.rawVar fn y = true

/-- The raw word of a value: a `Nat` literal below `2^64`, untagged. -/
def RawVal : Own.RVal → Lir.Word → Prop
  | .lit (.nat n), w => n < 2 ^ 64 ∧ w = UInt64.ofNat n
  | _, _ => False

theorem RawVal.lit {v : Own.RVal} {w : Lir.Word} (h : RawVal v w) :
    ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64 ∧ w = UInt64.ofNat n := by
  match v, h with
  | .lit (.nat n), ⟨lt, eq⟩ => exact ⟨n, rfl, lt, eq⟩

theorem RawVal.toNat {n : Nat} {w : Lir.Word} (h : RawVal (.lit (.nat n)) w) : w.toNat = n := by
  obtain ⟨lt, rfl⟩ := h
  exact Rt.Proof.toNat_ofNat_lt lt

/-- **What the raw registers hold.** -/
structure RawWords (R : Nat → Bool) (source : Own.Env) (target : Lir.Env) : Prop where
  word : ∀ {x v}, source.get? x = some v → R x = true → ∃ w, target[x]? = some w ∧ RawVal v w

namespace RawWords

variable {R : Nat → Bool} {source : Own.Env} {target : Lir.Env}

theorem empty : RawWords R .leaf target :=
  ⟨fun lookup _ => by cases lookup⟩

/-- No register is raw. -/
theorem of_noRaw (h : ∀ y, R y = false) : RawWords R source target :=
  ⟨fun _ raw => by rw [h] at raw; cases raw⟩

/-- Raw registers keep their words where the target keeps its registers. -/
theorem agree (related : RawWords R source target) {target' : Lir.Env}
    (same : ∀ {x v}, source.get? x = some v → R x = true → target'[x]? = target[x]?) :
    RawWords R source target' :=
  ⟨fun lookup raw => by
    obtain ⟨w, hw, hv⟩ := related.word lookup raw
    exact ⟨w, (same lookup raw).trans hw, hv⟩⟩

theorem restrict (related : RawWords R source target) {env : Own.Env} (sub : EnvSub env source) :
    RawWords R env target :=
  ⟨fun lookup raw => related.word (sub _ _ lookup) raw⟩

/-- A binding of a register that is not raw, with every other register below the bound kept. -/
theorem insert_tagged (related : RawWords R source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {x : Nat} (notRaw : R x = false)
    (v : Own.RVal) {target' : Lir.Env} (same : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    RawWords R (source.insert x v) target' := by
  refine ⟨fun {y w} lookup raw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; rw [notRaw] at raw; cases raw
  · rename_i ne
    obtain ⟨u, hu, hv⟩ := related.word lookup raw
    exact ⟨u, (same y (dom lookup) ne).trans hu, hv⟩

/-- A binding of a raw register to its raw word, every other register below the bound kept. -/
theorem insert_raw (related : RawWords R source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {x : Nat} {v : Own.RVal} {w : Lir.Word}
    (rawVal : RawVal v w) {target' : Lir.Env} (bound' : target'[x]? = some w)
    (same : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    RawWords R (source.insert x v) target' := by
  refine ⟨fun {y u} lookup raw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; cases lookup; exact ⟨w, bound', rawVal⟩
  · rename_i ne
    obtain ⟨u', hu, hv⟩ := related.word lookup raw
    exact ⟨u', (same y (dom lookup) ne).trans hu, hv⟩

/-- A register at or above the bound changes nothing. -/
theorem temp (related : RawWords R source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {t : Nat} (ht : bound ≤ t) (u : Lir.Word) :
    RawWords R source (target.insert t u) :=
  related.agree fun lookup _ => Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (dom lookup) ht))

/-- A source binding of a register the target does not see (an omitted comparison), when it
is not raw. -/
theorem insert_dead (related : RawWords R source target) {x : Nat} (notRaw : R x = false)
    (v : Own.RVal) : RawWords R (source.insert x v) target := by
  refine ⟨fun {y w} lookup raw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; rw [notRaw] at raw; cases raw
  · exact related.word lookup raw

end RawWords

/-! ## The tagged relation over omitted registers -/

theorem omit_of_fused {T : Tables} {fn : Nat} {fd : Cfg.Fun} {y : Nat} (h : Fused T fd y) :
    Omit T fn fd y := .inl h

theorem FusedWords.ofFused {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (related : FusedWords addresses (Fused T fd) bound source target) :
    FusedWords addresses (Omit T fn fd) bound source target :=
  ⟨related.dom, fun lookup live => related.word lookup (fun h => live (.inl h))⟩

theorem FusedWords.toFused {addresses : AddressMap} {T : Tables} {fn : Nat} {fd : Cfg.Fun}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (related : FusedWords addresses (Omit T fn fd) bound source target)
    (noRaw : ∀ y, T.rawVar fn y = false) :
    FusedWords addresses (Fused T fd) bound source target :=
  ⟨related.dom, fun lookup live => related.word lookup (fun h => h.elim live (by rw [noRaw]; simp))⟩


end IxCC.Cfg.Rc.Proof.Physical.Bridge

/-! ## Width-parametric raw registers and representation-flow soundness (`RawW`) -/

namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW

open IxCC IxCC.Rt.Rc.Procs
open IxCC.Rt.Proof (Fused ListRel)

/-! ### Width-parametric raw values (`RawValW`) -/

theorem width_size_le_u64 (w : Src.Width) : w.size ≤ 2 ^ 64 := by
  cases w <;> decide

/-- A value held in a raw register of width `w`: a `Nat` literal below `w.size`, untagged. -/
def RawValW (w : Src.Width) : Own.RVal → Lir.Word → Prop
  | .lit (.nat n), word => n < w.size ∧ word = UInt64.ofNat n
  | _, _ => False

theorem RawValW.lit {w : Src.Width} {v : Own.RVal} {word : Lir.Word} (h : RawValW w v word) :
    ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ word = UInt64.ofNat n := by
  match v, h with
  | .lit (.nat n), ⟨lt, eq⟩ => exact ⟨n, rfl, lt, eq⟩

theorem RawValW.toNat {w : Src.Width} {n : Nat} {word : Lir.Word}
    (h : RawValW w (.lit (.nat n)) word) : word.toNat = n := by
  obtain ⟨lt, rfl⟩ := h
  exact Rt.Proof.toNat_ofNat_lt (Nat.lt_of_lt_of_le lt (width_size_le_u64 w))

theorem RawValW.toRawVal {w : Src.Width} {v : Own.RVal} {word : Lir.Word}
    (h : RawValW w v word) : RawVal v word := by
  obtain ⟨n, rfl, lt, rfl⟩ := h.lit
  exact ⟨Nat.lt_of_lt_of_le lt (width_size_le_u64 w), rfl⟩

theorem RawValW.of_rawVal {v : Own.RVal} {word : Lir.Word} (h : RawVal v word) :
    RawValW .w64 v word := by
  obtain ⟨n, rfl, lt, rfl⟩ := h.lit
  exact ⟨lt, rfl⟩

theorem RawValW.of_toNat {w : Src.Width} {n : Nat} {word : Lir.Word}
    (hw : word.toNat = n) (hlt : n < w.size) : RawValW w (.lit (.nat n)) word := by
  subst hw
  exact ⟨hlt, UInt64.ofNat_toNat.symm⟩

/-- A `Fir.Shape.ValOk` proof at `.natLt w.size` on `Own.toFir H fuel v` yields a `RawValW w` witness. -/
theorem RawValW.of_valOk {cert : Fir.Shape.ShapeCert} {enc : Fir.Shape.ArrEnc} {H : Own.Heap}
    {fuel : Nat} {w : Src.Width} {v : Own.RVal} {fv : Fir.Val}
    (htf : Own.toFir H fuel v = some fv)
    (hok : Fir.Shape.ValOk cert enc (.natLt w.size) fv) :
    ∃ word, RawValW w v word := by
  cases hok with
  | @natLt _ n hn =>
    cases v with
    | lit l =>
      cases l with
      | nat m =>
        simp only [Own.toFir, Option.some.injEq, Fir.Val.lit.injEq, Lam.Lit.nat.injEq] at htf
        subst htf
        exact ⟨UInt64.ofNat m, hn, rfl⟩
      | str s => simp [Own.toFir] at htf
    | ctor0 c => simp [Own.toFir] at htf
    | erased => simp [Own.toFir] at htf
    | loc ℓ =>
      cases fuel with
      | zero => simp [Own.toFir] at htf
      | succ fuel' =>
        simp only [Own.toFir] at htf
        split at htf
        · simp [Option.map_eq_some_iff] at htf
        · simp at htf

theorem RawValW.retag_eq (word : Lir.Word) : (word <<< 1) ||| 1 = word + word + 1 := by
  apply UInt64.toNat_inj.mp
  have hw := Rt.Proof.word_lt word
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add]
  simp only [UInt64.toNat_one, show (1 : Nat) % 64 = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one]
  rw [show word.toNat * 2 = 2 * word.toNat from Nat.mul_comm _ _]
  rw [show word.toNat + word.toNat = 2 * word.toNat from by omega]
  have heven : (2 * word.toNat) % 2 ^ 64 % 2 = 0 := by omega
  rw [Rt.Proof.or_one_even heven]
  omega

/-- Retagging a narrow raw word (`w ≠ .w64`) via `(word <<< 1) ||| 1` never overflows `2^63`. -/
theorem RawValW.retag_lt64 {addresses : AddressMap} {w : Src.Width} (hw : w ≠ .w64)
    {v : Own.RVal} {word : Lir.Word} (h : RawValW w v word) :
    valueWord addresses v = some ((word <<< 1) ||| 1) ∧ word.toNat < 2 ^ 63 := by
  obtain ⟨n, rfl, lt, rfl⟩ := h.lit
  have hns := Rt.Proof.narrow_size hw
  have hlt63 : n < 2 ^ 63 := Nat.lt_of_lt_of_le lt (Nat.le_trans hns (by decide))
  have htoNat : (UInt64.ofNat n).toNat = n :=
    Rt.Proof.toNat_ofNat_lt (Nat.lt_trans hlt63 (by decide))
  refine ⟨?_, by rw [htoNat]; exact hlt63⟩
  change Rt.natWord n = some ((UInt64.ofNat n <<< 1) ||| 1)
  rw [RawValW.retag_eq]
  exact Rt.Proof.natWord_iff.2 ⟨hlt63, by
    rw [Rt.Proof.retag_toNat (by rw [htoNat]; exact hlt63), htoNat]⟩

/-- Retagging a narrow raw word (`w ≠ .w64`) via `word + word + 1` (as emitted by `Rt.Lower.retag`). -/
theorem RawValW.retag_add_lt64 {addresses : AddressMap} {w : Src.Width} (hw : w ≠ .w64)
    {v : Own.RVal} {word : Lir.Word} (h : RawValW w v word) :
    valueWord addresses v = some (word + word + 1) ∧ word.toNat < 2 ^ 63 := by
  have h' := h.retag_lt64 (addresses := addresses) hw
  rwa [RawValW.retag_eq] at h'

/-! ### Width-indexed raw register relation (`RawWordsW`) -/

/-- What width-indexed raw registers hold. -/
structure RawWordsW (W : Nat → Option Src.Width) (source : Own.Env) (target : Lir.Env) : Prop where
  word : ∀ {x v w}, source.get? x = some v → W x = some w →
    ∃ word, target[x]? = some word ∧ RawValW w v word

namespace RawWordsW

variable {W : Nat → Option Src.Width} {source : Own.Env} {target : Lir.Env}

theorem empty : RawWordsW W .leaf target :=
  ⟨fun lookup _ => by cases lookup⟩

theorem of_noRaw (h : ∀ y, W y = none) : RawWordsW W source target :=
  ⟨fun _ hw => by rw [h] at hw; cases hw⟩

theorem agree (related : RawWordsW W source target) {target' : Lir.Env}
    (same : ∀ {x v w}, source.get? x = some v → W x = some w → target'[x]? = target[x]?) :
    RawWordsW W source target' :=
  ⟨fun lookup hw => by
    obtain ⟨word, hword, hv⟩ := related.word lookup hw
    exact ⟨word, (same lookup hw).trans hword, hv⟩⟩

theorem restrict (related : RawWordsW W source target) {env : Own.Env} (sub : EnvSub env source) :
    RawWordsW W env target :=
  ⟨fun lookup hw => related.word (sub _ _ lookup) hw⟩

theorem insert_tagged (related : RawWordsW W source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {x : Nat} (notRaw : W x = none)
    (v : Own.RVal) {target' : Lir.Env}
    (same : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    RawWordsW W (source.insert x v) target' := by
  refine ⟨fun {y u w} lookup hw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; rw [notRaw] at hw; cases hw
  · rename_i ne
    obtain ⟨word, hword, hv⟩ := related.word lookup hw
    exact ⟨word, (same y (dom lookup) ne).trans hword, hv⟩

theorem insert_raw (related : RawWordsW W source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {x : Nat} {v : Own.RVal} {word : Lir.Word}
    (rawVal : ∀ w, W x = some w → RawValW w v word) {target' : Lir.Env}
    (bound' : target'[x]? = some word)
    (same : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    RawWordsW W (source.insert x v) target' := by
  refine ⟨fun {y u w} lookup hw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; cases lookup; exact ⟨word, bound', rawVal w hw⟩
  · rename_i ne
    obtain ⟨word', hword, hv⟩ := related.word lookup hw
    exact ⟨word', (same y (dom lookup) ne).trans hword, hv⟩

theorem insert_raw_of (related : RawWordsW W source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {x : Nat} {w : Src.Width}
    (hx : W x = some w) {v : Own.RVal} {word : Lir.Word} (rawVal : RawValW w v word)
    {target' : Lir.Env} (bound' : target'[x]? = some word)
    (same : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    RawWordsW W (source.insert x v) target' :=
  related.insert_raw dom (fun w' hw' => by rw [hx] at hw'; cases hw'; exact rawVal) bound' same

theorem temp (related : RawWordsW W source target) {bound : Nat}
    (dom : ∀ {y v}, source.get? y = some v → y < bound) {t : Nat} (ht : bound ≤ t)
    (u : Lir.Word) : RawWordsW W source (target.insert t u) :=
  related.agree fun lookup _ =>
    Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (dom lookup) ht))

theorem insert_dead (related : RawWordsW W source target) {x : Nat} (notRaw : W x = none)
    (v : Own.RVal) : RawWordsW W (source.insert x v) target := by
  refine ⟨fun {y u w} lookup hw => ?_⟩
  rw [Src.NatMap.get?_insert] at lookup
  split at lookup
  · rename_i e; subst e; rw [notRaw] at hw; cases hw
  · exact related.word lookup hw

end RawWordsW

/-! ### Omitted registers (`OmitW`) -/

/-- Registers omitted from the tagged relation: fused comparisons and width-indexed raw registers. -/
def OmitW (W : Nat → Option Src.Width) (F : Nat → Prop) (y : Nat) : Prop :=
  F y ∨ (W y).isSome

theorem omitW_of_fused {W : Nat → Option Src.Width} {F : Nat → Prop} {y : Nat} (h : F y) :
    OmitW W F y := .inl h

theorem omitW_of_raw {W : Nat → Option Src.Width} {F : Nat → Prop} {y : Nat} {w : Src.Width}
    (h : W y = some w) : OmitW W F y :=
  .inr (by simp [h])

/-! ### Width-parametric slots (`SlotValW` and `SlotsRelW`) -/

/-- A value's word at a tagged (`none`) or width-`sw` raw (`some sw`) slot. -/
def SlotValW (addresses : AddressMap) (w : Option Src.Width) (v : Own.RVal) (word : Lir.Word) :
    Prop :=
  match w with
  | none => valueWord addresses v = some word
  | some sw => RawValW sw v word

theorem SlotValW.tagged {addresses : AddressMap} {v : Own.RVal} {word : Lir.Word} :
    SlotValW addresses none v word ↔ valueWord addresses v = some word :=
  Iff.rfl

theorem SlotValW.raw {addresses : AddressMap} {sw : Src.Width} {v : Own.RVal} {word : Lir.Word} :
    SlotValW addresses (some sw) v word ↔ RawValW sw v word :=
  Iff.rfl

/-- Values' words at width-indexed positions (a missing width defaults to tagged `none`). -/
inductive SlotsRelW (addresses : AddressMap) :
    List (Option Src.Width) → List Own.RVal → List Lir.Word → Prop
  | nil (ws : List (Option Src.Width)) : SlotsRelW addresses ws [] []
  | cons {ws : List (Option Src.Width)} {v : Own.RVal} {vs : List Own.RVal}
      {word : Lir.Word} {words : List Lir.Word} :
      SlotValW addresses (ws.headD none) v word →
      SlotsRelW addresses ws.tail vs words →
      SlotsRelW addresses ws (v :: vs) (word :: words)

theorem SlotsRelW.length_eq {addresses : AddressMap} {ws : List (Option Src.Width)}
    {vs : List Own.RVal} {words : List Lir.Word} (h : SlotsRelW addresses ws vs words) :
    vs.length = words.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem SlotsRelW.of_tagged {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {words : List Lir.Word},
      (∀ w ∈ ws, w = none) →
      ListRel (fun v word => valueWord addresses v = some word) vs words →
      SlotsRelW addresses ws vs words
  | _, _, _, _, .nil => .nil _
  | ws, _, _, h, .cons hv tail => by
    have head : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws => exact h w (by simp)
    refine .cons (by rw [head]; exact hv) (SlotsRelW.of_tagged (fun w hw => ?_) tail)
    cases ws with
    | nil => simp at hw
    | cons w' ws => exact h w (by simp_all)

theorem SlotsRelW.to_tagged {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {words : List Lir.Word},
      (∀ w ∈ ws, w = none) →
      SlotsRelW addresses ws vs words →
      ListRel (fun v word => valueWord addresses v = some word) vs words
  | _, _, _, _, .nil _ => .nil
  | ws, _, _, h, .cons hv tail => by
    have head : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws => exact h w (by simp)
    rw [head] at hv
    refine .cons hv (SlotsRelW.to_tagged (fun w hw => ?_) tail)
    cases ws with
    | nil => simp at hw
    | cons w' ws => exact h w (by simp_all)

/-- Binding a list of parameters at their width-indexed slots preserves `FusedWords` and `RawWordsW`. -/
theorem slotsW_bindParams {addresses : AddressMap} {W : Nat → Option Src.Width}
    {F : Nat → Prop} {bound : Nat} :
    ∀ {params : List Nat} {values : List Own.RVal} {words : List Lir.Word}
      {source : Own.Env} {target : Lir.Env},
      FusedWords addresses (OmitW W F) bound source target →
      RawWordsW W source target →
      SlotsRelW addresses (params.map W) values words →
      params.length = values.length → (∀ x ∈ params, x < bound) →
      ∃ after, Lir.bindParams target params words = some after ∧
        FusedWords addresses (OmitW W F) bound (Own.bindAll source params values) after ∧
        RawWordsW W (Own.bindAll source params values) after
  | [], [], [], _, _, related, raws, _, _, _ => ⟨_, rfl, related, raws⟩
  | x :: params, value :: values, word :: words, source, target, related, raws, .cons hv tail,
      length, real => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at length
    have hx : x < bound := real x (by simp)
    simp only [List.map_cons, List.headD_cons] at hv
    have same : ∀ y, y < bound → y ≠ x → (target.insert x word)[y]? = target[y]? :=
      fun y _ ne => Lir.env_insert_ne _ _ (Ne.symm ne)
    have step : FusedWords addresses (OmitW W F) bound (source.insert x value) (target.insert x word) ∧
        RawWordsW W (source.insert x value) (target.insert x word) := by
      cases hw : W x with
      | none =>
        rw [hw] at hv
        exact ⟨related.bind hx hv, raws.insert_tagged related.dom hw value same⟩
      | some sw =>
        rw [hw] at hv
        have hOm : OmitW W F x := omitW_of_raw hw
        refine ⟨(related.bind_omitted hx hOm value).agree ?_,
          raws.insert_raw_of related.dom hw hv (Lir.env_insert_self ..) same⟩
        intro y u lookup live
        have ne : y ≠ x := fun e => live (e ▸ hOm)
        exact Lir.env_insert_ne _ _ (Ne.symm ne)
    obtain ⟨after, binding, words', raws'⟩ := slotsW_bindParams step.1 step.2
      (by simpa using tail) length (fun y member => real y (by simp [member]))
    exact ⟨after, binding, words', raws'⟩
  | [], _ :: _, _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, [], _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, _ :: _, [], _, _, _, _, hrel, _, _ => by cases hrel

/-! ### `Fir.Shape` representation-flow soundness (`ValRepOk` + `flowOkRep_sound`) -/

/-- Abstract value observer exposing array `ElemKind`s (`none` for polymorphic empty arrays,
`some k` for non-empty arrays with physical kind `k`) and constructor fields for representation
soundness of `Fir.ShapeInfer.flowOkRep`. -/
structure RepModel (α : Type) where
  asArr : α → Option (Option Shape.ElemKind × List α)
  asCtor : α → Option (Key.CtorKey × List α)

/-- A runtime value whose transitively reachable non-empty arrays are all `.boxed`. -/
inductive AllBoxed {α : Type} (rep : RepModel α) : α → Prop
  | arr {v : α} {k : Option Shape.ElemKind} {xs : List α} :
      rep.asArr v = some (k, xs) →
      (∀ k', k = some k' → k' = .boxed) →
      (∀ x ∈ xs, AllBoxed rep x) →
      AllBoxed rep v
  | ctor {v : α} {c : Key.CtorKey} {fs : List α} :
      rep.asArr v = none →
      rep.asCtor v = some (c, fs) →
      (∀ x ∈ fs, AllBoxed rep x) →
      AllBoxed rep v
  | atom {v : α} :
      rep.asArr v = none →
      rep.asCtor v = none →
      AllBoxed rep v

mutual
/-- Logical structural match between a shape and a value (ignoring array `ElemKind`s). -/
inductive ShapeMatches {α : Type} (cert : Fir.Shape.ShapeCert) (rep : RepModel α) :
    Shape.Shape → α → Prop
  | any {v : α} : ShapeMatches cert rep .any v
  | irr {v : α} : ShapeMatches cert rep .irr v
  | nat {v : α} : ShapeMatches cert rep .nat v
  | natLt {b : Nat} {v : α} : ShapeMatches cert rep (.natLt b) v
  | word {w : Src.Width} {v : α} : ShapeMatches cert rep (.word w) v
  | enum {ind : Src.CId} {v : α} : ShapeMatches cert rep (.enum ind) v
  | fn {σ τ : Shape.Shape} {v : α} : ShapeMatches cert rep (.fn σ τ) v
  | arr {e : Shape.Shape} {len : Option Nat} {k : Option Shape.ElemKind} {v : α} {xs : List α} :
      rep.asArr v = some (k, xs) →
      (∀ x ∈ xs, ShapeMatches cert rep e x) →
      ShapeMatches cert rep (.arr e len) v
  | data {d : Nat} {D : Shape.DataDecl Key.CtorKey} {c : Key.CtorKey} {fl : List Shape.Shape}
      {v : α} {fs : List α} :
      cert.data? d = some D → (c, fl) ∈ D.ctors →
      rep.asArr v = none → rep.asCtor v = some (c, fs) →
      ShapesMatch cert rep fl fs →
      ShapeMatches cert rep (.data d) v
  | inter {a b : Shape.Shape} {v : α} :
      ShapeMatches cert rep a v → ShapeMatches cert rep b v →
      ShapeMatches cert rep (.inter a b) v

inductive ShapesMatch {α : Type} (cert : Fir.Shape.ShapeCert) (rep : RepModel α) :
    List Shape.Shape → List α → Prop
  | nil : ShapesMatch cert rep [] []
  | cons {σ : Shape.Shape} {v : α} {σs : List Shape.Shape} {vs : List α} :
      ShapeMatches cert rep σ v → ShapesMatch cert rep σs vs →
      ShapesMatch cert rep (σ :: σs) (v :: vs)
end

mutual
/-- **Representation soundness judgment**: every non-empty array reachable under shape `σ` has
the exact `Shape.ElemKind` predicted by `σ`, and every shape-opaque position (`.any`, `.fn`, etc.)
holds only transitively all-boxed values. -/
inductive ValRepOk {α : Type} (cert : Fir.Shape.ShapeCert) (rep : RepModel α) :
    Shape.Shape → α → Prop
  | any {v : α} : AllBoxed rep v → ValRepOk cert rep .any v
  | irr {v : α} : AllBoxed rep v → ValRepOk cert rep .irr v
  | nat {v : α} : AllBoxed rep v → ValRepOk cert rep .nat v
  | natLt {b : Nat} {v : α} : AllBoxed rep v → ValRepOk cert rep (.natLt b) v
  | word {w : Src.Width} {v : α} : AllBoxed rep v → ValRepOk cert rep (.word w) v
  | enum {ind : Src.CId} {v : α} : AllBoxed rep v → ValRepOk cert rep (.enum ind) v
  | fn {σ τ : Shape.Shape} {v : α} : AllBoxed rep v → ValRepOk cert rep (.fn σ τ) v
  | arr {e : Shape.Shape} {len : Option Nat} {k : Option Shape.ElemKind} {v : α} {xs : List α} :
      rep.asArr v = some (k, xs) →
      (∀ k', k = some k' → k' = e.elemKind) →
      (∀ x ∈ xs, ValRepOk cert rep e x) →
      ValRepOk cert rep (.arr e len) v
  | data {d : Nat} {D : Shape.DataDecl Key.CtorKey} {c : Key.CtorKey} {fl : List Shape.Shape}
      {v : α} {fs : List α} :
      cert.data? d = some D → (c, fl) ∈ D.ctors →
      rep.asArr v = none → rep.asCtor v = some (c, fs) →
      ValsRepOk cert rep fl fs →
      ValRepOk cert rep (.data d) v
  | inter {a b : Shape.Shape} {v : α} :
      ValRepOk cert rep a v → ValRepOk cert rep b v →
      ValRepOk cert rep (.inter a b) v

inductive ValsRepOk {α : Type} (cert : Fir.Shape.ShapeCert) (rep : RepModel α) :
    List Shape.Shape → List α → Prop
  | nil : ValsRepOk cert rep [] []
  | cons {σ : Shape.Shape} {v : α} {σs : List Shape.Shape} {vs : List α} :
      ValRepOk cert rep σ v → ValsRepOk cert rep σs vs →
      ValsRepOk cert rep (σ :: σs) (v :: vs)
end

theorem valRepOk_arr_elemKind {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {e : Shape.Shape} {len : Option Nat} {v : α} (h : ValRepOk cert rep (.arr e len) v) :
    ∃ k xs, rep.asArr v = some (k, xs) ∧ (∀ k', k = some k' → k' = e.elemKind) ∧
      ∀ x ∈ xs, ValRepOk cert rep e x := by
  cases h with
  | arr ha hk he => exact ⟨_, _, ha, hk, he⟩

/-- Extract the per-constructor all-boxed guarantee from `Fir.ShapeInfer.allBoxedTableOk`. -/
theorem allBoxedTableOk_get {cert : Fir.Shape.ShapeCert} {tbl : Array Bool}
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {d : Nat} {D : Shape.DataDecl Key.CtorKey} (hD : cert.data? d = some D)
    (hd : tbl.getD d false = true) {c : Key.CtorKey} {fl : List Shape.Shape}
    (hc : (c, fl) ∈ D.ctors) :
    ∀ σ ∈ fl, Fir.ShapeInfer.shapeAllBoxed tbl σ = true := by
  unfold Fir.ShapeInfer.allBoxedTableOk at htbl
  simp only [Bool.and_eq_true, List.all_eq_true] at htbl
  have hmem : (D, d) ∈ cert.datas.zipIdx := by
    have hlt : d < cert.datas.length := by
      simp only [Fir.Shape.ShapeCert.data?] at hD
      exact (List.getElem?_eq_some_iff.mp hD).1
    have hget : cert.datas[d] = D := (List.getElem?_eq_some_iff.mp hD).2
    have hzip : (cert.datas.zipIdx)[d]? = some (D, d) := by
      simp [hlt, hget]
    exact List.mem_of_getElem? hzip
  have hrow := htbl.2 (D, d) hmem
  simp only [hd, Bool.not_true, Bool.false_or, List.all_eq_true] at hrow
  have hfl := hrow (c, fl) hc
  exact hfl

mutual
/-- Every value satisfying `ValRepOk` at a `shapeAllBoxed` shape is transitively `AllBoxed`. -/
theorem valRepOk_allBoxed {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {σ : Shape.Shape} {v : α} (h : ValRepOk cert rep σ v) :
    Fir.ShapeInfer.shapeAllBoxed tbl σ = true → AllBoxed rep v :=
  match h with
  | .any hb | .irr hb | .nat hb | .natLt hb | .word hb | .enum hb | .fn hb => fun _ => hb
  | .arr hArr hk hElems => fun hbox => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true, beq_iff_eq] at hbox
    exact .arr hArr (fun k' h => (hk k' h).trans hbox.1) fun x hx =>
      valRepOk_allBoxed htbl (hElems x hx) hbox.2
  | .data hD hc hNoArr hCtor hfs => fun hbox => by
    simp only [Fir.ShapeInfer.shapeAllBoxed] at hbox
    have hall := allBoxedTableOk_get htbl hD hbox hc
    exact .ctor hNoArr hCtor (valsRepOk_allBoxed htbl hfs hall)
  | .inter ha _ => fun hbox => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at hbox
    exact valRepOk_allBoxed htbl ha hbox.1

theorem valsRepOk_allBoxed {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {fl : List Shape.Shape} {fs : List α} (h : ValsRepOk cert rep fl fs) :
    (∀ σ ∈ fl, Fir.ShapeInfer.shapeAllBoxed tbl σ = true) → ∀ x ∈ fs, AllBoxed rep x :=
  match h with
  | .nil => fun _ _ hx => nomatch hx
  | .cons hx hxs => fun hall => by
    have h1 := valRepOk_allBoxed htbl hx (hall _ (by simp))
    have h2 := valsRepOk_allBoxed htbl hxs (fun τ hτ => hall τ (by simp [hτ]))
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · exact h2 y hy
end

mutual
/-- Any `AllBoxed` value matching a `shapeAllBoxed` shape satisfies `ValRepOk` at that shape. -/
theorem allBoxed_valRepOk {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {τ : Shape.Shape} {v : α} (hm : ShapeMatches cert rep τ v) :
    Fir.ShapeInfer.shapeAllBoxed tbl τ = true → AllBoxed rep v → ValRepOk cert rep τ v :=
  match hm with
  | .any => fun _ hb => .any hb
  | .irr => fun _ hb => .irr hb
  | .nat => fun _ hb => .nat hb
  | .natLt => fun _ hb => .natLt hb
  | .word => fun _ hb => .word hb
  | .enum => fun _ hb => .enum hb
  | .fn => fun _ hb => .fn hb
  | .arr hArr hElems => fun hbox hb => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true, beq_iff_eq] at hbox
    cases hb with
    | arr hArr' hk' hxs =>
      rw [hArr'] at hArr
      cases hArr
      exact .arr hArr' (fun k' h => (hk' k' h).trans hbox.1.symm) fun x hx =>
        allBoxed_valRepOk htbl (hElems x hx) hbox.2 (hxs x hx)
    | ctor hNoArr _ _ => rw [hNoArr] at hArr; cases hArr
    | atom hNoArr _ => rw [hNoArr] at hArr; cases hArr
  | .data hD hc hNoArr hCtor hfs => fun hbox hb => by
    simp only [Fir.ShapeInfer.shapeAllBoxed] at hbox
    have hall := allBoxedTableOk_get htbl hD hbox hc
    cases hb with
    | arr hArr _ => rw [hArr] at hNoArr; cases hNoArr
    | ctor _ hCtor' hxs =>
      rw [hCtor'] at hCtor
      cases hCtor
      exact .data hD hc hNoArr hCtor' (allBoxed_valsRepOk htbl hfs hall hxs)
    | atom _ hNoCtor => rw [hNoCtor] at hCtor; cases hCtor
  | .inter ha hb' => fun hbox hb => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at hbox
    exact .inter (allBoxed_valRepOk htbl ha hbox.1 hb) (allBoxed_valRepOk htbl hb' hbox.2 hb)

theorem allBoxed_valsRepOk {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {fl : List Shape.Shape} {fs : List α} (hm : ShapesMatch cert rep fl fs) :
    (∀ σ ∈ fl, Fir.ShapeInfer.shapeAllBoxed tbl σ = true) →
    (∀ x ∈ fs, AllBoxed rep x) → ValsRepOk cert rep fl fs :=
  match hm with
  | .nil => fun _ _ => .nil
  | .cons hx hxs => fun hall hbx =>
    .cons (allBoxed_valRepOk htbl hx (hall _ (by simp)) (hbx _ (by simp)))
      (allBoxed_valsRepOk htbl hxs (fun τ hτ => hall τ (by simp [hτ]))
        fun y hy => hbx y (by simp [hy]))
end

/-- **Representation-flow soundness under weakening (`Shape.le`)**: if `σ ≤ τ` and
`flowOkRep tbl σ τ = true` under a verified `allBoxedTableOk cert tbl`, then `ValRepOk` transfers
from `σ` to `τ` unconditionally. -/
theorem flowOkRep_sound {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {σ τ : Shape.Shape} {v : α},
      σ.le τ = true →
      Fir.ShapeInfer.flowOkRep tbl σ τ = true →
      ValRepOk cert rep σ v → ValRepOk cert rep τ v
  | .any, .any, _, _, _, h => h
  | .any, .irr, _, hle, _, _ | .any, .nat, _, hle, _, _ | .any, .natLt _, _, hle, _, _
  | .any, .word _, _, hle, _, _ | .any, .enum _, _, hle, _, _ | .any, .data _, _, hle, _, _
  | .any, .fn _ _, _, hle, _, _ | .any, .arr _ _, _, hle, _, _ | .any, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .irr, .any, _, _, _, .irr hb => .any hb
  | .irr, .irr, _, _, _, h => h
  | .irr, .nat, _, hle, _, _ | .irr, .natLt _, _, hle, _, _ | .irr, .word _, _, hle, _, _
  | .irr, .enum _, _, hle, _, _ | .irr, .data _, _, hle, _, _ | .irr, .fn _ _, _, hle, _, _
  | .irr, .arr _ _, _, hle, _, _ | .irr, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .nat, .any, _, _, _, .nat hb => .any hb
  | .nat, .nat, _, _, _, h => h
  | .nat, .irr, _, hle, _, _ | .nat, .natLt _, _, hle, _, _ | .nat, .word _, _, hle, _, _
  | .nat, .enum _, _, hle, _, _ | .nat, .data _, _, hle, _, _ | .nat, .fn _ _, _, hle, _, _
  | .nat, .arr _ _, _, hle, _, _ | .nat, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .natLt _, .any, _, _, _, .natLt hb => .any hb
  | .natLt _, .nat, _, _, _, .natLt hb => .nat hb
  | .natLt _, .natLt _, _, _, _, .natLt hb => .natLt hb
  | .natLt _, .word _, _, _, _, .natLt hb => .word hb
  | .natLt _, .irr, _, hle, _, _ | .natLt _, .enum _, _, hle, _, _ | .natLt _, .data _, _, hle, _, _
  | .natLt _, .fn _ _, _, hle, _, _ | .natLt _, .arr _ _, _, hle, _, _
  | .natLt _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .word _, .any, _, _, _, .word hb => .any hb
  | .word _, .nat, _, _, _, .word hb => .nat hb
  | .word _, .natLt _, _, _, _, .word hb => .natLt hb
  | .word w, .word w', _, hle, _, .word hb => by
    have : w = w' := by simpa [Shape.Shape.le] using hle
    subst this; exact .word hb
  | .word _, .irr, _, hle, _, _ | .word _, .enum _, _, hle, _, _ | .word _, .data _, _, hle, _, _
  | .word _, .fn _ _, _, hle, _, _ | .word _, .arr _ _, _, hle, _, _
  | .word _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .enum _, .any, _, _, _, .enum hb => .any hb
  | .enum i, .enum j, _, hle, _, .enum hb => by
    have : i = j := by simpa [Shape.Shape.le] using hle
    subst this; exact .enum hb
  | .enum _, .irr, _, hle, _, _ | .enum _, .nat, _, hle, _, _ | .enum _, .natLt _, _, hle, _, _
  | .enum _, .word _, _, hle, _, _ | .enum _, .data _, _, hle, _, _ | .enum _, .fn _ _, _, hle, _, _
  | .enum _, .arr _ _, _, hle, _, _ | .enum _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .data d, .any, _, _, hflow, h => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Fir.ShapeInfer.shapeAllBoxed, Bool.and_true] at hflow
    exact .any (valRepOk_allBoxed htbl h hflow)
  | .data d, .data d', _, hle, _, h => by
    have : d = d' := by simpa [Shape.Shape.le] using hle
    subst this; exact h
  | .data _, .irr, _, hle, _, _ | .data _, .nat, _, hle, _, _ | .data _, .natLt _, _, hle, _, _
  | .data _, .word _, _, hle, _, _ | .data _, .enum _, _, hle, _, _ | .data _, .fn _ _, _, hle, _, _
  | .data _, .arr _ _, _, hle, _, _ | .data _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .fn _ _, .any, _, _, _, .fn hb => .any hb
  | .fn a b, .fn c d, _, hle, _, .fn hb => by
    simp only [Shape.Shape.le, beq_iff_eq, Shape.Shape.fn.injEq] at hle
    obtain ⟨rfl, rfl⟩ := hle
    exact .fn hb
  | .fn _ _, .irr, _, hle, _, _ | .fn _ _, .nat, _, hle, _, _ | .fn _ _, .natLt _, _, hle, _, _
  | .fn _ _, .word _, _, hle, _, _ | .fn _ _, .enum _, _, hle, _, _ | .fn _ _, .data _, _, hle, _, _
  | .fn _ _, .arr _ _, _, hle, _, _ | .fn _ _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .arr e n, .any, _, _, hflow, h => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Fir.ShapeInfer.shapeAllBoxed, Bool.and_true] at hflow
    exact .any (valRepOk_allBoxed htbl h (by simpa [Fir.ShapeInfer.shapeAllBoxed] using hflow))
  | .arr e n, .arr e' n', _, hle, hflow, .arr hArr hk hElems => by
    simp only [Shape.Shape.le, Bool.and_eq_true] at hle
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true, beq_iff_eq] at hflow
    exact .arr hArr (fun k' h => (hk k' h).trans hflow.1) fun x hx =>
      flowOkRep_sound htbl hle.1 hflow.2 (hElems x hx)
  | .arr _ _, .irr, _, hle, _, _ | .arr _ _, .nat, _, hle, _, _ | .arr _ _, .natLt _, _, hle, _, _
  | .arr _ _, .word _, _, hle, _, _ | .arr _ _, .enum _, _, hle, _, _ | .arr _ _, .data _, _, hle, _, _
  | .arr _ _, .fn _ _, _, hle, _, _ | .arr _ _, .inter _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle
  | .inter a b, .any, _, _, hflow, .inter ha hb => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · exact flowOkRep_sound htbl (Shape.Shape.le_any a) hfa ha
    · exact flowOkRep_sound htbl (Shape.Shape.le_any b) hfb hb
  | .inter a b, .inter c d, _, hle, _, h => by
    simp only [Shape.Shape.le, beq_iff_eq, Shape.Shape.inter.injEq] at hle
    obtain ⟨rfl, rfl⟩ := hle
    exact h
  | .inter _ _, .irr, _, hle, _, _ | .inter _ _, .nat, _, hle, _, _
  | .inter _ _, .natLt _, _, hle, _, _ | .inter _ _, .word _, _, hle, _, _
  | .inter _ _, .enum _, _, hle, _, _ | .inter _ _, .data _, _, hle, _, _
  | .inter _ _, .fn _ _, _, hle, _, _ | .inter _ _, .arr _ _, _, hle, _, _ => by
    simp [Shape.Shape.le] at hle

theorem flowOkRep_inter_right (tbl : Array Bool) (σ c d : Shape.Shape)
    (h : ∀ a b, σ ≠ .inter a b) :
    Fir.ShapeInfer.flowOkRep tbl σ (.inter c d) =
      (Fir.ShapeInfer.flowOkRep tbl σ c && Fir.ShapeInfer.flowOkRep tbl σ d) := by
  cases σ with
  | inter a b => exact absurd rfl (h a b)
  | arr _ _ | data _ | any | irr | nat | natLt _ | word _ | enum _ | fn _ _ => rfl

/-- **General representation-flow soundness** (without requiring `σ.le τ = true`): if a value has
representation `σ`, matches the logical structure of `τ`, and `flowOkRep tbl σ τ = true`, then it
has representation `τ`. -/
theorem flowOkRep_sound_matches {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {σ τ : Shape.Shape} {v : α},
      Fir.ShapeInfer.flowOkRep tbl σ τ = true →
      ShapeMatches cert rep τ v →
      ValRepOk cert rep σ v → ValRepOk cert rep τ v
  | .inter a b, τ, v, hflow, hm, .inter ha hb => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · exact flowOkRep_sound_matches htbl hfa hm ha
    · exact flowOkRep_sound_matches htbl hfb hm hb
  | σ, .inter c d, v, hflow, .inter hmc hmd, hrep => by
    cases σ with
    | inter a b =>
      simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.or_eq_true] at hflow
      cases hrep with
      | inter ha hb =>
        rcases hflow with hfa | hfb
        · exact flowOkRep_sound_matches htbl hfa (.inter hmc hmd) ha
        · exact flowOkRep_sound_matches htbl hfb (.inter hmc hmd) hb
    | _ =>
      rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at hflow
      exact .inter
        (flowOkRep_sound_matches htbl hflow.1 hmc hrep)
        (flowOkRep_sound_matches htbl hflow.2 hmd hrep)
  | .arr e n, .arr e' n', v, hflow, .arr hArrM hElemsM, .arr hArr hk hElems => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true, beq_iff_eq] at hflow
    rw [hArr] at hArrM
    cases hArrM
    exact .arr hArr (fun k' h => (hk k' h).trans hflow.1) fun x hx =>
      flowOkRep_sound_matches htbl hflow.2 (hElemsM x hx) (hElems x hx)
  | .data d, .data d', v, hflow, hm, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hflow
    rcases hflow with rfl | ⟨hd, hd'⟩
    · exact hrep
    · exact allBoxed_valRepOk htbl hm hd' (valRepOk_allBoxed htbl hrep hd)
  | .any, τ, v, hflow, hm, hrep | .irr, τ, v, hflow, hm, hrep | .nat, τ, v, hflow, hm, hrep
  | .natLt _, τ, v, hflow, hm, hrep | .word _, τ, v, hflow, hm, hrep | .enum _, τ, v, hflow, hm, hrep
  | .fn _ _, τ, v, hflow, hm, hrep => by
    cases τ with
    | inter c d =>
      rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at hflow
      cases hm with
      | inter hmc hmd =>
        exact .inter
          (flowOkRep_sound_matches htbl hflow.1 hmc hrep)
          (flowOkRep_sound_matches htbl hflow.2 hmd hrep)
    | _ =>
      simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true] at hflow
      exact allBoxed_valRepOk htbl hm hflow.2 (valRepOk_allBoxed htbl hrep hflow.1)
  | .arr e n, .any, v, hflow, hm, hrep | .arr e n, .irr, v, hflow, hm, hrep
  | .arr e n, .nat, v, hflow, hm, hrep | .arr e n, .natLt _, v, hflow, hm, hrep
  | .arr e n, .word _, v, hflow, hm, hrep | .arr e n, .enum _, v, hflow, hm, hrep
  | .arr e n, .data _, v, hflow, hm, hrep | .arr e n, .fn _ _, v, hflow, hm, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true] at hflow
    exact allBoxed_valRepOk htbl hm hflow.2 (valRepOk_allBoxed htbl hrep hflow.1)
  | .data d, .any, v, hflow, hm, hrep | .data d, .irr, v, hflow, hm, hrep
  | .data d, .nat, v, hflow, hm, hrep | .data d, .natLt _, v, hflow, hm, hrep
  | .data d, .word _, v, hflow, hm, hrep | .data d, .enum _, v, hflow, hm, hrep
  | .data d, .arr _ _, v, hflow, hm, hrep | .data d, .fn _ _, v, hflow, hm, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true] at hflow
    exact allBoxed_valRepOk htbl hm hflow.2 (valRepOk_allBoxed htbl hrep hflow.1)
termination_by σ τ => sizeOf σ + sizeOf τ

end IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
