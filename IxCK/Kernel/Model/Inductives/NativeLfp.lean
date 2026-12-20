module

public import IxCK.Kernel.Model.Cover
public import IxCK.Kernel.Model.Annot.LfpAcc
public import IxCK.Kernel.Model.Inductives.FixData
public import IxCK.Kernel.Model.Inductives.FixChains
public import IxCK.Kernel.Model.Inductives.FixAssemblyKit
public import IxCK.Kernel.Model.Inductives.BlockHoleRead
public import IxCK.Kernel.Model.Inductives.BlockCtorReads
public import IxCK.Kernel.Model.Inductives.FixRecRead
public import IxCK.Kernel.Model.Inductives.FixEntryLaw
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.Annot.CanonCrest
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Model.Inductives.Scope

public section

/-!
# The 1-member LFP datum for a direct native inductive

A one-member telescope-former native inductive whose stored former carries populated
`all`/`ctors`/`nparams` metadata has a 1-member `LfpDatum` (`nativeLfpDatum`) whose
carrier agrees with `fixFamI` on the nose:

* `nativeLfpDatum`: `k = 1`, `N = 1`, `names = [T]`, operator `famFI`, injections
  `if w = 0 then pt else inj j (mkTower (fs ++ [pt]))`, fields `chainHGo` (ordinary
  fields lifted by 1 past the single hole, recursive/reflexive fields reading the hole
  under their telescope), result indices lifted by 1 past the hole.
* `nativeLfp_clause`: proves `LfpClause` from `XChainsOk`, `ChainsRealI`, `ChainFacts`,
  and the native former/constructor leaves (`nativeTyAVI`, `sumMkAV`), with accessibility
  proved via `LfpDatum.fitAcc_holeOp`.
* `nativeLfp_stored`, `nativeLfp_reads`, `nativeLfp_ctorReads`, `nativeLfp_own`: the
  four records required by `EnvModelM.addLfp` and `LfpCover.addLfp`.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal RecFieldKind IndCaps
  NativeParts NestCtx instPisWith nestCanonSub)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Lifting a telescope past a single hole binder -/

/-- Lift a binder telescope by `1` starting at cutoff `c` (inserting one hole binder). -/
@[expose] def liftTele1 : Nat → List (Nat × Nat × AnnotTerm) → List (Nat × Nat × AnnotTerm)
  | _, [] => []
  | c, (b1, b2, A) :: rest => (b1, b2, A.liftN 1 c) :: liftTele1 (c + 1) rest

/-- A recursive or reflexive slot's hole reading at field position `i`. -/
@[expose] def slotH (tl : List (Nat × Nat × AnnotTerm)) (Eis : List AnnotTerm) (i : Nat) :
    AnnotTerm :=
  mkPisAV (liftTele1 i tl)
    (AnnotTerm.mkAppN (.bvar (i + tl.length)) (Eis.map (·.liftN 1 (i + tl.length))))

/-- One constructor's field readings with holes, from position `i`. -/
@[expose] def chainHGo (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) : List AnnotTerm → Nat → List AnnotTerm
  | [], _ => []
  | F :: Fs, i =>
    (if rs.getD i false then slotH (tls.getD i []) (Eis.getD i []) i
     else F.liftN 1 i) :: chainHGo rs tls Eis Fs (i + 1)

theorem chainHGo_length (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) :
    ∀ (Fs : List AnnotTerm) (i : Nat), (chainHGo rs tls Eis Fs i).length = Fs.length
  | [], _ => rfl
  | _ :: Fs, i => by simp [chainHGo, chainHGo_length rs tls Eis Fs (i + 1)]

theorem chainHGo_getElem? (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) :
    ∀ (Fs : List AnnotTerm) (i k : Nat),
      (chainHGo rs tls Eis Fs i)[k]? = (Fs[k]?).map fun F =>
        if rs.getD (i + k) false then slotH (tls.getD (i + k) []) (Eis.getD (i + k) []) (i + k)
        else F.liftN 1 (i + k)
  | [], _, _ => by simp [chainHGo]
  | F :: Fs, i, 0 => by simp [chainHGo]
  | _ :: Fs, i, k + 1 => by
    simp only [chainHGo, List.getElem?_cons_succ]
    rw [chainHGo_getElem? rs tls Eis Fs (i + 1) k, show i + 1 + k = i + (k + 1) by omega]

theorem liftTele1_length : ∀ (c : Nat) (tl : List (Nat × Nat × AnnotTerm)),
    (liftTele1 c tl).length = tl.length
  | _, [] => rfl
  | c, (_, _, _) :: rest => by simp [liftTele1, liftTele1_length (c + 1) rest]

theorem liftTele1_bits : ∀ {c : Nat} {tl : List (Nat × Nat × AnnotTerm)} {w : Nat},
    (∀ d ∈ tl, d.2.1 = 0 ↔ w = 0) →
    ∀ d ∈ liftTele1 c tl, d.2.1 = 0 ↔ w = 0
  | _, [], _, _, _, h => nomatch h
  | c, (b1, b2, A) :: rest, _, hb, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hb (b1, b2, A) List.mem_cons_self
    · exact liftTele1_bits (c := c + 1) (fun d' hd' => hb d' (List.mem_cons_of_mem _ hd')) d hd

/-! ## The 1-member datum and its carrier -/

/-- **The 1-member `LfpDatum` of a direct native inductive**. -/
@[expose] noncomputable def nativeLfpDatum (T : Key md) (nP nIdx : Nat) (resSort : Level)
    (ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
    (uAV : (LevelParam → Nat) → Nat) (ctorsA : List (ConstantVal md × Nat))
    (ksF : Nat → List RecFieldKind)
    (Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm))))
    (Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm)))
    (Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)) : LfpDatum md V where
  names := [T]
  k := 1
  N := 1
  w := fun ψ => resSort.eval ψ
  params := fun ψ => ((ppsAll ψ).take nP).map (·.2.2)
  pars := fun _ ψ => ((ppsAll ψ).take nP).map (·.2.2)
  ids := fun _ ψ => ((ppsAll ψ).drop nP).map (·.2.2)
  u := fun _ ψ => uAV ψ
  Φ := fun ψ ρp X _ =>
    famFI (uAV ψ) (resSort.eval ψ) ρp (((ppsAll ψ).drop nP).map (·.2.2)) nIdx
      (rssOfK ksF ctorsA.length) (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ) (X 0)
  inj := fun ψ _ j fs =>
    if resSort.eval ψ = 0 then (pt : V) else inj j (mkTower (fs ++ [pt]))
  nctors := fun _ => ctorsA.length
  ctorName := fun _ j => (ctorsA.getD j default).1.name
  fields := fun ψ _ j =>
    chainHGo ((rssOfK ksF ctorsA.length).getD j []) ((Tlss₀ ψ).getD j [])
      ((Eiss₀ ψ).getD j []) ((Fss₀ ψ).getD j []) 0
  resIdx := fun ψ _ j =>
    ((Ess₀ ψ).getD j []).map (·.liftN 1 ((Fss₀ ψ).getD j []).length)

theorem nativeLfp_frame {T : Key md} {nP nIdx : Nat} {resSort : Level}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (ψ : LevelParam → Nat) (ρp X : Nat → V) :
    (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀).frame
        ψ ρp X
      = cons (holeFam ρp (((ppsAll ψ).drop nP).map (·.2.2)) fun vs =>
          app (X 0) (tupW (uAV ψ) vs)) ρp := by
  show consList [holeFam ρp _ _] ρp = _
  rw [consList_cons, consList_nil]
  rfl

/-- **1-component `lfpTuple` equals `lfpFamSet`**: when a tuple operator of width `1` acts
only through `X 0` and agrees with `app F` on `famSpace`, its least pre-fixed tuple's sole
component is `lfpFamSet`. -/
theorem lfpTuple_one_eq_lfpFamSet {w : Nat} {I F : V} {G : V → V}
    (hG : ∀ X, X ∈ˢ famSpace w I → app F X = G X)
    (hclosed : ∃ L, IsClosedFam w I F L) :
    lfpTuple w 1 (fun _ => I) (fun X _ => G (X 0)) 0 = lfpFamSet w I F := by
  have hiff : ∀ X : Nat → V,
      IsClosedTuple w 1 (fun _ => I) (fun Y _ => G (Y 0)) X ↔ IsClosedFam w I F (X 0) := by
    intro X
    constructor
    · rintro ⟨h1, h2⟩
      have hX0 : X 0 ∈ˢ famSpace w I := h1 0 Nat.one_pos
      refine ⟨hX0, ?_⟩
      rw [hG (X 0) hX0]
      exact h2 0 Nat.one_pos
    · rintro ⟨hX0, hle⟩
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · obtain rfl : m = 0 := by omega
        exact hX0
      · obtain rfl : m = 0 := by omega
        change FamLe I (G (X 0)) (X 0)
        rw [← hG (X 0) hX0]
        exact hle
  have hclT : ∃ L, IsClosedTuple w 1 (fun _ => I) (fun Y _ => G (Y 0)) L := by
    obtain ⟨L, hL⟩ := hclosed
    exact ⟨fun _ => L, (hiff _).mpr hL⟩
  refine famSpace_ext (lfpTuple_mem w 1 _ _ 0 Nat.one_pos) (lfpFamSet_mem w I F) fun i hi => ?_
  refine ext fun x => ?_
  rw [mem_app_lfpTuple hclT hi, mem_app_lfpFamSet hclosed hi]
  constructor
  · intro h X hX
    exact h (fun _ => X) ((hiff _).mpr hX)
  · intro h X hX
    exact h (X 0) ((hiff X).mp hX)

/-! ## Evaluating `chainHGo` against `chainXIGo` and `slotSet` -/

/-- Lifting by `1` at `as.length` skips the single hole binder `H` under `as`. -/
theorem interp_lift1_hole (F : AnnotTerm) (as : List V) (H : V) (ρp : Nat → V) :
    interp V (consList as (cons H ρp)) (F.liftN 1 as.length) = interp V (consList as ρp) F := by
  rw [interp_liftN, shiftE_consList_len, shiftE_succ_cons, shiftE_zero_zero]

theorem wellDenoted_lift1_hole (F : AnnotTerm) (as : List V) (H : V) (ρp : Nat → V) :
    WellDenoted V (consList as (cons H ρp)) (F.liftN 1 as.length) ↔
      WellDenoted V (consList as ρp) F := by
  rw [WellDenoted_liftN, shiftE_consList_len, shiftE_succ_cons, shiftE_zero_zero]

/-- `SpineFit` along `liftTele1` matches `SpineFit` along `tl`. -/
theorem spineFit_liftTele1 {ρp : Nat → V} (H : V) :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (as bs : List V),
      SpineFit (consList as (cons H ρp)) ((liftTele1 as.length tl).map (·.2.2)) bs ↔
        SpineFit (consList as ρp) (tl.map (·.2.2)) bs
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => by simp [liftTele1, SpineFit]
  | (_, _, A) :: tl, as, b :: bs => by
    simp only [liftTele1, List.map_cons, SpineFit]
    rw [interp_lift1_hole, consList_snoc', consList_snoc']
    have := spineFit_liftTele1 (ρp := ρp) H tl (as ++ [b]) bs
    rw [length_snoc'] at this
    rw [this]

/-- `piTele` along `liftTele1` equals `piTele` along `tl`. -/
theorem piTele_liftTele1 {w : Nat} {ρp : Nat → V} (H : V) {B : List V → V} :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (as acc : List V),
      piTele w (teleOfFields (consList as (cons H ρp)) ((liftTele1 as.length tl).map (·.2.2))) B acc
        = piTele w (teleOfFields (consList as ρp) (tl.map (·.2.2))) B acc
  | [], _, _ => rfl
  | (_, _, A) :: tl, as, acc => by
    show piR w (interp V (consList as (cons H ρp)) (A.liftN 1 as.length))
        (fun a => piTele w (teleOfFields (cons a (consList as (cons H ρp)))
          ((liftTele1 (as.length + 1) tl).map (·.2.2))) B (acc ++ [a]))
      = piR w (interp V (consList as ρp) A)
        (fun a => piTele w (teleOfFields (cons a (consList as ρp))
          (tl.map (·.2.2))) B (acc ++ [a]))
    rw [interp_lift1_hole]
    refine piR_congr fun a _ => ?_
    rw [consList_snoc', consList_snoc']
    have := piTele_liftTele1 (w := w) (ρp := ρp) H (B := B) tl (as ++ [a]) (acc ++ [a])
    rw [length_snoc'] at this
    exact this

/-- `slotH` at a hole `H = holeFam ρp Ids (fun vs => app X (tupW u vs))` has the exact same
interpretation as `slotSet`. -/
theorem slotH_interp {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {tl : List (Nat × Nat × AnnotTerm)} {Eis : List AnnotTerm} {as : List V} {X : V}
    (hbits : ∀ d ∈ tl, d.2.1 = 0 ↔ w = 0)
    (hfit : SlotFit u w ρp Ids tl Eis as) :
    interp V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (slotH tl Eis as.length)
      = slotSet w u (consList as ρp) tl Eis X := by
  let H := holeFam ρp Ids fun vs => app X (tupW u vs)
  unfold slotH slotSet
  rw [← piTele_liftTele1 H tl as []]
  refine interp_mkPisAV_piTele (v := w) ?_ ?_
  · have hgo : ∀ (c : Nat) (tl' : List (Nat × Nat × AnnotTerm)),
        (∀ d ∈ tl', d.2.1 = 0 ↔ w = 0) →
        ∀ d ∈ liftTele1 c tl', d.2.1 = 0 ↔ w = 0 := by
      intro c tl' hb
      induction tl' generalizing c with
      | nil => intro d hd; exact nomatch hd
      | cons x xs ih =>
        obtain ⟨b1, b2, A⟩ := x
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hb (b1, b2, A) List.mem_cons_self
        · exact ih (c + 1) (fun y hy => hb y (List.mem_cons_of_mem _ hy)) d hd'
    exact hgo as.length tl hbits
  · intro bs hbs
    rw [spineFit_liftTele1 H tl as bs] at hbs
    have hlen : bs.length = tl.length := by have := hbs.length_eq; simpa using this
    obtain ⟨_, hsp⟩ := hfit.2.2 bs hbs
    simp only [List.nil_append]
    rw [← consList_append, interp_mkAppN_foldl, interp_bvar,
      show as.length + tl.length = (as ++ bs).length by simp [hlen]]
    have hb : consList (as ++ bs) (cons H ρp) (as ++ bs).length = H := by
      have := consList_apply_add (as ++ bs) (cons H ρp) 0
      rwa [Nat.zero_add] at this
    rw [hb, List.map_map]
    have hmap : Eis.map (interp V (consList (as ++ bs) (cons H ρp)) ∘
          fun E => E.liftN 1 (as ++ bs).length)
        = Eis.map (interp V (consList (as ++ bs) ρp)) :=
      List.map_congr_left fun E _ => interp_lift1_hole E (as ++ bs) H ρp
    rw [hmap, holeFam_app _ hsp, consList_append]

/-- `holeFam` applied to a fitting spine of well-denoted index expressions is `WellDenoted`. -/
theorem wellDenoted_mkAppN_hole {u : Nat} {ρp : Nat → V} {Ids : List AnnotTerm} {X : V}
    {σ : Nat → V} :
    ∀ {Eis : List AnnotTerm} {Fs : List AnnotTerm} {pre : List V},
      SpineFit ρp Ids (pre ++ Eis.map (interp V σ)) →
      (∀ E ∈ Eis, WellDenoted V σ E) →
      Fs = Ids.drop pre.length →
      ∀ (f : AnnotTerm),
        WellDenoted V σ f →
        interp V σ f = holeFam (consList pre ρp) Fs (fun vs => app X (tupW u (pre ++ vs))) →
        WellDenoted V σ (AnnotTerm.mkAppN f Eis)
  | [], _, _, _, _, _, _, hwf, _ => hwf
  | E :: Eis, Fs, pre, hsp, hokE, hFs, f, hwf, hf => by
    have hlt : pre.length < Ids.length := by
      have hl := hsp.length_eq
      simp only [List.length_append, List.length_map, List.length_cons] at hl
      omega
    have hdrop : Ids.drop pre.length = Ids[pre.length] :: Ids.drop (pre.length + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hFs, hdrop] at hf
    have hsp' : SpineFit ρp (Ids.take pre.length ++ Ids.drop pre.length)
        (pre ++ (interp V σ E :: Eis.map (interp V σ))) := by
      rwa [List.take_append_drop]
    obtain ⟨as₁, as₂, heq, h1, h2⟩ := spineFit_append_inv hsp'
    have hlen1 : as₁.length = pre.length := by
      rw [h1.length_eq, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hlt)
    have hpreEq : pre = as₁ := by
      have := congrArg (List.take pre.length) heq
      rw [List.take_left, List.take_append, List.take_of_length_le (Nat.le_of_eq hlen1),
        hlen1, Nat.sub_self, List.take_zero, List.append_nil] at this
      exact this
    subst hpreEq
    have htailEq : interp V σ E :: Eis.map (interp V σ) = as₂ :=
      List.append_cancel_left heq
    rw [hdrop, ← htailEq] at h2
    obtain ⟨hEmem, _⟩ := h2
    have hwfApp : WellDenoted V σ (.app f E) := by
      rw [WellDenoted_app]
      refine ⟨hwf, hokE E List.mem_cons_self, 1, interp V (consList pre ρp) Ids[pre.length],
        fun a => sing (holeFam (cons a (consList pre ρp)) (Ids.drop (pre.length + 1))
          (fun vs => app X (tupW u (pre ++ (a :: vs))))), ?_, hEmem, fun h0 => absurd h0 Nat.one_ne_zero⟩
      rw [hf]
      exact lamR_mem fun _ _ => mem_sing.mpr rfl
    have hvalApp : interp V σ (.app f E)
        = holeFam (consList (pre ++ [interp V σ E]) ρp) (Ids.drop (pre ++ [interp V σ E]).length)
            (fun vs => app X (tupW u ((pre ++ [interp V σ E]) ++ vs))) := by
      rw [interp_app, hf, holeFam, app_lamR_pos (by decide) hEmem, consList_snoc', length_snoc']
      congr 1
      funext vs
      rw [List.append_assoc, List.singleton_append]
    exact wellDenoted_mkAppN_hole (pre := pre ++ [interp V σ E])
      (by rwa [List.append_assoc, List.singleton_append])
      (fun E' hE' => hokE E' (List.mem_cons_of_mem _ hE')) rfl (.app f E) hwfApp hvalApp

/-- `slotH` is `WellDenoted` and small in `univ w` at a fitting `SlotFit` and `X ∈ famSpace w`. -/
theorem slotH_ok {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {tl : List (Nat × Nat × AnnotTerm)} {Eis : List AnnotTerm} {as : List V} {X : V}
    (hX : X ∈ˢ famSpace w (idxSet u ρp Ids))
    (hbits : ∀ d ∈ tl, d.2.1 = 0 ↔ w = 0)
    (hfit : SlotFit u w ρp Ids tl Eis as) :
    WellDenoted V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (slotH tl Eis as.length) ∧
      (w ≠ 0 → interp V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (slotH tl Eis as.length) ∈ˢ (univ w : V)) := by
  let H := holeFam ρp Ids fun vs => app X (tupW u vs)
  have hwd : WellDenoted V (consList as (cons H ρp)) (slotH tl Eis as.length) := by
    unfold slotH
    have key : ∀ (tl' : List (Nat × Nat × AnnotTerm)) (pre : List V),
        FieldsOkB w (consList (as ++ pre) ρp) (tl'.map (·.2.2)) →
        (∀ bs, SpineFit (consList (as ++ pre) ρp) (tl'.map (·.2.2)) bs →
          (∀ E ∈ Eis, WellDenoted V (consList (as ++ (pre ++ bs)) ρp) E) ∧
          SpineFit ρp Ids (Eis.map (interp V (consList (as ++ (pre ++ bs)) ρp)))) →
        WellDenoted V (consList (as ++ pre) (cons H ρp))
          (mkPisAV (liftTele1 (as ++ pre).length tl')
            (AnnotTerm.mkAppN (.bvar ((as ++ pre).length + tl'.length))
              (Eis.map (·.liftN 1 ((as ++ pre).length + tl'.length))))) := by
      intro tl'
      induction tl' with
      | nil =>
        intro pre _ hsp
        simp only [liftTele1, mkPisAV, List.length_nil, Nat.add_zero]
        have hsp0 := hsp [] trivial
        rw [List.append_nil] at hsp0
        have hmap : (Eis.map (·.liftN 1 (as ++ pre).length)).map
              (interp V (consList (as ++ pre) (cons H ρp)))
            = Eis.map (interp V (consList (as ++ pre) ρp)) := by
          rw [List.map_map]
          exact List.map_congr_left fun E _ => interp_lift1_hole E (as ++ pre) H ρp
        refine wellDenoted_mkAppN_hole (u := u) (ρp := ρp) (Ids := Ids) (X := X) (pre := [])
          (by rw [List.nil_append, hmap]; exact hsp0.2) ?_ rfl (.bvar (as ++ pre).length) trivial ?_
        · intro E' hE'
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hE'
          exact (wellDenoted_lift1_hole E (as ++ pre) H ρp).mpr (hsp0.1 E hE)
        · rw [interp_bvar]
          have := consList_apply_add (as ++ pre) (cons H ρp) 0
          rw [Nat.zero_add] at this
          exact this
      | cons d rest ih =>
        obtain ⟨b1, b2, A⟩ := d
        intro pre hok hsp
        simp only [liftTele1, mkPisAV, List.length_cons, WellDenoted_pi]
        simp only [List.map_cons, FieldsOkB] at hok
        refine ⟨(wellDenoted_lift1_hole A (as ++ pre) H ρp).mpr hok.1, fun a ha => ?_⟩
        rw [interp_lift1_hole A (as ++ pre) H ρp] at ha
        have h1 : cons a (consList (as ++ pre) (cons H ρp))
            = consList (as ++ (pre ++ [a])) (cons H ρp) := by
          rw [← List.append_assoc, consList_snoc']
        have h2 : cons a (consList (as ++ pre) ρp)
            = consList (as ++ (pre ++ [a])) ρp := by
          rw [← List.append_assoc, consList_snoc']
        rw [h1]
        have hlen : (as ++ (pre ++ [a])).length = (as ++ pre).length + 1 := by simp; omega
        have hlen2 : (as ++ pre).length + (rest.length + 1)
            = (as ++ (pre ++ [a])).length + rest.length := by rw [hlen]; omega
        rw [hlen2, ← hlen]
        exact ih (pre ++ [a]) (by rw [← h2]; exact hok.2.2 a ha) fun bs hbs => by
          have hsp' := hsp (a :: bs) ⟨ha, by rwa [h2]⟩
          rwa [List.append_assoc, List.singleton_append]
    have h := key tl [] (by rw [List.append_nil]; exact hfit.1) (fun bs hbs => by
      rw [List.append_nil] at hbs
      simpa [List.nil_append] using hfit.2.2 bs hbs)
    simpa [List.append_nil] using h
  refine ⟨hwd, fun hw => ?_⟩
  rw [slotH_interp hbits hfit]
  unfold slotSet
  refine piTele_mem_univ hw (tl.map (·.2.2)) hfit.1 fun bs hbs => ?_
  rw [List.nil_append, ← consList_append]
  have hX' : X ∈ˢ lfpFamSpace V w (idxSet u ρp Ids) := by rw [lfpFamSpace_eq]; exact hX
  exact app_mem_piR_pos (Nat.succ_ne_zero w) hX' (tupW_mem (hfit.2.2 bs hbs).2)

/-- `SpineFit` along `chainHGo` matches `SpineFit` along `chainXIGo` under `SlotsFitX`. -/
theorem spineFit_chainHGo_iff_chainXIGo {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))} {Eis : List (List AnnotTerm)}
    {X t : V} (hI : IdxOk u ρp Ids)
    (hbits : ∀ i, ∀ d ∈ tls.getD i [], d.2.1 = 0 ↔ w = 0) :
    ∀ (Fs : List AnnotTerm) (i : Nat) (as fs : List V), as.length = i →
      SlotsFitX u w ρp Ids rs tls Eis X t i as Fs →
      (SpineFit (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
          (chainHGo rs tls Eis Fs i) fs ↔
        SpineFit (consList as (cons t (cons X ρp)))
          (chainXIGo u Ids rs tls Eis Fs i) fs)
  | [], _, _, [], _, _ => Iff.rfl
  | [], _, _, _ :: _, _, _ => Iff.rfl
  | _ :: _, _, _, [], _, _ => Iff.rfl
  | F :: Fs, i, as, a :: fs, hi, hsf => by
    subst hi
    simp only [chainHGo, chainXIGo, SpineFit]
    have hhead : interp V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
          (if rs.getD as.length false then slotH (tls.getD as.length []) (Eis.getD as.length []) as.length
           else F.liftN 1 as.length)
        = interp V (consList as (cons t (cons X ρp)))
            (if rs.getD as.length false then slotXI u Ids (tls.getD as.length []) (Eis.getD as.length []) as.length
             else F.liftN 2 as.length) := by
      by_cases hri : rs.getD as.length false = true
      · rw [if_pos hri, if_pos hri, slotH_interp (hbits as.length) (hsf.1 hri)]
        exact (slotXI_interp hI as t (hsf.1 hri)).symm
      · have hri' : rs.getD as.length false = false := by simpa using hri
        rw [if_neg (by rw [hri']; exact Bool.false_ne_true),
          if_neg (by rw [hri']; exact Bool.false_ne_true),
          interp_lift1_hole F as _ ρp]
        exact (interp_chainXI_ord F as t X).symm
    rw [hhead]
    refine and_congr_right fun ha => ?_
    have h1 : cons a (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        = consList (as ++ [a]) (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp) := by
      rw [consList_snoc']
    have h2 : cons a (consList as (cons t (cons X ρp)))
        = consList (as ++ [a]) (cons t (cons X ρp)) := by
      rw [consList_snoc']
    rw [h1, h2]
    exact spineFit_chainHGo_iff_chainXIGo hI hbits Fs (as.length + 1) (as ++ [a]) fs
      (length_snoc' a as) (hsf.2 a ha)

/-- At the carrier `μ`, `SpineFit` along `chainHGo` matches `SpineFit` along the real fields
`Fs` via `ChainRealI`. -/
theorem spineFit_chainHGo_iff_real {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))} {Eis : List (List AnnotTerm)}
    {μ : V}
    (hbits : ∀ i, ∀ d ∈ tls.getD i [], d.2.1 = 0 ↔ w = 0) :
    ∀ (Fs₀ Fs : List AnnotTerm) (i : Nat) (as fs : List V), as.length = i →
      ChainRealI μ u w ρp Ids rs tls Eis i as Fs₀ Fs →
      (SpineFit (consList as (cons (holeFam ρp Ids fun vs => app μ (tupW u vs)) ρp))
          (chainHGo rs tls Eis Fs₀ i) fs ↔
        SpineFit (consList as ρp) Fs fs)
  | [], [], _, _, [], _, _ => Iff.rfl
  | [], [], _, _, _ :: _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, _, hc => hc.elim
  | _ :: _, [], _, _, _, _, hc => hc.elim
  | _ :: _, _ :: _, _, _, [], _, _ => Iff.rfl
  | F₀ :: Fs₀, F :: Fs, i, as, a :: fs, hi, hc => by
    subst hi
    obtain ⟨hhead, htail⟩ := hc
    simp only [chainHGo, SpineFit]
    have hA : interp V (consList as (cons (holeFam ρp Ids fun vs => app μ (tupW u vs)) ρp))
          (if rs.getD as.length false then slotH (tls.getD as.length []) (Eis.getD as.length []) as.length
           else F₀.liftN 1 as.length)
        = interp V (consList as ρp) F := by
      by_cases hri : rs.getD as.length false = true
      · rw [if_pos hri] at hhead ⊢
        rw [slotH_interp (hbits as.length) hhead.1, hhead.2]
      · have hri' : rs.getD as.length false = false := by simpa using hri
        rw [if_neg (by rw [hri']; exact Bool.false_ne_true)] at hhead ⊢
        rw [interp_lift1_hole F₀ as _ ρp, hhead]
    rw [hA]
    refine and_congr_right fun ha => ?_
    have h1 : cons a (consList as (cons (holeFam ρp Ids fun vs => app μ (tupW u vs)) ρp))
        = consList (as ++ [a]) (cons (holeFam ρp Ids fun vs => app μ (tupW u vs)) ρp) := by
      rw [consList_snoc']
    have h2 : cons a (consList as ρp) = consList (as ++ [a]) ρp := by rw [consList_snoc']
    rw [h1, h2]
    exact spineFit_chainHGo_iff_real hbits Fs₀ Fs (as.length + 1) (as ++ [a]) fs
      (length_snoc' a as) (htail a ha)

/-- `FieldsOkB` for `chainHGo` at any `X ∈ famSpace w (idxSet u ρp Ids)`, from `ChainFacts`
(requiring no witness `t ∈ idxSet`). -/
theorem chainHGo_fieldsOkB {u w nP nF : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {ks : List RecFieldKind} {tls : List (List (Nat × Nat × AnnotTerm))} {Fs : List AnnotTerm}
    {Eis : List (List AnnotTerm)} {Es : List AnnotTerm} {X : V}
    (hX : X ∈ˢ famSpace w (idxSet u ρp Ids))
    (hbits : ∀ i, ∀ d ∈ tls.getD i [], d.2.1 = 0 ↔ w = 0)
    (hC : ChainFacts u w nP nF ρp Ids ks tls Fs Eis Es) :
    ∀ (m : Nat) (as as' : List V), nF - as.length = m → as.length ≤ nF →
      ShadowRel nP ks as as' → SpineFit ρp ((shadowFs nP ks nF Fs).take as.length) as' →
      FieldsOkB w (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (chainHGo (rsOf ks) tls Eis (Fs.drop as.length) as.length) := by
  let H := holeFam ρp Ids fun vs => app X (tupW u vs)
  intro m
  induction m with
  | zero =>
    intro as _ hm hle _ _
    have hdrop : Fs.drop as.length = [] := by rw [List.drop_eq_nil_iff, hC.hFs]; omega
    rw [hdrop]; trivial
  | succ m ih =>
    intro as as' hm hle hrel hsp
    have hi : as.length < nF := by omega
    have hdrop : Fs.drop as.length = Fs.getD as.length default :: Fs.drop (as.length + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [hC.hFs]; exact hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hC.hFs]; exact hi)]
      rfl
    rw [hdrop, chainHGo]
    have hag := agreeOff_shadow hrel ρp
    obtain ⟨hok', hbnd', hrec'⟩ := hC.gr as.length hi as' hsp
    have hFnb := hC.nb as.length hi
    have hokF : WellDenoted V (consList as ρp) (Fs.getD as.length default) :=
      (WellDenoted_congr_noBVar _ hFnb hag).mpr hok'
    have hvF : interp V (consList as ρp) (Fs.getD as.length default)
        = interp V (consList as' ρp) (Fs.getD as.length default) :=
      interp_congr_noBVar _ hFnb hag
    have hnext : ∀ (a a' : V), (¬ recAt nP ks (nP + as.length) → a' = a) →
        a' ∈ˢ interp V (consList as' ρp)
          (if recAt nP ks (nP + as.length) then AnnotTerm.sort 0 else Fs.getD as.length default) →
        FieldsOkB w (consList (as ++ [a]) (cons H ρp))
          (chainHGo (rsOf ks) tls Eis (Fs.drop (as.length + 1)) (as.length + 1)) := by
      intro a a' ha ha'
      have hrel' : ShadowRel nP ks (as ++ [a]) (as' ++ [a']) :=
        ShadowRel.snoc hrel ha
      have hsp' : SpineFit ρp ((shadowFs nP ks nF Fs).take (as ++ [a]).length) (as' ++ [a']) := by
        rw [length_snoc', List.take_succ_eq_append_getElem (by rw [shadowFs_length]; exact hi)]
        refine hsp.append ⟨?_, trivial⟩
        have hg : (shadowFs nP ks nF Fs)[as.length]'(by rw [shadowFs_length]; exact hi)
            = if recAt nP ks (nP + as.length) then AnnotTerm.sort 0 else Fs.getD as.length default := by
          have := shadowFs_getElem? (nP := nP) (ks := ks) (nF := nF) (Fs := Fs) hi
          rw [List.getElem?_eq_getElem (by rw [shadowFs_length]; exact hi)] at this
          exact Option.some.inj this
        rw [hg]
        exact ha'
      have hih := ih (as ++ [a]) (as' ++ [a']) (by rw [length_snoc']; omega) (by rw [length_snoc']; omega)
        hrel' hsp'
      rwa [length_snoc'] at hih
    by_cases hrec : recAt nP ks (nP + as.length)
    · have hrecK : ks.getD as.length .ordinary = .recursive ∨ ks.getD as.length .ordinary = .reflexive := by
        have := hrec.2; rwa [Nat.add_sub_cancel_left] at this
      have hri : (rsOf ks).getD as.length false = true :=
        (rsOf_getD_iff (by rw [hC.hks]; exact hi)).mpr hrecK
      rw [if_pos hri]
      have hsf : SlotFit u w ρp Ids (tls.getD as.length []) (Eis.getD as.length []) as :=
        slotFit_congr_shadow hrel (hC.nbT as.length hi hrec) (hC.nbE as.length hi hrec) (hrec' hrec)
      obtain ⟨hwdS, hmemS⟩ := slotH_ok hX (hbits as.length) hsf
      refine ⟨hwdS, hmemS, fun a _ => ?_⟩
      rw [consList_snoc']
      exact hnext a empty (fun h => absurd hrec h) (by
        rw [if_pos hrec, interp_sort]; exact empty_mem_univ 0)
    · have hri : (rsOf ks).getD as.length false = false := by
        cases h : (rsOf ks).getD as.length false with
        | false => rfl
        | true =>
          have hrecK := (rsOf_getD_iff (by rw [hC.hks]; exact hi)).mp h
          exact absurd ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩ hrec
      rw [if_neg (by rw [hri]; exact Bool.false_ne_true)]
      refine ⟨(wellDenoted_lift1_hole _ as H ρp).mpr hokF,
        fun hw => by rw [interp_lift1_hole, hvF]; exact hbnd' hrec hw, fun a ha => ?_⟩
      rw [interp_lift1_hole, hvF] at ha
      rw [consList_snoc']
      exact hnext a a (fun _ => rfl) (by rw [if_neg hrec]; exact ha)

/-! ## Accessibility of `chainHGo` via `LfpDatum.fitAcc_holeOp` -/

/-- A lifted term `e.liftN 1 c` is `ConstOn` any relation whose pairs agree everywhere except `c`. -/
theorem constOn_lift1 {R : FrameRel V} {c : Nat} (hag : ∀ ρ ρ', R ρ ρ' → ∀ i, i ≠ c → ρ i = ρ' i)
    (e : AnnotTerm) : ConstOn R (e.liftN 1 c) := by
  intro ρ ρ' hR
  rw [interp_liftN, interp_liftN]
  congr 1
  funext i
  simp only [shiftE]
  split
  · next h => exact hag ρ ρ' hR i (by omega)
  · next h => exact hag ρ ρ' hR (i + 1) (by omega)

/-- The bound of a reflexive slot telescope `liftTele1 c tl`: nested `piBound` over `unitSet`. -/
noncomputable def piBoundTele (w : Nat) : List (Nat × Nat × AnnotTerm) → (Nat → V) → V
  | [], _ => unitSet
  | (_, _, A) :: rest, ρ => piBound w A (piBoundTele w rest) ρ

/-- `NoBVar` lifted by `1` at `c`: the inserted variable `c` is not mentioned, and variables
above `c` shift up by `1`. -/
theorem noBVar_liftN1 {P : Nat → Prop} {c : Nat} {e : AnnotTerm} (h : NoBVar P e) :
    NoBVar (fun i => i = c ∨ (i < c ∧ P i) ∨ (c < i ∧ P (i - 1))) (e.liftN 1 c) := by
  induction e generalizing c P with
  | bvar j =>
    simp only [NoBVar] at h
    simp only [AnnotTerm.liftN]
    split
    · next hlt =>
      simp only [NoBVar]
      rintro (rfl | ⟨_, hp⟩ | ⟨hgt, _⟩)
      · omega
      · exact h hp
      · omega
    · next hge =>
      simp only [NoBVar]
      rintro (heq | ⟨hlt, _⟩ | ⟨_, hp⟩)
      · omega
      · omega
      · exact h (by simpa using hp)
  | sort _ => trivial
  | const _ _ => trivial
  | prf => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ A B ihA ihB =>
    refine ⟨ihA h.1, ?_⟩
    refine NoBVar.mono (fun i hi => ?_) (ihB (c := c + 1) h.2)
    cases i with
    | zero => exact absurd hi (by intro h0; cases h0)
    | succ i =>
      rcases hi with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, h3⟩)
      · exact Or.inr (Or.inr ⟨by omega, by
          cases i with
          | zero => omega
          | succ i' => simpa [shiftP] using h5⟩)
  | pi _ _ A B ihA ihB =>
    refine ⟨ihA h.1, ?_⟩
    refine NoBVar.mono (fun i hi => ?_) (ihB (c := c + 1) h.2)
    cases i with
    | zero => exact absurd hi (by intro h0; cases h0)
    | succ i =>
      rcases hi with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, h3⟩)
      · exact Or.inr (Or.inr ⟨by omega, by
          cases i with
          | zero => omega
          | succ i' => simpa [shiftP] using h5⟩)
  | eqE a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | fst a ih => exact ih h
  | snd a ih => exact ih h
  | chain g e ihg ihe => exact ⟨fun m => ihg m (h.1 m), ihe h.2⟩
  | bgraph _ f ihf => exact ihf h

/-- Accessibility and sizing of `slotH`: `mkPisAV (liftTele1 c tl) (mkAppN (.bvar (c + tl.length)) ...)`. -/
theorem slotH_accOn {w nIdx : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V}
    {tl : List (Nat × Nat × AnnotTerm)} {Eis : List AnnotTerm} {c : Nat}
    (hQ : Q c nIdx) (hlenE : Eis.length = nIdx)
    (hag : ∀ ρ ρ', R ρ ρ' → ∀ i, i ≠ c → ρ i = ρ' i)
    (hbits : ∀ d ∈ tl, d.2.1 = 0 ↔ w = 0) :
    AccOn w Q R (piBoundTele w (liftTele1 c tl)) (slotH tl Eis c) ∧
      SizeOn w R (piBoundTele w (liftTele1 c tl)) := by
  unfold slotH
  induction tl generalizing Q R c with
  | nil =>
    simp only [liftTele1, mkPisAV, piBoundTele, List.length_nil, Nat.add_zero]
    refine ⟨AccOn.holeApp (by rw [List.length_map, hlenE]; exact hQ) fun e he => ?_,
      SizeOn.const (unitSet_mem_univ w)⟩
    obtain ⟨E, _, rfl⟩ := List.mem_map.mp he
    exact constOn_lift1 hag E
  | cons d rest ih =>
    obtain ⟨b1, b2, A⟩ := d
    simp only [liftTele1, mkPisAV, piBoundTele, List.length_cons]
    have hA : ConstOn R (A.liftN 1 c) := constOn_lift1 hag A
    have hQ' : shiftQ Q (c + 1) nIdx := hQ
    have hag' : ∀ σ σ', R.underBoth (A.liftN 1 c) σ σ' → ∀ i, i ≠ c + 1 → σ i = σ' i := by
      rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, -, -⟩ i hi
      cases i with
      | zero => rfl
      | succ i => exact hag ρ ρ' hR i (by omega)
    have hrest := ih (Q := shiftQ Q) (R := R.underBoth (A.liftN 1 c)) (c := c + 1)
      hQ' hag' (fun d' hd' => hbits d' (List.mem_cons_of_mem _ hd'))
    rw [show c + (rest.length + 1) = c + 1 + rest.length by omega]
    refine ⟨?_, SizeOn.pi hA hrest.2⟩
    by_cases hw : w = 0
    · subst hw
      have hb2 : b2 = 0 := (hbits (b1, b2, A) List.mem_cons_self).mpr rfl
      subst hb2
      exact AccOn.pi0 b1 hA hrest.1
    · have hb2 : b2 ≠ 0 := fun h0 => hw ((hbits (b1, b2, A) List.mem_cons_self).mp h0)
      exact AccOn.pi b1 hb2 hA hrest.1

/-- `InvOn` for `piBoundTele` using `ord := fun l => !rsOf ks |>.getD l false`. -/
theorem piBoundTele_invOn_rs {w nP : Nat} {ks : List RecFieldKind} {i : Nat}
    (hks : i < ks.length) :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (k : Nat),
      (∀ m d, tl[m]? = some d →
        NoBVar (exclP (fun q => recAt nP ks q ∧ q < nP + i) (nP + i + (k + m))) d.2.2) →
      ∀ (τ τ' : Nat → V),
        (∀ j, (j < k → τ j = τ' j) ∧
              (k ≤ j → j < k + i →
                (!(rsOf ks).getD (i - 1 - (j - k)) false) = true → τ j = τ' j) ∧
              (k + i + 1 ≤ j → τ j = τ' j)) →
        piBoundTele w (liftTele1 (i + k) tl) τ = piBoundTele w (liftTele1 (i + k) tl) τ'
  | [], _, _, _, _, _ => rfl
  | (b1, b2, A) :: rest, k, hnb, τ, τ', hag => by
    simp only [liftTele1, piBoundTele]
    have hA0 := hnb 0 (b1, b2, A) rfl
    rw [Nat.add_zero] at hA0
    have hAlift := noBVar_liftN1 (c := i + k) hA0
    have hAeq : interp V τ (A.liftN 1 (i + k)) = interp V τ' (A.liftN 1 (i + k)) := by
      refine interp_congr_noBVar _ hAlift fun j hj => ?_
      by_cases hjk : j < k
      · exact (hag j).1 hjk
      · by_cases hjki : j < k + i
        · refine (hag j).2.1 (by omega) hjki ?_
          cases h : (rsOf ks).getD (i - 1 - (j - k)) false with
          | false => rfl
          | true =>
            exfalso
            apply hj
            refine Or.inr (Or.inl ⟨by omega, ?_⟩)
            unfold exclP
            have hlt : i - 1 - (j - k) < ks.length := by omega
            have hrecK := (rsOf_getD_iff hlt).mp h
            refine ⟨nP + (i - 1 - (j - k)), ⟨⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩, by omega⟩,
              by omega, by omega⟩
        · by_cases hjeq : j = k + i
          · exact absurd (Or.inl (by omega)) hj
          · exact (hag j).2.2 (by omega)
    unfold piBound
    rw [hAeq]
    split
    · refine sigmaPairs_congr fun d _ => ?_
      have hih := piBoundTele_invOn_rs (w := w) hks rest (k + 1) (fun m d' hm => by
        have := hnb (m + 1) d' hm
        rwa [show k + (m + 1) = k + 1 + m by omega] at this) (cons d τ) (cons d τ') ?_
      · rwa [show i + (k + 1) = i + k + 1 by omega] at hih
      · intro j
        cases j with
        | zero => exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
        | succ j =>
          refine ⟨fun hj => (hag j).1 (by omega), fun h1 h2 ho => ?_, fun h => (hag j).2.2 (by omega)⟩
          have := (hag j).2.1 (by omega) (by omega)
          rw [show i - 1 - (j + 1 - (k + 1)) = i - 1 - (j - k) by omega] at ho
          exact this ho
    · rfl

private theorem getElem_eq_getD {α : Type _} [Inhabited α] (L : List α) {i : Nat} (hi : i < L.length) :
    L[i] = L.getD i default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- From `FieldsOkB w ρ Fs`, any field `l < Fs.length` along a fitting prefix `as` is bounded in `univ w` when `w ≠ 0`. -/
theorem fieldsOkB_at_bound {w : Nat} (hw : w ≠ 0) :
    ∀ {Fs : List AnnotTerm} {ρ : Nat → V} {l : Nat} {as : List V},
      FieldsOkB w ρ Fs → l < Fs.length → SpineFit ρ (Fs.take l) as →
      interp V (consList as ρ) (Fs.getD l default) ∈ˢ (univ w : V)
  | [], _, _, _, _, hl, _ => absurd hl (Nat.not_lt_zero _)
  | _ :: _, _, 0, [], hok, _, _ => hok.2.1 hw
  | _ :: _, _, 0, _ :: _, _, _, hsp => nomatch hsp
  | _ :: _, _, _ + 1, [], _, _, hsp => nomatch hsp
  | _ :: Fs, ρ, l + 1, a :: as, hok, hl, hsp => by
    have h := fieldsOkB_at_bound hw (Fs := Fs) (ρ := cons a ρ) (l := l) (as := as)
      (hok.2.2 a hsp.1) (by simpa using hl) hsp.2
    simpa [consList_cons] using h

/-- `LfpClause` for `nativeLfpDatum`, from the native route's stage facts. -/
theorem nativeLfp_clause {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {T : Key md} {nP nIdx : Nat} {resSort : Level}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (hlenPps : ∀ ψ, (ppsAll ψ).length = nP + nIdx)
    (hlenFss₀ : ∀ ψ, (Fss₀ ψ).length = ctorsA.length)
    (hEss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Ess₀ ψ).getD j [] = esF j ψ)
    (hFss₀Len : ∀ ψ j cA, ctorsA[j]? = some cA → ((Fss₀ ψ).getD j []).length = cA.2)
    (hdsLen : ∀ j cA, ctorsA[j]? = some cA → ∀ ψ, (dsF j ψ).length = nP + cA.2)
    (hEsLen : ∀ j cA, ctorsA[j]? = some cA → ∀ ψ, (esF j ψ).length = nIdx)
    (hEisLen : ∀ j cA, ctorsA[j]? = some cA → ∀ ψ i, i < cA.2 →
      ((rssOfK ksF ctorsA.length).getD j []).getD i false = true →
      (((Eiss₀ ψ).getD j []).getD i []).length = nIdx)
    (htssBits : ∀ ψ j cA, ctorsA[j]? = some cA → ∀ i, ∀ d ∈ ((Tlss₀ ψ).getD j []).getD i [],
      d.2.1 = 0 ↔ resSort.eval ψ = 0)
    (hC₀ : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (resSort.eval ψ) nP cA.2 ρp (((ppsAll ψ).drop nP).map (·.2.2))
        (ksF j) ((Tlss₀ ψ).getD j []) ((Fss₀ ψ).getD j []) ((Eiss₀ ψ).getD j [])
        ((Ess₀ ψ).getD j []))
    (hX₀ : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (resSort.eval ψ) ρp (((ppsAll ψ).drop nP).map (·.2.2))
        (rssOfK ksF ctorsA.length) (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ))
    (hreal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρp →
      ChainsRealI
        (fixFamI (uAV ψ) (resSort.eval ψ) ρp (((ppsAll ψ).drop nP).map (·.2.2)) nIdx
          (rssOfK ksF ctorsA.length) (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ))
        (uAV ψ) (resSort.eval ψ) ρp (((ppsAll ψ).drop nP).map (·.2.2))
        (rssOfK ksF ctorsA.length) (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ)
        (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)) (Ess₀ ψ))
    (hframes : ∀ j cA, ctorsA[j]? = some cA →
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ ↔
          Sat V (((dsF j ψ).take nP).map (·.2.2)).reverse ρ) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take nP).map (·.2.2)).reverse ρ →
        FieldsOkB (resSort.eval ψ) ρ (((dsF j ψ).drop nP).map (·.2.2)) ∧
        ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop nP).map (·.2.2)) bs →
          SpineFit ρ (((ppsAll ψ).drop nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs)))
    (hleafT : ∀ ψ, acval T ψ =
      nativeTyAVI (uAV ψ) (resSort.eval ψ) (ppsAll ψ) (((ppsAll ψ).drop nP).map (·.2.2))
        (rssOfK ksF ctorsA.length) (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ))
    (hleafC : ∀ j cA, ctorsA[j]? = some cA → ∀ ψ, acval cA.1.name ψ =
      sumMkAV (resSort.eval ψ) j (dsF j ψ) (((dsF j ψ).drop nP).map (·.2.2))
        (uChains (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)))) :
    LfpClause acval
      (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀) := by
  let D := nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀
  let Ids : (LevelParam → Nat) → List AnnotTerm := fun ψ => ((ppsAll ψ).drop nP).map (·.2.2)
  let rss := rssOfK ksF ctorsA.length
  have hlenIds : ∀ ψ, (Ids ψ).length = nIdx := fun ψ => by simp [Ids, hlenPps ψ]
  have hcarrier : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (D.params ψ).reverse ρp →
      D.carrier ψ ρp 0 =
        fixFamI (uAV ψ) (resSort.eval ψ) ρp (Ids ψ) nIdx rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ) := by
    intro ψ ρp hsat
    have hX := hX₀ ψ ρp hsat
    have hcl := fixFunVI_closed_exists hX
    rw [hlenIds ψ] at hcl
    exact lfpTuple_one_eq_lfpFamSet
      (G := fun Y => famFI (uAV ψ) (resSort.eval ψ) ρp (Ids ψ) nIdx rss (Tlss₀ ψ) (Eiss₀ ψ)
        (Fss₀ ψ) (Ess₀ ψ) Y)
      (fun Y hY => fixFunVI_app (by rw [lfpFamSpace_eq]; exact hY)) hcl
  have hFssD : ∀ ψ j cA, ctorsA[j]? = some cA →
      (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)).getD j [] = ((dsF j ψ).drop nP).map (·.2.2) := by
    intro ψ j cA hj
    rw [List.getD_eq_getElem?_getD, fssOf_getElem?, ctorDataList_getElem?, hj, Nat.zero_add]; rfl
  -- Fibre characterization shared across `fibre` and `ctor`
  have hfibre : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
      ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
        x ∈ˢ app (D.Φ ψ ρp X c) t ↔ ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs := by
    intro ψ ρp hsat X hX c hc t ht x
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    have hX0 : X 0 ∈ˢ lfpFamSpace V (resSort.eval ψ) (idxSet (uAV ψ) ρp (Ids ψ)) := by
      rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
    have hXok := hX₀ ψ ρp hsat
    show x ∈ˢ app (famFI (uAV ψ) (resSort.eval ψ) ρp (Ids ψ) nIdx rss (Tlss₀ ψ) (Eiss₀ ψ)
      (Fss₀ ψ) (Ess₀ ψ) (X 0)) t ↔ _
    have ht' : t ∈ˢ idxSet (uAV ψ) ρp (Ids ψ) := ht
    rw [famFI_app ht']
    unfold fixStepI
    have hchainIff : ∀ j (hj : j < ctorsA.length) (fs : List V),
        SpineFit (cons t (cons (X 0) ρp))
          (chainXI (uAV ψ) (Ids ψ) nIdx (rss.getD j []) ((Tlss₀ ψ).getD j [])
            ((Eiss₀ ψ).getD j []) ((Fss₀ ψ).getD j []) ((Ess₀ ψ).getD j [])) (fs ++ [pt]) ↔
        D.HFits ψ ρp X t 0 j fs := by
      intro j hj fs
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      have hsf := hXok.hfit (X 0) hX0 t ht j (by rw [hlenFss₀ ψ]; exact hj)
      unfold chainXI
      rw [spineFit_append_idxEq]
      have hEq1 : SpineFit (cons t (cons (X 0) ρp))
            (chainXIGo (uAV ψ) (Ids ψ) (rss.getD j []) ((Tlss₀ ψ).getD j [])
              ((Eiss₀ ψ).getD j []) ((Fss₀ ψ).getD j []) 0) fs ↔
          SpineFit (D.frame ψ ρp X) (D.fields ψ 0 j) fs := by
        rw [nativeLfp_frame]
        exact (spineFit_chainHGo_iff_chainXIGo hXok.hI (htssBits ψ j cA hjA)
          ((Fss₀ ψ).getD j []) 0 [] fs rfl hsf).symm
      unfold LfpDatum.HFits
      constructor
      · rintro ⟨fs', hfeq, hsp, heqs⟩
        obtain rfl := List.append_cancel_right hfeq
        rw [hEq1] at hsp
        refine ⟨hj, hsp, fun l hl => ?_⟩
        have hl' : l < nIdx := by rwa [← hlenIds ψ]
        have hEsL : ((Ess₀ ψ).getD j []).length = nIdx := by
          rw [hEss₀D ψ j cA hjA]; exact hEsLen j cA hjA ψ
        have hlenFs : fs.length = ((Fss₀ ψ).getD j []).length := by
          rw [hsp.length_eq]; exact chainHGo_length _ _ _ _ _
        obtain ⟨E, hEl⟩ : ∃ E, ((Ess₀ ψ).getD j [])[l]? = some E :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        refine ⟨E.liftN 1 ((Fss₀ ψ).getD j []).length, ?_, ?_⟩
        · show (((Ess₀ ψ).getD j []).map _)[l]? = _
          rw [List.getElem?_map, hEl]; rfl
        · rw [nativeLfp_frame, ← hlenFs, interp_lift1_hole]
          have hmem : (( ((Ess₀ ψ).getD j []).getD l default).liftN 2 ((Fss₀ ψ).getD j []).length,
              projAV l (.bvar ((Fss₀ ψ).getD j []).length)) ∈
              eqsXI nIdx ((Fss₀ ψ).getD j []).length ((Ess₀ ψ).getD j []) :=
            List.mem_map.mpr ⟨l, List.mem_range.mpr hl', rfl⟩
          have hpair := heqs _ hmem
          have h1 : interp V (consList fs (cons t (cons (X 0) ρp)))
              ((((Ess₀ ψ).getD j []).getD l default).liftN 2 ((Fss₀ ψ).getD j []).length)
              = interp V (consList fs ρp) E := by
            rw [← hlenFs, interp_chainXI_ord, List.getD_eq_getElem?_getD, hEl]; rfl
          have h2 : interp V (consList fs (cons t (cons (X 0) ρp)))
              (projAV l (.bvar ((Fss₀ ψ).getD j []).length)) = projS l t := by
            rw [projAV_interp, interp_bvar, ← hlenFs, Xframe_t]
          rw [← h1, hpair, h2]
      · rintro ⟨_, hsp, hres⟩
        refine ⟨fs, rfl, hEq1.mpr hsp, fun p hp => ?_⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
        have hl' : l < nIdx := List.mem_range.mp hl
        have hlenFs : fs.length = ((Fss₀ ψ).getD j []).length := by
          rw [hsp.length_eq]; exact chainHGo_length _ _ _ _ _
        obtain ⟨e, he, hev⟩ := hres l (by show l < (Ids ψ).length; rw [hlenIds ψ]; exact hl')
        have hEsL : ((Ess₀ ψ).getD j []).length = nIdx := by
          rw [hEss₀D ψ j cA hjA]; exact hEsLen j cA hjA ψ
        obtain ⟨E, hEl⟩ : ∃ E, ((Ess₀ ψ).getD j [])[l]? = some E :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have heEq : e = E.liftN 1 ((Fss₀ ψ).getD j []).length := by
          have : (((Ess₀ ψ).getD j []).map (·.liftN 1 ((Fss₀ ψ).getD j []).length))[l]?
              = some (E.liftN 1 ((Fss₀ ψ).getD j []).length) := by
            rw [List.getElem?_map, hEl]; rfl
          exact Option.some.inj (he.symm.trans this)
        rw [heEq, nativeLfp_frame, ← hlenFs, interp_lift1_hole] at hev
        have h1 : interp V (consList fs (cons t (cons (X 0) ρp)))
            ((((Ess₀ ψ).getD j []).getD l default).liftN 2 ((Fss₀ ψ).getD j []).length)
            = interp V (consList fs ρp) E := by
          rw [← hlenFs, interp_chainXI_ord, List.getD_eq_getElem?_getD, hEl]; rfl
        have h2 : interp V (consList fs (cons t (cons (X 0) ρp)))
            (projAV l (.bvar ((Fss₀ ψ).getD j []).length)) = projS l t := by
          rw [projAV_interp, interp_bvar, ← hlenFs, Xframe_t]
        rw [h1, h2, hev]
    by_cases hw : resSort.eval ψ = 0
    · constructor
      · intro hx
        rw [hw] at hx
        obtain ⟨rfl, j, a, ha⟩ := sumSet_zero_elim hx
        by_cases hj : j < ctorsA.length
        · have hjF : j < (Fss₀ ψ).length := by rw [hlenFss₀ ψ]; exact hj
          rw [sumFibre_of_getElem? (by rw [chainsXI_getElem?, if_pos hjF])] at ha
          obtain ⟨-, as, hfits⟩ := towerSet_zero_elim _ ha
          have hspAll := fitsS_teleOfFields.mp hfits
          obtain ⟨fs, hfs, hsp, heqs⟩ := spineFit_append_idxEq.mp hspAll
          refine ⟨j, fs, (hchainIff j hj fs).mp ?_, ?_⟩
          · rw [← hfs]; exact hspAll
          · show pt = if resSort.eval ψ = 0 then pt else _; rw [if_pos hw]
        · rw [sumFibre_of_ge (by simp [chainsXI, hlenFss₀ ψ]; omega)] at ha
          exact absurd ha (not_mem_empty _)
      · rintro ⟨j, fs, hfit, rfl⟩
        have hj : j < ctorsA.length := hfit.1
        have hjF : j < (Fss₀ ψ).length := by rw [hlenFss₀ ψ]; exact hj
        have hspAll := (hchainIff j hj fs).mpr hfit
        show (if resSort.eval ψ = 0 then pt else _) ∈ˢ sumSet (resSort.eval ψ) _
        rw [if_pos hw, hw]
        refine pt_mem_sumSet_zero (i := j) (a := pt) ?_
        rw [sumFibre_of_getElem? (by rw [chainsXI_getElem?, if_pos hjF])]
        exact pt_mem_tower_teleOfFields hspAll
    · constructor
      · intro hx
        obtain ⟨j, a, ha, rfl⟩ := sumSet_elim hw hx
        by_cases hj : j < ctorsA.length
        · have hjF : j < (Fss₀ ψ).length := by rw [hlenFss₀ ψ]; exact hj
          rw [sumFibre_of_getElem? (by rw [chainsXI_getElem?, if_pos hjF])] at ha
          obtain ⟨hfit, heta⟩ := towerSet_elim_teleOfFields hw ha
          obtain ⟨fs, hfs, -, -⟩ := spineFit_append_idxEq.mp hfit
          refine ⟨j, fs, (hchainIff j hj fs).mp (hfs ▸ hfit), ?_⟩
          show inj j a = if resSort.eval ψ = 0 then pt else inj j (mkTower (fs ++ [pt]))
          rw [if_neg hw, heta, hfs]
        · rw [sumFibre_of_ge (by simp [chainsXI, hlenFss₀ ψ]; omega)] at ha
          exact absurd ha (not_mem_empty _)
      · rintro ⟨j, fs, hfit, rfl⟩
        have hj : j < ctorsA.length := hfit.1
        have hjF : j < (Fss₀ ψ).length := by rw [hlenFss₀ ψ]; exact hj
        have hspAll := (hchainIff j hj fs).mpr hfit
        show (if resSort.eval ψ = 0 then pt else inj j (mkTower (fs ++ [pt]))) ∈ˢ sumSet (resSort.eval ψ) _
        rw [if_neg hw]
        refine inj_mem hw ?_
        rw [sumFibre_of_getElem? (by rw [chainsXI_getElem?, if_pos hjF])]
        exact mkTower_mem_teleOfFields hw hspAll
  -- Assemble all 16 fields of `LfpClause`
  refine {
    kN := Nat.le_refl 1
    idxOk := fun ψ ρp hsat c hc => by
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      exact (hX₀ ψ ρp hsat).hI
    maps := fun ψ ρp hsat X hX c hc => by
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      have hX0 : X 0 ∈ˢ lfpFamSpace V (resSort.eval ψ) (idxSet (uAV ψ) ρp (Ids ψ)) := by
        rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
      have hmem := famFI_mem (hX₀ ψ ρp hsat).hok hX0
      rw [lfpFamSpace_eq, hlenIds ψ] at hmem
      exact hmem
    fitAcc := fun ψ ρp hsat => ?_
    fibre := hfibre
    leaf := fun mm hmm ψ ρ as is hsa hsi => ?_
    mkZero := fun ψ hw _ _ _ => if_pos hw
    mkInj := fun ψ hw c hc j fs j' fs' hj hj' hl hl' heq => ?_
    ctor := fun c hc j ψ ρ as fs t hsa ht hfit => ?_
    parsLen := fun _ _ _ => rfl
    parsSat := fun _ _ _ _ h => h
    parsSatInv := fun _ _ _ _ h => h
    resIdxFit := fun ψ ρp hsat c hc j hj fs hsp => ?_
    injNePt := fun ψ hw _ _ j fs h => by
      change (if resSort.eval ψ = 0 then pt else inj j (mkTower (fs ++ [pt]))) = pt at h
      have hw' : resSort.eval ψ ≠ 0 := hw
      rw [if_neg hw'] at h
      exact pt_ne_kpair _ _ (h.symm.trans (spair_eq_kpair _ _))
    fieldsOk := fun ψ ρp hsat hw X hX c hc j hj => ?_ }
  · -- `fitAcc` via `LfpDatum.fitAcc_holeOp`
    let ord : Nat → Nat → Nat → Bool := fun _ j l => !((rss.getD j []).getD l false)
    let Af : Nat → Nat → Nat → (Nat → V) → V := fun _ j l τ =>
      if (rss.getD j []).getD l false then piBoundTele (resSort.eval ψ) (liftTele1 l (((Tlss₀ ψ).getD j []).getD l [])) τ
      else empty
    refine LfpDatum.fitAcc_holeOp (D := D) (ψ := ψ) (ρp := ρp) (Nat.le_refl 1)
      ord Af ?_ ?_ ?_ ?_
    · -- `hAf`: each field's bound agrees on `TAgr 1 (ord c j) l`
      intro c hc j hj l τ τ' hta
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      have hCj := hC₀ j cA hjA ψ ρp hsat
      have hrssj : rss.getD j [] = rsOf (ksF j) := rssOfK_getD hj
      dsimp only [Af]
      split
      · next hr =>
        rw [hrssj] at hr
        have hlt : l < (ksF j).length := by
          cases Nat.lt_or_ge l (ksF j).length with
          | inl h => exact h
          | inr hge =>
            exfalso
            have hnone : (rsOf (ksF j))[l]? = none := by
              rw [List.getElem?_eq_none_iff]; simp [rsOf]; omega
            rw [List.getD_eq_getElem?_getD, hnone] at hr
            exact Bool.false_ne_true hr
        have hrecK := (rsOf_getD_iff hlt).mp hr
        have hrec : recAt nP (ksF j) (nP + l) := ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩
        have hlF : l < cA.2 := by rw [← hCj.hks]; exact hlt
        have hinv := piBoundTele_invOn_rs (w := resSort.eval ψ) (nP := nP) hlt
          (((Tlss₀ ψ).getD j []).getD l []) 0
          (fun m d hm => by simpa using hCj.nbT l hlF hrec m d hm) τ τ'
          (fun idx => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ h2 ho => by
            have := (hta idx).1 (by omega) (by
              dsimp only [ord]
              rw [hrssj]
              simpa using ho)
            exact this, fun h3 => (hta idx).2 (by show l + 1 ≤ idx; omega)⟩)
        simpa using hinv
      · rfl
    · -- `hF`: ordinary fields agree on `TAgr 1 (ord c j) i`
      intro c hc j hj i F hFi hoi τ τ' hta
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      have hCj := hC₀ j cA hjA ψ ρp hsat
      have hrssj : rss.getD j [] = rsOf (ksF j) := rssOfK_getD hj
      change (chainHGo (rss.getD j []) ((Tlss₀ ψ).getD j []) ((Eiss₀ ψ).getD j [])
        ((Fss₀ ψ).getD j []) 0)[i]? = some F at hFi
      rw [chainHGo_getElem?, Nat.zero_add] at hFi
      obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hFi
      have hfalse : (rss.getD j []).getD i false = false := by
        cases h : (rss.getD j []).getD i false with
        | false => rfl
        | true =>
          dsimp only [ord] at hoi
          rw [h] at hoi
          exact absurd hoi (by decide)
      rw [if_neg (by rw [hfalse]; exact Bool.false_ne_true)]
      have hiF : i < cA.2 := by
        have := (List.getElem?_eq_some_iff.mp hF₀).1
        rwa [hFss₀Len ψ j cA hjA] at this
      have hF₀eq : ((Fss₀ ψ).getD j []).getD i default = F₀ := by
        rw [List.getD_eq_getElem?_getD, hF₀]; rfl
      have hnb := hF₀eq ▸ hCj.nb i hiF
      have hnl := noBVar_liftN1 (c := i) hnb
      refine interp_congr_noBVar _ hnl fun idx hidx => ?_
      by_cases hlt : idx < i
      · refine (hta idx).1 hlt ?_
        cases h : (rsOf (ksF j)).getD (i - 1 - idx) false with
        | false => dsimp only [ord]; rw [hrssj, h]; rfl
        | true =>
          exfalso
          apply hidx
          refine Or.inr (Or.inl ⟨hlt, ?_⟩)
          unfold exclP
          have hltK : i - 1 - idx < (ksF j).length := by rw [hCj.hks]; omega
          have hrecK := (rsOf_getD_iff hltK).mp h
          refine ⟨nP + (i - 1 - idx), ⟨⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩, by omega⟩,
            by omega, by omega⟩
      · by_cases heq : idx = i
        · exact absurd (Or.inl heq) hidx
        · exact (hta idx).2 (by show i + 1 ≤ idx; omega)
    · -- `htele`: `TeleAccP` along `chainHGo`
      intro c hc j hj
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      have hCj := hC₀ j cA hjA ψ ρp hsat
      have hlenFs : ((Fss₀ ψ).getD j []).length = cA.2 := hFss₀Len ψ j cA hjA
      have key : ∀ (m : Nat) (R : FrameRel V) (Q : Nat → Nat → Prop) (l : Nat),
          cA.2 - l = m → l ≤ cA.2 →
          Q l nIdx →
          (∀ σ σ', R σ σ' → ∃ X Y as,
            InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X ∧
            InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) Y ∧
            as.length = l ∧
            σ = consList as (D.frame ψ ρp X) ∧
            σ' = consList as (D.frame ψ ρp Y) ∧
            SpineFit (D.frame ψ ρp X) ((D.fields ψ 0 j).take l) as ∧
            SpineFit (D.frame ψ ρp Y) ((D.fields ψ 0 j).take l) as) →
          TeleAccP (D.w ψ) (Af 0 j) l Q R
            (chainHGo (rss.getD j []) ((Tlss₀ ψ).getD j []) ((Eiss₀ ψ).getD j [])
              (((Fss₀ ψ).getD j []).drop l) l) := by
        intro m
        induction m with
        | zero =>
          intro R Q l hm hle _ _
          have hdrop : ((Fss₀ ψ).getD j []).drop l = [] := by
            rw [List.drop_eq_nil_iff, hlenFs]; omega
          rw [hdrop]; trivial
        | succ m ih =>
          intro R Q l hm hle hQ hRspec
          have hl : l < cA.2 := by omega
          have hdrop : ((Fss₀ ψ).getD j []).drop l
              = ((Fss₀ ψ).getD j []).getD l default :: ((Fss₀ ψ).getD j []).drop (l + 1) := by
            have hlF : l < ((Fss₀ ψ).getD j []).length := by rw [hlenFs]; exact hl
            rw [List.drop_eq_getElem_cons hlF, getElem_eq_getD _ hlF]
          rw [hdrop, chainHGo]
          have hagR : ∀ σ σ', R σ σ' → ∀ i, i ≠ l → σ i = σ' i := by
            intro σ σ' hR i hi
            obtain ⟨X, Y, as, -, -, hlenA, rfl, rfl, -, -⟩ := hRspec σ σ' hR
            by_cases hilt : i < as.length
            · rw [consList_apply_lt as _ i hilt, consList_apply_lt as _ i hilt,
                List.getElem?_eq_getElem (by omega)]
              rfl
            · have hiEq : i = (i - as.length) + as.length := by omega
              rw [hiEq, consList_apply_add, consList_apply_add, nativeLfp_frame, nativeLfp_frame]
              have hne0 : i - as.length ≠ 0 := by omega
              cases hsub : i - as.length with
              | zero => exact absurd hsub hne0
              | succ k => rfl
          have hdomOk : ∀ σ σ', R σ σ' → SmallAt (D.w ψ) (interp V σ
              (if (rss.getD j []).getD l false then
                slotH (((Tlss₀ ψ).getD j []).getD l []) (((Eiss₀ ψ).getD j []).getD l []) l
              else (((Fss₀ ψ).getD j []).getD l default).liftN 1 l)) := by
            intro σ σ' hR hw
            obtain ⟨X, Y, as, hX, -, hlenA, rfl, -, hspX, -⟩ := hRspec σ σ' hR
            have hokAll := chainHGo_fieldsOkB (hX 0 Nat.one_pos) (htssBits ψ j cA hjA) hCj
              cA.2 [] [] (by simp) (Nat.zero_le _) (ShadowRel.nil nP (ksF j)) trivial
            simp only [List.length_nil, List.drop_zero, consList_nil] at hokAll
            have hokTake : FieldsOkB (resSort.eval ψ) (D.frame ψ ρp X) (D.fields ψ 0 j) := by
              rw [nativeLfp_frame]
              show FieldsOkB (resSort.eval ψ) _ (chainHGo ((rssOfK ksF ctorsA.length).getD j []) _ _ _ 0)
              have hj' : j < ctorsA.length := hj
              rw [rssOfK_getD hj']
              exact hokAll
            have hget := fieldsOkB_at_bound hw hokTake (l := l)
              (by show l < (chainHGo _ _ _ _ _).length; rw [chainHGo_length, hlenFs]; exact hl)
              hspX
            have hge : (D.fields ψ 0 j).getD l default
                = if (rss.getD j []).getD l false then
                    slotH (((Tlss₀ ψ).getD j []).getD l []) (((Eiss₀ ψ).getD j []).getD l []) l
                  else (((Fss₀ ψ).getD j []).getD l default).liftN 1 l := by
              have hlF : l < ((Fss₀ ψ).getD j []).length := by rw [hlenFs]; exact hl
              show (chainHGo _ _ _ _ 0).getD l default = _
              rw [List.getD_eq_getElem?_getD, chainHGo_getElem?, Nat.zero_add,
                List.getElem?_eq_getElem hlF, Option.map_some, Option.getD_some,
                getElem_eq_getD _ hlF]
            rw [← hge]
            exact hget
          have haccSz : AccOn (D.w ψ) Q R (Af 0 j l)
                (if (rss.getD j []).getD l false then
                  slotH (((Tlss₀ ψ).getD j []).getD l []) (((Eiss₀ ψ).getD j []).getD l []) l
                else (((Fss₀ ψ).getD j []).getD l default).liftN 1 l) ∧
              SizeOn (D.w ψ) R (Af 0 j l) := by
            dsimp only [Af]
            by_cases hr : (rss.getD j []).getD l false = true
            · simp only [hr, ite_true]
              exact slotH_accOn hQ (hEisLen j cA hjA ψ l hl hr) hagR (htssBits ψ j cA hjA l)
            · have hr' : (rss.getD j []).getD l false = false := by simpa using hr
              simp only [hr', Bool.false_eq_true, ite_false]
              exact ⟨(constOn_lift1 hagR _).accOn, SizeOn.const (empty_mem_univ _)⟩
          refine ⟨haccSz.1, haccSz.2, hdomOk, ih _ (shiftQ Q) (l + 1) (by omega) (by omega) hQ ?_⟩
          rintro _ _ ⟨a, σ, σ', rfl, rfl, hR, ha, ha'⟩
          obtain ⟨X, Y, as, hX, hY, hlenA, rfl, rfl, hspX, hspY⟩ := hRspec σ σ' hR
          have hge : (D.fields ψ 0 j)[l]'(by
                show l < (chainHGo _ _ _ _ _).length; rw [chainHGo_length, hlenFs]; exact hl)
              = if (rss.getD j []).getD l false then
                  slotH (((Tlss₀ ψ).getD j []).getD l []) (((Eiss₀ ψ).getD j []).getD l []) l
                else (((Fss₀ ψ).getD j []).getD l default).liftN 1 l := by
            have hcg := chainHGo_getElem? (rss.getD j []) ((Tlss₀ ψ).getD j []) ((Eiss₀ ψ).getD j [])
              ((Fss₀ ψ).getD j []) 0 l
            have hlF : l < ((Fss₀ ψ).getD j []).length := by rw [hlenFs]; exact hl
            have hlC : l < (chainHGo (rss.getD j []) ((Tlss₀ ψ).getD j []) ((Eiss₀ ψ).getD j [])
                ((Fss₀ ψ).getD j []) 0).length := by rw [chainHGo_length]; exact hlF
            rw [Nat.zero_add, List.getElem?_eq_getElem hlF, List.getElem?_eq_getElem hlC] at hcg
            have hcg' := Option.some.inj hcg
            rw [getElem_eq_getD _ hlF] at hcg'
            exact hcg'
          refine ⟨X, Y, as ++ [a], hX, hY, by rw [length_snoc', hlenA], by rw [consList_snoc'],
            by rw [consList_snoc'], ?_, ?_⟩
          · rw [List.take_succ_eq_append_getElem (by
              show l < (chainHGo _ _ _ _ _).length; rw [chainHGo_length, hlenFs]; exact hl)]
            exact hspX.append ⟨by rw [hge]; exact ha, trivial⟩
          · rw [List.take_succ_eq_append_getElem (by
              show l < (chainHGo _ _ _ _ _).length; rw [chainHGo_length, hlenFs]; exact hl)]
            exact hspY.append ⟨by rw [hge]; exact ha', trivial⟩
      have hres := key cA.2 (D.accRel ψ ρp) (D.MemberQ ψ) 0 (Nat.sub_zero _) (Nat.zero_le _)
        ⟨0, Nat.one_pos, rfl, (hlenIds ψ).symm⟩
        (by
          rintro _ _ ⟨X, Y, hX, hY, rfl, rfl⟩
          exact ⟨X, Y, [], hX, hY, rfl, rfl, rfl, trivial, trivial⟩)
      simpa [D, nativeLfpDatum] using hres
    · -- `hresC`: result indices are independent of the hole
      intro c hc j hj X X' _ _ fs hsp _ e he
      obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp he
      have hlenFs : fs.length = ((Fss₀ ψ).getD j []).length := by
        rw [hsp.length_eq]; exact chainHGo_length _ _ _ _ _
      rw [nativeLfp_frame, nativeLfp_frame, ← hlenFs, interp_lift1_hole, interp_lift1_hole]
  · -- `leaf`
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    have hsat : Sat V (D.params ψ).reverse (consList as ρ) := by
      have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hsa
      rwa [List.append_nil] at this
    have hX := hX₀ ψ (consList as ρ) hsat
    have hspAll : SpineFit ρ ((ppsAll ψ).map (·.2.2)) (as ++ is) := by
      have hsplit : (ppsAll ψ).map (·.2.2) = D.params ψ ++ Ids ψ := by
        show (ppsAll ψ).map (·.2.2) = ((ppsAll ψ).take nP).map (·.2.2) ++
          ((ppsAll ψ).drop nP).map (·.2.2)
        rw [← List.map_append, List.take_append_drop]
      rw [hsplit]
      exact hsa.append hsi
    have hlenIs : is.length = (Ids ψ).length := hsi.length_eq
    have hsh : shiftE (Ids ψ).length 0 (consList (as ++ is) ρ) = consList as ρ := by
      rw [← hlenIs, consList_append, shiftE_consList]
    have hfr : Semantics.frameIdx (Ids ψ).length (consList (as ++ is) ρ) = is := by
      rw [← hlenIs, consList_append, frameIdx_consList']
    have hbase : FixBaseI (uAV ψ) (resSort.eval ψ) (consList (as ++ is) ρ) (Ids ψ) rss
        (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ) :=
      ⟨by rw [hsh]; exact hX.hI, by rw [hsh]; exact hX.hok, by rw [hsh, hfr]; exact hsi⟩
    show (as ++ is).foldl app (interp V ρ (acval T ψ)) = _
    rw [hleafT ψ, nativeTyAVI_fold hspAll hbase, hsh, hfr, hcarrier ψ (consList as ρ) hsat,
      hlenIds ψ]
    rfl
  · -- `mkInj`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    change (if resSort.eval ψ = 0 then pt else inj j (mkTower (fs ++ [pt]))) =
      (if resSort.eval ψ = 0 then pt else inj j' (mkTower (fs' ++ [pt]))) at heq
    have hw' : resSort.eval ψ ≠ 0 := hw
    rw [if_neg hw', if_neg hw'] at heq
    obtain ⟨hjEq, htw⟩ := inj_inj heq
    have hfsLen : fs.length = fs'.length := by
      rw [hl, hl', hjEq]
    have hmk : fs ++ [pt] = fs' ++ [pt] :=
      mkTower_inj (by simp [hfsLen]) htw
    exact ⟨hjEq, List.append_cancel_right hmk⟩
  · -- `ctor`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain ⟨hj, hspH, -⟩ := hfit
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    have hname : D.ctorName 0 j = cA.1.name := by
      show (ctorsA.getD j default).1.name = _; rw [List.getD_eq_getElem?_getD, hjA]; rfl
    rw [hname, hleafC j cA hjA ψ]
    by_cases hw : resSort.eval ψ = 0
    · show (as ++ fs).foldl app (interp V ρ (sumMkAV (resSort.eval ψ) j _ _ _))
        = if resSort.eval ψ = 0 then pt else _
      rw [if_pos hw, hw, sumMkAV_zero, foldl_app_pt]
    · have hsat : Sat V (D.params ψ).reverse (consList as ρ) := by
        have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hsa
        rwa [List.append_nil] at this
      have hspP : SpineFit ρ (((dsF j ψ).take nP).map (·.2.2)) as := by
        refine (spineFit_iff_of_sat_iff ?_ (fun ρ' => (hframes j cA hjA).1 ψ ρ') ρ as
          hsa.length_eq).mp hsa
        simp only [List.length_map, List.length_take, hlenPps ψ, hdsLen j cA hjA ψ]
        omega
      have hspF : SpineFit (consList as ρ) (((dsF j ψ).drop nP).map (·.2.2)) fs := by
        have hr := hreal ψ (consList as ρ) hsat
        have hrj := hr.2.2.2.2 j (by rw [fssOf_length, ctorDataList_length]; exact hj)
        rw [hFssD ψ j cA hjA] at hrj
        rw [nativeLfp_frame, hcarrier ψ (consList as ρ) hsat] at hspH
        exact (spineFit_chainHGo_iff_real (htssBits ψ j cA hjA) ((Fss₀ ψ).getD j [])
          (((dsF j ψ).drop nP).map (·.2.2)) 0 [] fs rfl hrj).mp hspH
      have hokU : SumFieldsOkB (resSort.eval ψ) (consList as ρ)
          (uChains (fssOf nP (ctorDataList dsF esF ψ ctorsA 0))) := by
        refine SumFieldsOkB_uChains fun Fs hFs => ?_
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hFs
        rw [fssOf_getElem?, ctorDataList_getElem?, Nat.zero_add] at hk
        cases hkA : ctorsA[k]? with
        | none => rw [hkA] at hk; exact nomatch hk
        | some cAk =>
          rw [hkA] at hk
          obtain rfl := Option.some.inj hk
          exact ((hframes k cAk hkA).2 ψ (consList as ρ)
            (((hframes k cAk hkA).1 ψ (consList as ρ)).mp hsat)).1
      have hsplit : dsF j ψ = (dsF j ψ).take nP ++ (dsF j ψ).drop nP :=
        (List.take_append_drop nP (dsF j ψ)).symm
      have hjU : (uChains (fssOf nP (ctorDataList dsF esF ψ ctorsA 0)))[j]?
          = some (((dsF j ψ).drop nP).map (·.2.2) ++ [idxEqAV []]) := by
        rw [uChains_getElem?, fssOf_getElem?, ctorDataList_getElem?, hjA, Nat.zero_add]; rfl
      show (as ++ fs).foldl app (interp V ρ (sumMkAV (resSort.eval ψ) j (dsF j ψ) _ _))
        = if resSort.eval ψ = 0 then pt else inj j (mkTower (fs ++ [pt]))
      rw [if_neg hw]
      have hfold := sumMkAV_fold (pds := (dsF j ψ).take nP) (fds := (dsF j ψ).drop nP) hw hspP hspF hokU hjU
      rwa [List.take_append_drop] at hfold
  · -- `resIdxFit`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    have hr := hreal ψ ρp hsat
    have hrj := hr.2.2.2.2 j (by rw [fssOf_length, ctorDataList_length]; exact hj)
    rw [hFssD ψ j cA hjA] at hrj
    rw [nativeLfp_frame, hcarrier ψ ρp hsat] at hsp ⊢
    have hspF : SpineFit ρp (((dsF j ψ).drop nP).map (·.2.2)) fs := by
      simpa using (spineFit_chainHGo_iff_real (htssBits ψ j cA hjA) ((Fss₀ ψ).getD j [])
        (((dsF j ψ).drop nP).map (·.2.2)) 0 [] fs rfl hrj).mp hsp
    have hlenFs : fs.length = ((Fss₀ ψ).getD j []).length := by
      rw [hsp.length_eq]; exact chainHGo_length _ _ _ _ _
    have hmap : ((D.resIdx ψ 0 j).map (interp V (consList fs (cons (holeFam ρp (Ids ψ)
          fun vs => app (fixFamI (uAV ψ) (resSort.eval ψ) ρp (Ids ψ) nIdx rss (Tlss₀ ψ)
            (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ)) (tupW (uAV ψ) vs)) ρp))))
        = idxValsAt ρp (esF j ψ) fs := by
      show (((Ess₀ ψ).getD j []).map (·.liftN 1 ((Fss₀ ψ).getD j []).length)).map _ = _
      rw [hEss₀D ψ j cA hjA, List.map_map]
      exact List.map_congr_left fun E _ => by
        show interp V (consList fs (cons _ ρp)) (E.liftN 1 ((Fss₀ ψ).getD j []).length) = _
        rw [← hlenFs, interp_lift1_hole]
    rw [hmap]
    exact ((hframes j cA hjA).2 ψ ρp (((hframes j cA hjA).1 ψ ρp).mp hsat)).2 fs hspF
  · -- `fieldsOk`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    have hok := chainHGo_fieldsOkB (hX 0 Nat.one_pos) (htssBits ψ j cA hjA)
      (hC₀ j cA hjA ψ ρp hsat) cA.2 [] [] (by simp) (Nat.zero_le _) (ShadowRel.nil nP (ksF j)) trivial
    rw [nativeLfp_frame]
    show FieldsOkB (resSort.eval ψ) _ (chainHGo ((rssOfK ksF ctorsA.length).getD j []) _ _ _ 0)
    have hj' : j < ctorsA.length := hj
    rw [rssOfK_getD hj']
    simpa [D, nativeLfpDatum] using hok

/-! ## `LfpStored`, `LfpReads`, `LfpCtorReads`, and `LfpOwn` for `nativeLfpDatum` -/

/-- `Expr.replaceApps` fixes any term that does not mention any key `f` maps. -/
theorem replaceApps_eq_self_of_not_mentions {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us r, f c us = some r → False) :
    ∀ e : Expr md, e.replaceApps f b n = e := fun e => by
  induction e with
  | bvar _ => rfl
  | fvar _ _ _ => rfl
  | sort _ => rfl
  | lit _ => rfl
  | const c us =>
    rw [Expr.replaceApps_const]
    cases hh : (Expr.const c us).appHole? f b n with
    | none => rfl
    | some r => obtain ⟨_, _, h⟩ := Expr.appHole?_some hh; exact (hf _ _ _ h).elim
  | app a x iha ihx =>
    rw [Expr.replaceApps_app]
    cases hh : (Expr.app a x).appHole? f b n with
    | none => simp [iha, ihx]
    | some r => obtain ⟨_, _, h⟩ := Expr.appHole?_some hh; exact (hf _ _ _ h).elim
  | lam _ _ _ iht ihb => simp [Expr.replaceApps, iht, ihb]
  | forallE _ _ _ iht ihb => simp [Expr.replaceApps, iht, ihb]
  | letE _ _ _ _ iht ihv ihb => simp [Expr.replaceApps, iht, ihv, ihb]
  | proj _ _ _ ih => simp [Expr.replaceApps, ih]

/-- `Expr.replaceApps` fixes any term that resolves in an environment where every mapped key
is fresh. -/
theorem replaceApps_eq_self_of_constsResolve {env : Env md}
    {f : Key md → List Level → Option (Expr md)} {b n : Nat}
    (hf : ∀ c us r, f c us = some r → env.find? c = none) :
    ∀ e : Expr md, e.constsResolve env = true → e.replaceApps f b n = e := by
  intro e
  induction e with
  | bvar _ => intro _; rfl
  | fvar _ _ _ => intro _; rfl
  | sort _ => intro _; rfl
  | lit _ => intro _; rfl
  | const c us =>
    intro h
    rw [Expr.replaceApps_const]
    cases hh : (Expr.const c us).appHole? f b n with
    | none => rfl
    | some r =>
      unfold Expr.appHole? at hh
      cases hp : (Expr.const c us).phApp? b n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp] at hh
        cases n with
        | zero =>
          simp [Expr.phApp?] at hp
          obtain ⟨rfl, rfl⟩ := hp
          have hfr := hf c us r hh
          simp [Expr.constsResolve, hfr] at h
        | succ n => simp [Expr.phApp?] at hp
  | app a x iha ihx =>
    intro h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rw [Expr.replaceApps_app]
    cases hh : (Expr.app a x).appHole? f b n with
    | none => simp [iha h.1, ihx h.2]
    | some r =>
      exfalso
      unfold Expr.appHole? at hh
      cases hp : (Expr.app a x).phApp? b n with
      | none => rw [hp] at hh; exact nomatch hh
      | some p =>
        rw [hp] at hh
        have hhead : ∀ (m : Nat) (e : Expr md) (c : Key md) (us : List Level),
            e.phApp? b m = some (c, us) → e.constsResolve env = true →
            (env.find? c).isSome = true := by
          intro m
          induction m with
          | zero =>
            intro e c us hp' hres'
            cases e with
            | const c' us' =>
              simp only [Expr.phApp?, Option.some.injEq, Prod.mk.injEq] at hp'
              obtain ⟨rfl, rfl⟩ := hp'
              simpa [Expr.constsResolve] using hres'
            | _ => simp [Expr.phApp?] at hp'
          | succ m ihm =>
            intro e c us hp' hres'
            cases e with
            | app f' a' =>
              cases a' with
              | fvar idx _ =>
                simp only [Expr.phApp?] at hp'
                split at hp'
                · simp only [Expr.constsResolve, Bool.and_eq_true] at hres'
                  exact ihm f' c us hp' hres'.1
                · exact nomatch hp'
              | _ => simp [Expr.phApp?] at hp'
            | _ => simp [Expr.phApp?] at hp'
        have his := hhead n (.app a x) p.1 p.2 hp (by simp [Expr.constsResolve, h.1, h.2])
        rw [hf p.1 p.2 r hh] at his
        simp at his
  | lam _ _ _ iht ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.replaceApps, iht h.1, ihb h.2]
  | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.replaceApps, iht h.1, ihb h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.replaceApps, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ _ ih =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.replaceApps, ih h.2]

/-- `Expr.constsResolve` is unchanged by `Expr.shiftFromN` (only fvar indices change). -/
theorem constsResolve_shiftFromN {env : Env md} (p : Nat) :
    ∀ (m : Nat) (e : Expr md), (Expr.shiftFromN p m e).constsResolve env = e.constsResolve env := by
  have h1 : ∀ e : Expr md, (Expr.shiftFrom p e).constsResolve env = e.constsResolve env := by
    intro e
    induction e with
    | bvar _ => rfl
    | fvar i ty ih => simp only [Expr.shiftFrom]; split <;> simp [Expr.constsResolve, ih]
    | sort _ => rfl
    | const _ _ => rfl
    | lit _ => rfl
    | app _ _ ih1 ih2 => simp [Expr.shiftFrom, Expr.constsResolve, ih1, ih2]
    | lam _ _ _ ih1 ih2 => simp [Expr.shiftFrom, Expr.constsResolve, ih1, ih2]
    | forallE _ _ _ ih1 ih2 => simp [Expr.shiftFrom, Expr.constsResolve, ih1, ih2]
    | letE _ _ _ _ ih1 ih2 ih3 => simp [Expr.shiftFrom, Expr.constsResolve, ih1, ih2, ih3]
    | proj _ _ _ ih => simp [Expr.shiftFrom, Expr.constsResolve, ih]
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih => intro e; show (Expr.shiftFrom p (Expr.shiftFromN p m e)).constsResolve env = _; rw [h1, ih]

/-- A term resolving in `env` where `T` is fresh has `nestOcc [T] 0 0 = false`. -/
theorem nestOcc_false_of_constsResolve {env : Env md} {T : Key md} (hT : env.find? T = none) :
    ∀ e : Expr md, e.constsResolve env = true → e.nestOcc [T] 0 0 = false := by
  intro e
  induction e with
  | bvar _ => intro _; rfl
  | fvar _ _ _ => intro _; simp [Expr.nestOcc]
  | sort _ => intro _; rfl
  | lit _ => intro _; rfl
  | const c us =>
    intro h
    simp only [Expr.nestOcc, List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
    intro heq
    subst heq
    simp [Expr.constsResolve, hT] at h
  | app _ _ ih1 ih2 =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.nestOcc, ih1 h.1, ih2 h.2]
  | lam _ _ _ ih1 ih2 =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.nestOcc, ih1 h.1, ih2 h.2]
  | forallE _ _ _ ih1 ih2 =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.nestOcc, ih1 h.1, ih2 h.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.nestOcc, ih1 h.1.1, ih2 h.1.2, ih3 h.2]
  | proj _ _ _ ih =>
    intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp [Expr.nestOcc, ih h.2]

/-- `nestOcc` on `Expr.mkAppN`. -/
private theorem nestOcc_mkAppN (names : List (Key md)) (lo hi : Nat) :
    ∀ (as : List (Expr md)) (f : Expr md),
      (Expr.mkAppN f as).nestOcc names lo hi = false ↔
        f.nestOcc names lo hi = false ∧ ∀ a ∈ as, a.nestOcc names lo hi = false
  | [], _ => by simp [Expr.mkAppN]
  | a :: as, f => by
    show (Expr.mkAppN (.app f a) as).nestOcc names lo hi = false ↔ _
    rw [nestOcc_mkAppN names lo hi as (.app f a)]
    simp only [Expr.nestOcc, Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- `nestOcc` survives `instantiate1` backward: if `e.instantiate1 (.fvar d ty)` has
`nestOcc names 0 0 = false`, then `e` has `nestOcc names 0 0 = false`. -/
theorem nestOcc_of_instantiate1 {names : List (Key md)} {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md) (k : Nat),
      (e.instantiate1 (.fvar d ty) k).nestOcc names 0 0 = false →
      e.nestOcc names 0 0 = false := by
  intro e
  induction e with
  | bvar _ => intro _ _; rfl
  | fvar _ _ _ => intro _ _; simp [Expr.nestOcc]
  | sort _ => intro _ _; rfl
  | lit _ => intro _ _; rfl
  | const c us => intro _ h; exact h
  | app a x iha ihx =>
    intro k h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iha k h.1, ihx k h.2⟩
  | lam t b m iht ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b m iht ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro k h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s i x ih =>
    intro k h
    simp only [Expr.instantiate1, Expr.nestOcc] at h ⊢
    exact ih k h

/-- `nestOcc names 0 0` is invariant under `Expr.ErasedEq`. -/
theorem nestOcc_erasedEq {names : List (Key md)} :
    ∀ {a b : Expr md}, Expr.ErasedEq a b → a.nestOcc names 0 0 = b.nestOcc names 0 0
  | .bvar _, .bvar _, _ => rfl
  | .fvar _ _, .fvar _ _, _ => by simp [Expr.nestOcc]
  | .sort _, .sort _, _ => rfl
  | .lit _, .lit _, _ => rfl
  | .const _ _, .const _ _, ⟨h1, _⟩ => by simp [Expr.nestOcc, h1]
  | .app _ _, .app _ _, ⟨h1, h2⟩ => by simp [Expr.nestOcc, nestOcc_erasedEq h1, nestOcc_erasedEq h2]
  | .lam _ _ _, .lam _ _ _, ⟨_, h1, h2⟩ => by simp [Expr.nestOcc, nestOcc_erasedEq h1, nestOcc_erasedEq h2]
  | .forallE _ _ _, .forallE _ _ _, ⟨_, h1, h2⟩ => by simp [Expr.nestOcc, nestOcc_erasedEq h1, nestOcc_erasedEq h2]
  | .letE _ _ _ _, .letE _ _ _ _, ⟨h1, h2, h3⟩ => by
    simp [Expr.nestOcc, nestOcc_erasedEq h1, nestOcc_erasedEq h2, nestOcc_erasedEq h3]
  | .proj _ _ _, .proj _ _ _, ⟨_, _, h⟩ => by simp [Expr.nestOcc, nestOcc_erasedEq h]

/-- Building `denoteMeta` back along an opening: if every opened domain and the residual read,
the Π-telescope reads as `mkPisAV` of those domains and residual. -/
theorem denoteMeta_of_openPis {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {φ : LevelParam → Nat} :
    ∀ (n : Nat) {e : Expr md} {D : Nat} {xs : List (Expr md)} {rest : Expr md}
      {ds : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm},
      openPisAtFvars n e D = some (xs, rest) → ds.length = n →
      (∀ i x, xs[i]? = some x → denoteMeta acval env φ (D + i) x.fvarTypeD = some (ds.getD i default).2.2) →
      denoteMeta acval env φ (D + n) rest = some B →
      ∃ ab : List (Nat × Nat × AnnotTerm),
        denoteMeta acval env φ D e = some (mkPisAV ab B) ∧
        ab.map (·.2.2) = ds.map (·.2.2)
  | 0, e, D, xs, rest, ds, B, hop, hlen, _, hB => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], by simpa [mkPisAV] using hB, rfl⟩
  | n + 1, e, D, xs, rest, ds, B, hop, hlen, hdoms, hB => by
    match e, hop, ds, hlen with
    | .forallE dom body mb, hop, d :: ds, hlen =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs r hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hdom : denoteMeta acval env φ D dom = some d.2.2 := by
          simpa [Expr.fvarTypeD] using hdoms 0 (.fvar D dom) rfl
        obtain ⟨ab, hab, hmap⟩ := denoteMeta_of_openPis n hop' (by simpa using hlen)
          (fun i x hx => by
            have := hdoms (i + 1) x (by simpa using hx)
            rwa [show D + (i + 1) = D + 1 + i by omega] at this)
          (by rwa [show D + 1 + n = D + (n + 1) by omega])
        refine ⟨(0, pwBit φ mb.pw, d.2.2) :: ab, ?_, by simp [hmap]⟩
        rw [denoteMeta_forallE, hdom, hab]
        rfl
      · exact nomatch hop

/-- `Expr.ErasedEq` is preserved by `Expr.shiftFromN`. -/
theorem erasedEq_shiftFromN (p : Nat) :
    ∀ (m : Nat) {a b : Expr md}, Expr.ErasedEq a b →
      Expr.ErasedEq (Expr.shiftFromN p m a) (Expr.shiftFromN p m b) := by
  have h1 : ∀ {a b : Expr md}, Expr.ErasedEq a b →
      Expr.ErasedEq (Expr.shiftFrom p a) (Expr.shiftFrom p b) := by
    intro a
    induction a with
    | bvar i => intro b h; cases b <;> simp_all [Expr.ErasedEq, Expr.shiftFrom]
    | fvar i ty _ =>
      intro b h; cases b with
      | fvar j ty' =>
        simp only [Expr.ErasedEq] at h; subst h
        simp only [Expr.shiftFrom]; split <;> rfl
      | _ => simp [Expr.ErasedEq] at h
    | sort u => intro b h; cases b <;> simp_all [Expr.ErasedEq, Expr.shiftFrom]
    | const n us => intro b h; cases b <;> simp_all [Expr.ErasedEq, Expr.shiftFrom]
    | lit l => intro b h; cases b <;> simp_all [Expr.ErasedEq, Expr.shiftFrom]
    | app f x ihf ihx =>
      intro b h; cases b with
      | app f' x' => exact ⟨ihf h.1, ihx h.2⟩
      | _ => simp [Expr.ErasedEq] at h
    | lam t b' m iht ihb =>
      intro e h; cases e with
      | lam t' b'' m' => exact ⟨h.1, iht h.2.1, ihb h.2.2⟩
      | _ => simp [Expr.ErasedEq] at h
    | forallE t b' m iht ihb =>
      intro e h; cases e with
      | forallE t' b'' m' => exact ⟨h.1, iht h.2.1, ihb h.2.2⟩
      | _ => simp [Expr.ErasedEq] at h
    | letE t v b' _ iht ihv ihb =>
      intro e h; cases e with
      | letE t' v' b'' _ => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
      | _ => simp [Expr.ErasedEq] at h
    | proj s i x ih =>
      intro e h; cases e with
      | proj s' i' x' => exact ⟨h.1, h.2.1, ih h.2.2⟩
      | _ => simp [Expr.ErasedEq] at h
  intro m
  induction m with
  | zero => intro _ _ h; exact h
  | succ m ih => intro _ _ h; exact h1 (ih h)

/-- `Expr.ErasedEq` is preserved by `holeAbs`. -/
theorem erasedEq_holeAbs (ctx : NestCtx md) {a b : Expr md} (h : Expr.ErasedEq a b) :
    Expr.ErasedEq (holeAbs ctx a) (holeAbs ctx b) :=
  Expr.replaceApps_erasedEq (fun c us => by
    cases nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP c us with
    | none => exact .none
    | some e => exact .some (Expr.ErasedEq.rfl e)) _ _
    (erasedEq_shiftFromN ctx.nP ctx.names.length h)

/-- A term resolving shallowly in `env₀` (where `T` is fresh) has `holeAbs` equal up to erasure to
`Expr.shiftFromN nP 1 e`, and mentions no `T`. -/
theorem holeAbs_free_occ {env₀ env : Env md} {T : Key md} {lps : List LevelParam} {nP : Nat}
    {e : Expr md} (hTfresh : env₀.find? T = none) (hres : e.constsResolveShallow env₀ = true) :
    let ctx : NestCtx md := ⟨[T], lps, nP, [], [], .zero, env.find?⟩
    Expr.ErasedEq (holeAbs ctx e) (Expr.shiftFromN nP 1 e) ∧
    (holeAbs ctx e).nestOcc [T] 0 0 = false := by
  intro ctx
  have hshRes : (Expr.shiftFromN nP 1 e.eraseFvarTypes).constsResolve env₀ = true := by
    rw [constsResolve_shiftFromN]; exact hres
  have hrepl : holeAbs ctx e.eraseFvarTypes = Expr.shiftFromN nP 1 e.eraseFvarTypes :=
    replaceApps_eq_self_of_constsResolve (env := env₀) (fun c us r hr => by
      simp only [Ix.Kernel.nestCanonSub, ctx] at hr
      split at hr
      · cases hfi : ([T].findIdx? (· == c)) with
        | none => rw [hfi] at hr; simp at hr
        | some idx =>
          have hmem := (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
          simp only [beq_iff_eq] at hmem
          have hidx : idx = 0 := by
            have := (List.findIdx?_eq_some_iff_getElem.mp hfi).1; simp at this; omega
          subst hidx
          simp only [List.getElem_cons_zero] at hmem
          rw [← hmem]; exact hTfresh
      · exact nomatch hr) _ hshRes
  have hEq : Expr.ErasedEq (holeAbs ctx e) (Expr.shiftFromN nP 1 e) := by
    refine Expr.ErasedEq.trans (erasedEq_holeAbs ctx e.eraseFvarTypes_erasedEq) ?_
    rw [hrepl]
    exact erasedEq_shiftFromN nP 1 e.eraseFvarTypes_erasedEq.symm
  refine ⟨hEq, ?_⟩
  rw [nestOcc_erasedEq (erasedEq_holeAbs ctx e.eraseFvarTypes_erasedEq), hrepl]
  exact nestOcc_false_of_constsResolve hTfresh _ hshRes

/-- Reading `holeAbs ctx e` at depth `d + 1` for a term `e` resolving shallowly in `env₀` (where
`T` is fresh) is `ea.liftN 1 (d - nP)`. -/
theorem denoteMeta_holeAbs_free {env₀ env : Env md} {m : EnvModel V env}
    {T : Key md} {lps : List LevelParam} {nP d : Nat} {e : Expr md} {ea : AnnotTerm}
    (hTfresh : env₀.find? T = none) (hpd : nP ≤ d) (hws : Expr.WScoped d e)
    (hres : e.constsResolveShallow env₀ = true)
    (hr : denoteMeta m.acval env ψ d e = some ea) :
    let ctx : NestCtx md := ⟨[T], lps, nP, [], [], .zero, env.find?⟩
    (holeAbs ctx e).nestOcc [T] 0 0 = false ∧
    denoteMeta m.acval env ψ (d + 1) (holeAbs ctx e) = some (ea.liftN 1 (d - nP)) := by
  intro ctx
  obtain ⟨hEq, hocc⟩ := holeAbs_free_occ (env := env) (lps := lps) (nP := nP) hTfresh hres
  refine ⟨hocc, ?_⟩
  rw [denoteMeta_erasedEq hEq]
  have h := denoteMeta_shiftFromN (acval := m.acval) (env := env) (φ := ψ) m.acval_closed 1 hpd hws
  rw [hr, Option.map_some] at h
  exact h

/-- `DenoteMetaSpine` for a list of terms resolving shallowly in `env₀` under `holeAbs ctx`. -/
theorem denoteMetaSpine_holeAbs_free {env₀ env : Env md} {m : EnvModel V env}
    {T : Key md} {lps : List LevelParam} {nP d : Nat} {ψ : LevelParam → Nat}
    (hTfresh : env₀.find? T = none) (hpd : nP ≤ d) :
    ∀ {es : List (Expr md)} {vs : List AnnotTerm},
      (∀ e ∈ es, e.constsResolveShallow env₀ = true) →
      (∀ e ∈ es, Expr.WScoped d e) →
      DenoteMetaSpine m.acval env ψ d es vs →
      let ctx : NestCtx md := ⟨[T], lps, nP, [], [], .zero, env.find?⟩
      DenoteMetaSpine m.acval env ψ (d + 1) (es.map (holeAbs ctx)) (vs.map (·.liftN 1 (d - nP)))
  | [], [], _, _, .nil => .nil
  | e :: _es, _v :: _vs, hres, hws, .cons he htl =>
    .cons (denoteMeta_holeAbs_free hTfresh hpd (hws e List.mem_cons_self)
      (hres e List.mem_cons_self) he).2
      (denoteMetaSpine_holeAbs_free hTfresh hpd
        (fun a ha => hres a (List.mem_cons_of_mem _ ha))
        (fun a ha => hws a (List.mem_cons_of_mem _ ha)) htl)

/-- `Expr.WScoped` for every variable annotation opened by `openPisAtFvars`, plus the residual. -/
theorem openPisAtFvars_wscoped :
    ∀ (n : Nat) {e : Expr md} {D : Nat} {xs : List (Expr md)} {rest : Expr md},
      openPisAtFvars n e D = some (xs, rest) → Expr.WScoped D e →
      Expr.WScoped (D + n) rest ∧ ∀ i x, xs[i]? = some x → Expr.WScoped (D + i) x.fvarTypeD
  | 0, e, D, xs, rest, hop, hws => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨by simpa using hws, fun _ _ hx => nomatch hx⟩
  | n + 1, e, D, xs, rest, hop, hws => by
    match e, hop with
    | .forallE dom body mb, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs r hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        simp only [Expr.WScoped] at hws
        have hdomWS : Expr.WScoped D dom := hws.1
        have hbodWS : Expr.WScoped (D + 1) (body.instantiate1 (.fvar D dom) 0) :=
          Expr.WScoped.instantiate1 hdomWS 0 hws.2
        obtain ⟨hr, hxs⟩ := openPisAtFvars_wscoped n hop' hbodWS
        refine ⟨by rwa [show D + 1 + n = D + (n + 1) by omega] at hr, fun i x hx => ?_⟩
        cases i with
        | zero =>
          obtain rfl : Expr.fvar D dom = x := Option.some.inj hx
          simpa [Expr.fvarTypeD] using hdomWS
        | succ i =>
          have := hxs i x hx
          rwa [show D + 1 + i = D + (i + 1) by omega] at this
      · exact nomatch hop

/-- Reading `e'` back along an opening matches `mkPisAV (liftTele1 k tl) B'` with the exact
binder bits of an erasure-equal-via-`holeAbs` original reading of `e`. -/
theorem denoteMeta_of_openPis_bits {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {ctx : NestCtx md} :
    ∀ (n : Nat) {e e' : Expr md} {k : Nat} {xs xs' : List (Expr md)} {rest rest' : Expr md}
      {tl : List (Nat × Nat × AnnotTerm)} {B₀ B' : AnnotTerm},
      openPisAtFvars n e (ctx.nP + k) = some (xs, rest) →
      openPisAtFvars n e' (ctx.nP + ctx.names.length + k) = some (xs', rest') →
      Expr.ErasedEq e' (holeAbs ctx e) →
      tl.length = n →
      denoteMeta acval env φ (ctx.nP + k) e = some (mkPisAV tl B₀) →
      (∀ (i : Nat) (x' : Expr md), xs'[i]? = some x' →
        denoteMeta acval env φ (ctx.nP + ctx.names.length + k + i) x'.fvarTypeD
          = some ((tl.getD i default).2.2.liftN 1 (k + i))) →
      denoteMeta acval env φ (ctx.nP + ctx.names.length + k + n) rest' = some B' →
      denoteMeta acval env φ (ctx.nP + ctx.names.length + k) e'
        = some (mkPisAV (liftTele1 k tl) B') := by
  intro n
  induction n with
  | zero =>
    intro e e' k xs xs' rest rest' tl B₀ B' _ hop' _ hlen _ _ hB'
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
    obtain ⟨rfl, rfl⟩ := hop'
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simpa [liftTele1, mkPisAV] using hB'
  | succ n ih =>
    intro e e' k xs xs' rest rest' tl B₀ B' hop hop' heq hlen hread hdoms hB'
    match tl, hlen with
    | (b1, b2, A) :: restTl, hlen =>
      match e, hop with
      | .forallE dom body mb, hop =>
        simp only [openPisAtFvars] at hop
        split at hop
        · next fvs r hop1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          obtain ⟨domA, bodA, _, hbodR, heqPi⟩ := denoteMeta_forallE_inv hread
          simp only [mkPisAV, AnnotTerm.pi.injEq] at heqPi
          obtain ⟨rfl, rfl, -, rfl⟩ := heqPi
          rw [holeAbs_forallE] at heq
          cases e' with
          | forallE dom' body' mb' =>
            obtain ⟨rfl, -, hbodE⟩ := heq
            simp only [openPisAtFvars] at hop'
            split at hop'
            · next fvs' r' hop1' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hop'
              obtain ⟨rfl, rfl⟩ := hop'
              have hdom' : denoteMeta acval env φ (ctx.nP + ctx.names.length + k) dom'
                  = some (A.liftN 1 k) := by
                simpa [Expr.fvarTypeD] using hdoms 0 (.fvar (ctx.nP + ctx.names.length + k) dom') rfl
              have hbodE' : Expr.ErasedEq
                  (body'.instantiate1 (.fvar (ctx.nP + ctx.names.length + k) dom') 0)
                  (holeAbs ctx (body.instantiate1 (.fvar (ctx.nP + k) dom) 0)) := by
                rw [holeAbs_instantiate1 body 0]
                exact Expr.ErasedEq.instantiate1 (v := .fvar _ dom') (v' := .fvar _ _) hbodE
                  (by show ctx.nP + ctx.names.length + k = ctx.nP + k + ctx.names.length; omega)
              have hbod' := ih (k := k + 1) (tl := restTl) (B₀ := B₀) (B' := B')
                (by rwa [show ctx.nP + (k + 1) = ctx.nP + k + 1 by omega])
                (by rwa [show ctx.nP + ctx.names.length + (k + 1) = ctx.nP + ctx.names.length + k + 1 by omega])
                hbodE' (by simpa using hlen)
                (by rwa [show ctx.nP + (k + 1) = ctx.nP + k + 1 by omega])
                (fun i x' hx' => by
                  have h := hdoms (i + 1) x' (by simpa using hx')
                  rw [show ctx.nP + ctx.names.length + (k + 1) + i = ctx.nP + ctx.names.length + k + (i + 1) by omega,
                    show k + 1 + i = k + (i + 1) by omega]
                  exact h)
                (by rwa [show ctx.nP + ctx.names.length + (k + 1) + n = ctx.nP + ctx.names.length + k + (n + 1) by omega])
              rw [denoteMeta_forallE, hdom',
                show ctx.nP + ctx.names.length + k + 1 = ctx.nP + ctx.names.length + (k + 1) by omega,
                hbod']
              rfl
            · exact nomatch hop'
          | _ => simp [Expr.ErasedEq] at heq
        · exact nomatch hop

/-- `LfpCtorReads` for `nativeLfpDatum` at the constructors' environment (telescope former). -/
theorem nativeLfp_ctorReads {env₀ envC : Env md} {m : EnvModel V envC}
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvTa : ConstantVal md} {caps : IndCaps md}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {idxF : Nat → List (Expr md)}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF : Nat → List (Option Nat)}
    {fvsPF xFvsF : Nat → List (Expr md)} {xrestF : Nat → Expr md}
    {eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (hTfresh : env₀.find? T = none)
    (hfT : envC.find? T = some (.indInfo cvTa caps))
    (hlpsT : cvTa.levelParams = lps)
    (hstripT : ∃ bs, cvTa.type.stripPis (nP + nIdx) = some (bs, .sort resSort))
    (hFD : FormerData m cvTa (nP + nIdx) resSort ppsAll)
    (hcf : ∀ j cA, ctorsA[j]? = some cA →
      envC.find? cA.1.name = some (.ctorInfo cA.1 nP cA.2) ∧
      cA.1.levelParams = lps ∧
      FixCtorDataI m env₀ T lps cA.1 nP cA.2 nIdx resSort isProp large (idxF j) (dsF j) (esF j)
        (srcsF j) (ksF j) (fvsPF j) (xFvsF j) (xrestF j) (eissF j) (tssF j))
    (hFss₀D : ∀ ψ j cA, ctorsA[j]? = some cA →
      ∀ i, i < cA.2 → (ksF j).getD i .ordinary = .ordinary →
        ((Fss₀ ψ).getD j []).getD i default = ((dsF j ψ).getD (nP + i) default).2.2)
    (hFss₀Len : ∀ ψ j cA, ctorsA[j]? = some cA → ((Fss₀ ψ).getD j []).length = cA.2)
    (hEss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Ess₀ ψ).getD j [] = esF j ψ)
    (hEiss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Eiss₀ ψ).getD j [] = eissF j ψ)
    (hTlss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Tlss₀ ψ).getD j [] = tssF j ψ)
    (hpars : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take nP).map (·.2.2)).reverse ρ →
      Sat V (((dsF j ψ).take nP).map (·.2.2)).reverse ρ) :
    LfpCtorReads m.acval envC
      (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀) := by
  let D := nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀
  let ctx : NestCtx md := ⟨[T], lps, nP, [], [], .zero, envC.find?⟩
  refine ⟨rfl, fun c hc j hj => ?_⟩
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨hfC, hlpsC, hD⟩ := hcf j cA hjA
  have hname : D.ctorName 0 j = cA.1.name := by
    show (ctorsA.getD j default).1.name = _; rw [List.getD_eq_getElem?_getD, hjA]; rfl
  have hCf : cA.1.type.hasFvar = false := (m.wf _ (List.mem_of_find?_eq_some hfC)).1
  have hTf : cvTa.type.hasFvar = false := (m.wf _ (List.mem_of_find?_eq_some hfT)).1
  -- Build the canonical abstraction `A` and relate it to `holeAbs ctx crest`
  obtain ⟨crest, hopP, hopX⟩ := hD.opens
  have hio := instPisWith_of_openPis nP hopP
  have hEqP : Expr.ErasedEqL (fvsPF j) (canonParams nP) :=
    erasedEqL_of_fvarIdx _ _ 0 (fun i x hx => by simpa using hD.pIdx i x hx)
      (fun i x hx => ⟨.sort .zero, by rw [canonParams_getElem? hx, Nat.zero_add]⟩)
      (by rw [hD.pLen, canonParams_length])
  obtain ⟨crestC, hinstC, hEqCrest⟩ := instPisWith_erasedEq hEqP (Expr.ErasedEq.rfl _) hio
  have hAeq : Ix.Kernel.nestCanonCrest [T] (cA.1.levelParams.map .param) nP cA.1.type
      = some (crestC.replaceApps (nestCanonSub [T] (lps.map .param) nP) 0 nP) := by
    rw [hlpsC]
    unfold Ix.Kernel.nestCanonCrest
    change (instPisWith (canonParams nP) cA.1.type).map _ = _
    rw [hinstC]; rfl
  let A := crestC.replaceApps (nestCanonSub [T] (lps.map .param) nP) 0 nP
  have hcrestWS : Expr.WScoped nP crest := by
    simpa using (openPisAtFvars_wscoped nP hopP (Expr.WScoped.of_not_hasFvar hCf)).1
  have hcrestShift : Expr.shiftFromN nP 1 crest = crest :=
    Expr.shiftFromN_eq_self_of_fvarsBelow 1 (Expr.WScoped.fvarsBelow hcrestWS)
  have hEqA : Expr.ErasedEq A (holeAbs ctx crest) := by
    change Expr.ErasedEq (crestC.replaceApps (nestCanonSub [T] (lps.map .param) nP) 0 nP)
      ((Expr.shiftFromN nP 1 crest).replaceApps (nestCanonSub [T] (lps.map .param) nP) 0 nP)
    rw [hcrestShift]
    exact Expr.replaceApps_erasedEq (fun c us => by
      cases nestCanonSub [T] (lps.map .param) nP c us with
      | none => exact .none
      | some e => exact .some (Expr.ErasedEq.rfl e)) _ _ hEqCrest.symm
  -- Open `A` along `cA.2` fields: matches `holeAbs ctx` of the concrete opening
  obtain ⟨xsA, restA, hopA, hEqRest⟩ := openPisAtFvars_holeAbs (ctx := ctx) cA.2
    (j := 0) (by simpa using hopX) hEqA
  have hlenXsA : xsA.length = cA.2 := openPisAtFvars_length cA.2 hopA
  -- Relate each opened variable of `A` to `holeAbs ctx` of the concrete variable, plus `nestOcc`
  have hdomEq : ∀ (n : Nat) (e e' : Expr md) (k : Nat) (xs xs' : List (Expr md)) (r r' : Expr md),
      openPisAtFvars n e (nP + k) = some (xs, r) →
      openPisAtFvars n e' (nP + 1 + k) = some (xs', r') →
      Expr.ErasedEq e' (holeAbs ctx e) →
      (∀ (i : Nat) (x x' : Expr md), xs[i]? = some x → xs'[i]? = some x' →
        Expr.ErasedEq x'.fvarTypeD (holeAbs ctx x.fvarTypeD)) ∧
      ((∀ (i : Nat) (x : Expr md), xs'[i]? = some x → x.fvarTypeD.nestOcc [T] 0 0 = false) →
        r'.nestOcc [T] 0 0 = false → e'.nestOcc [T] 0 0 = false) := by
    intro n
    induction n with
    | zero =>
      intro e e' k xs xs' r r' h1 h2 _
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨(fun _ _ _ h _ => nomatch h), (fun _ hr => hr)⟩
    | succ n ih =>
      intro e e' k xs xs' r r' h1 h2 heq
      match e, h1 with
      | .forallE dom body mb, h1 =>
        simp only [openPisAtFvars] at h1
        split at h1
        · next fvs r1 hop1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rw [holeAbs_forallE] at heq
          cases e' with
          | forallE dom' body' mb' =>
            simp only [openPisAtFvars] at h2
            split at h2
            · next fvs' r1' hop1' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
              obtain ⟨rfl, rfl⟩ := h2
              obtain ⟨-, hdomE, hbodE⟩ := heq
              have hbodE' : Expr.ErasedEq
                  (body'.instantiate1 (.fvar (nP + 1 + k) dom') 0)
                  (holeAbs ctx (body.instantiate1 (.fvar (nP + k) dom) 0)) := by
                rw [holeAbs_instantiate1 body 0]
                exact Expr.ErasedEq.instantiate1 (v := .fvar _ dom') (v' := .fvar _ _) hbodE
                  (by show nP + 1 + k = nP + k + 1; omega)
              obtain ⟨ihD, ihO⟩ := ih _ _ (k + 1) fvs fvs' r1 r1'
                (by rwa [show nP + (k + 1) = nP + k + 1 by omega])
                (by rwa [show nP + 1 + (k + 1) = nP + 1 + k + 1 by omega]) hbodE'
              refine ⟨fun i x x' hx hx' => ?_, fun hxs hr' => ?_⟩
              · cases i with
                | zero =>
                  obtain rfl : .fvar (nP + k) dom = x := Option.some.inj hx
                  obtain rfl : .fvar (nP + 1 + k) dom' = x' := Option.some.inj hx'
                  exact hdomE
                | succ i => exact ihD i x x' hx hx'
              · have h0 := hxs 0 (.fvar (nP + 1 + k) dom') rfl
                have hrestO := ihO (fun i x hx => hxs (i + 1) x hx) hr'
                simp only [Expr.nestOcc, Bool.or_eq_false_iff]
                exact ⟨h0, nestOcc_of_instantiate1 body' 0 hrestO⟩
            · exact nomatch h2
          | _ => simp [Expr.ErasedEq] at heq
        · exact nomatch h1
  obtain ⟨hdomEqF, hoccBuild⟩ := hdomEq cA.2 crest A 0 (xFvsF j) xsA (xrestF j) restA
    (by simpa using hopX) (by simpa [ctx] using hopA) hEqA
  obtain ⟨hrestWS, hdomsWS⟩ := openPisAtFvars_wscoped cA.2 hopX hcrestWS
  -- Residual shape: `xrestF j = mkAppN (.const T (lps.map .param)) (fvsPF j ++ idxF j)`
  have hrestShape : xrestF j = Expr.mkAppN (.const T (lps.map .param)) (fvsPF j ++ idxF j) := by
    have hopAll : openPisAtFvars (nP + cA.2) cA.1.type 0 = some (fvsPF j ++ xFvsF j, xrestF j) :=
      openPisAtFvars_add nP hopP (by rw [Nat.zero_add]; exact hopX)
    obtain ⟨cbs, es, hstripC, _⟩ := hD.resid
    have hinst := openPisAtFvars_instSeq (nP + cA.2) hopAll hstripC
    have hclAll : ∀ a ∈ fvsPF j ++ xFvsF j, a.looseBVarsBounded 0 = true := by
      intro a ha
      rcases List.mem_append.mp ha with haP | haX
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem haP
        obtain ⟨ty, rfl⟩ := hD.pIdx k a hk
        rfl
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem haX
        obtain ⟨ty, rfl⟩ := hD.xIdx k a hk
        rfl
    rw [Expr.instSeq_mkAppN, Expr.instSeq_eq_self _ _ (e := .const T (lps.map .param)) rfl,
      List.map_append, show nP + cA.2 - 1 = cA.2 + nP - 1 by omega,
      Ix.Kernel.map_instSeq_structPsAt (fvsPF j ++ xFvsF j) cA.2 nP hclAll
        (by simp [hD.pLen]),
      List.take_left' hD.pLen] at hinst
    have hidx : idxF j = es.map (Expr.instSeq (fvsPF j ++ xFvsF j) (cA.2 + nP - 1)) := by
      rw [hD.idxEq, hinst, Expr.getAppArgs_mkAppN]
      simp [Expr.getAppArgs, hD.pLen]
    rw [hinst, ← hidx]
  have hrestAbs : holeAbs ctx (xrestF j)
      = Expr.mkAppN (.fvar nP (.sort .zero)) ((idxF j).map (holeAbs ctx)) := by
    rw [hrestShape]
    exact holeAbs_memberApp (ctx := ctx) (t := 0) (by simp [ctx]) (by simp [ctx])
      hD.pLen hD.pIdx (idxF j)
  have hidxFree : ∀ e ∈ idxF j, e.constsResolveShallow env₀ = true ∧ Expr.WScoped (nP + cA.2) e := by
    intro e he
    refine ⟨hD.opened.residRes e (by rw [← hD.idxEq]; exact he), ?_⟩
    rw [hD.idxEq] at he
    exact Expr.WScoped.getAppArgs hrestWS e (List.mem_of_mem_drop he)
  have hrestOcc : restA.nestOcc [T] 0 0 = false := by
    rw [nestOcc_erasedEq hEqRest, hrestAbs, nestOcc_mkAppN]
    refine ⟨by simp [Expr.nestOcc], fun a ha => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (holeAbs_free_occ (env := envC) (lps := lps) (nP := nP) hTfresh (hidxFree e he).1).2
  -- Field-wise `nestOcc = false` and `denoteMeta` matching `D.fields ψ 0 j`
  have hfieldFacts : ∀ i xA, xsA[i]? = some xA →
      xA.fvarTypeD.nestOcc [T] 0 0 = false ∧
      ∀ ψ, denoteMeta m.acval envC ψ (nP + 1 + i) xA.fvarTypeD
        = some ((D.fields ψ 0 j).getD i default) := by
    intro i xA hxA
    have hi : i < cA.2 := by rw [← hlenXsA]; exact (List.getElem?_eq_some_iff.mp hxA).1
    have hiX : i < (xFvsF j).length := by rw [hD.xLen]; exact hi
    obtain ⟨x, hx⟩ : ∃ x, (xFvsF j)[i]? = some x := ⟨_, List.getElem?_eq_getElem hiX⟩
    have hEqX : Expr.ErasedEq xA.fvarTypeD (holeAbs ctx x.fvarTypeD) := hdomEqF i x xA hx hxA
    have hwsX : Expr.WScoped (nP + i) x.fvarTypeD := hdomsWS i x hx
    have hfieldAt : ∀ ψ, (D.fields ψ 0 j).getD i default =
        if (rsOf (ksF j)).getD i false then
          slotH (((Tlss₀ ψ).getD j []).getD i []) (((Eiss₀ ψ).getD j []).getD i []) i
        else (((Fss₀ ψ).getD j []).getD i default).liftN 1 i := by
      intro ψ
      show (chainHGo ((rssOfK ksF ctorsA.length).getD j []) ((Tlss₀ ψ).getD j [])
        ((Eiss₀ ψ).getD j []) ((Fss₀ ψ).getD j []) 0).getD i default = _
      have hj' : j < ctorsA.length := hj
      have hiF : i < ((Fss₀ ψ).getD j []).length := by rw [hFss₀Len ψ j cA hjA]; exact hi
      rw [rssOfK_getD hj', List.getD_eq_getElem?_getD, chainHGo_getElem?, Nat.zero_add,
        List.getElem?_eq_getElem hiF, Option.map_some, Option.getD_some, getElem_eq_getD _ hiF]
    rcases hD.opened.kinds i hi with hk | hk | hk
    · -- Ordinary field
      have hres := hD.opened.ord i x hx hk
      have hrsFalse : (rsOf (ksF j)).getD i false = false := by
        cases h : (rsOf (ksF j)).getD i false with
        | false => rfl
        | true =>
          have hrec := (rsOf_getD_iff (by rw [hD.ksLen]; exact hi)).mp h
          rcases hrec with h1 | h2
          · rw [hk] at h1; exact nomatch h1
          · rw [hk] at h2; exact nomatch h2
      refine ⟨by rw [nestOcc_erasedEq hEqX]; exact (holeAbs_free_occ (env := envC) (lps := lps) (nP := nP) hTfresh hres).2,
        fun ψ => ?_⟩
      rw [hfieldAt ψ, if_neg (by rw [hrsFalse]; exact Bool.false_ne_true),
        hFss₀D ψ j cA hjA i hi hk, denoteMeta_erasedEq hEqX]
      have hr := (denoteMeta_holeAbs_free (m := m) (ψ := ψ) (lps := lps) (nP := nP)
        hTfresh (Nat.le_add_right nP i) hwsX hres (hD.domRead ψ i x hx)).2
      simpa [Nat.add_sub_cancel_left, show nP + i + 1 = nP + 1 + i by omega] using hr
    · -- Recursive field
      obtain ⟨hfn, htake, -, hresE, -, -⟩ := hD.opened.recF i x hx hk
      have hshape : x.fvarTypeD
          = Expr.mkAppN (.const T (lps.map .param)) (fvsPF j ++ x.fvarTypeD.getAppArgs.drop nP) := by
        conv => lhs; rw [← Expr.mkAppN_getApp x.fvarTypeD]
        rw [hfn, ← htake, List.take_append_drop]
      have habs : holeAbs ctx x.fvarTypeD
          = Expr.mkAppN (.fvar nP (.sort .zero)) ((x.fvarTypeD.getAppArgs.drop nP).map (holeAbs ctx)) := by
        have hma := holeAbs_memberApp (ctx := ctx) (t := 0) (by simp [ctx]) (by simp [ctx])
          hD.pLen hD.pIdx (x.fvarTypeD.getAppArgs.drop nP)
        simpa [ctx, ← hshape] using hma
      have hrsTrue : (rsOf (ksF j)).getD i false = true :=
        (rsOf_getD_iff (by rw [hD.ksLen]; exact hi)).mpr (Or.inl hk)
      refine ⟨?_, fun ψ => ?_⟩
      · rw [nestOcc_erasedEq hEqX, habs, nestOcc_mkAppN]
        refine ⟨by simp [Expr.nestOcc], fun a ha => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        exact (holeAbs_free_occ (env := envC) (lps := lps) (nP := nP) hTfresh (hresE e he)).2
      · rw [hfieldAt ψ, if_pos hrsTrue, hTlss₀D ψ j cA hjA, hEiss₀D ψ j cA hjA,
          hD.tssNone ψ i (by rw [hk]; decide), denoteMeta_erasedEq hEqX, habs]
        have hsp := denoteMetaSpine_holeAbs_free (m := m) (ψ := ψ) (lps := lps) (nP := nP)
          hTfresh (Nat.le_add_right nP i) hresE
          (fun e he => Expr.WScoped.getAppArgs hwsX e (List.mem_of_mem_drop he))
          (hD.eisRead ψ i x hx hk)
        rw [Nat.add_sub_cancel_left, show nP + i + 1 = nP + 1 + i by omega] at hsp
        have hfvar : denoteMeta m.acval envC ψ (nP + 1 + i) (.fvar nP (.sort .zero))
            = some (.bvar i) := by
          rw [denoteMeta_fvar]
          congr 2; omega
        rw [denoteMeta_mkAppN hsp hfvar]
        rfl
    · -- Reflexive field
      obtain ⟨afvs, body, hopR, _, hresA, hfn, htake, -, hresE, -, -⟩ := hD.opened.reflF i x hx hk
      have hrsTrue : (rsOf (ksF j)).getD i false = true :=
        (rsOf_getD_iff (by rw [hD.ksLen]; exact hi)).mpr (Or.inr hk)
      let mLen := (x.fvarTypeD.piBinders).1.length
      obtain ⟨afvsA, bodyA, hopRA, hEqBody⟩ := openPisAtFvars_holeAbs (ctx := ctx) mLen
        (j := i) hopR hEqX
      obtain ⟨hdomEqR, hoccR⟩ := hdomEq mLen x.fvarTypeD xA.fvarTypeD i afvs afvsA body bodyA
        hopR (by simpa [ctx] using hopRA) hEqX
      obtain ⟨hbodyWS, hafvsWS⟩ := openPisAtFvars_wscoped mLen hopR hwsX
      have hlenAfvsA : afvsA.length = mLen := openPisAtFvars_length mLen hopRA
      have hlenAfvs : afvs.length = mLen := openPisAtFvars_length mLen hopR
      have hbodyShape : body
          = Expr.mkAppN (.const T (lps.map .param)) (fvsPF j ++ body.getAppArgs.drop nP) := by
        conv => lhs; rw [← Expr.mkAppN_getApp body]
        rw [hfn, ← htake, List.take_append_drop]
      have hbodyAbs : holeAbs ctx body
          = Expr.mkAppN (.fvar nP (.sort .zero)) ((body.getAppArgs.drop nP).map (holeAbs ctx)) := by
        have hma := holeAbs_memberApp (ctx := ctx) (t := 0) (by simp [ctx]) (by simp [ctx])
          hD.pLen hD.pIdx (body.getAppArgs.drop nP)
        simpa [ctx, ← hbodyShape] using hma
      refine ⟨?_, fun ψ => ?_⟩
      · refine hoccR (fun l aA haA => ?_) ?_
        · have hl : l < mLen := by rw [← hlenAfvsA]; exact (List.getElem?_eq_some_iff.mp haA).1
          obtain ⟨a, ha⟩ : ∃ a, afvs[l]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          rw [nestOcc_erasedEq (hdomEqR l a aA ha haA)]
          exact (holeAbs_free_occ (env := envC) (lps := lps) (nP := nP) hTfresh
            (hresA a (List.mem_of_getElem? ha))).2
        · rw [nestOcc_erasedEq hEqBody, hbodyAbs, nestOcc_mkAppN]
          refine ⟨by simp [Expr.nestOcc], fun a ha => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          exact (holeAbs_free_occ (env := envC) (lps := lps) (nP := nP) hTfresh (hresE e he)).2
      · rw [hfieldAt ψ, if_pos hrsTrue, hTlss₀D ψ j cA hjA, hEiss₀D ψ j cA hjA]
        obtain ⟨afvs', body', hopR', hlenTl, hafvsRead, hbodyEis⟩ := hD.reflOpen ψ i x hx hk
        rw [hlenTl] at hopR'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hopR.symm.trans hopR'))
        have hdomX : denoteMeta m.acval envC ψ (nP + i) x.fvarTypeD
            = some (mkPisAV ((tssF j ψ).getD i [])
                (AnnotTerm.mkAppN (m.acval T ψ)
                  (paramBvarsAt nP (nP + i + ((tssF j ψ).getD i []).length) ++ (eissF j ψ).getD i []))) := by
          rw [hD.domRead ψ i x hx, hD.reflEntry ψ i hk hi]
        have hbodyRead : denoteMeta m.acval envC ψ (nP + 1 + i + mLen) bodyA
            = some (AnnotTerm.mkAppN (.bvar (i + mLen)) (((eissF j ψ).getD i []).map (·.liftN 1 (i + mLen)))) := by
          rw [denoteMeta_erasedEq hEqBody, hbodyAbs]
          have hsp := denoteMetaSpine_holeAbs_free (m := m) (ψ := ψ) (lps := lps) (nP := nP)
            hTfresh (show nP ≤ nP + i + mLen by omega) hresE
            (fun e he => Expr.WScoped.getAppArgs hbodyWS e (List.mem_of_mem_drop he))
            (by rwa [hlenTl] at hbodyEis)
          rw [show nP + i + mLen - nP = i + mLen by omega,
            show nP + i + mLen + 1 = nP + 1 + i + mLen by omega] at hsp
          have hfvar : denoteMeta m.acval envC ψ (nP + 1 + i + mLen) (.fvar nP (.sort .zero))
              = some (.bvar (i + mLen)) := by
            rw [denoteMeta_fvar]
            congr 2; omega
          exact denoteMeta_mkAppN hsp hfvar
        have hres := denoteMeta_of_openPis_bits (ctx := ctx) mLen
          (e := x.fvarTypeD) (e' := xA.fvarTypeD) (k := i) (tl := (tssF j ψ).getD i [])
          hopR (by simpa [ctx] using hopRA) hEqX hlenTl hdomX
          (fun l aA haA => by
            have hl : l < mLen := by rw [← hlenAfvsA]; exact (List.getElem?_eq_some_iff.mp haA).1
            obtain ⟨a, ha⟩ : ∃ a, afvs[l]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
            rw [show ctx.nP + ctx.names.length + i + l = nP + 1 + i + l by simp [ctx],
              denoteMeta_erasedEq (hdomEqR l a aA ha haA)]
            have hr := (denoteMeta_holeAbs_free (m := m) (ψ := ψ) (lps := lps) (nP := nP)
              hTfresh (show nP ≤ nP + i + l by omega) (hafvsWS l a ha)
              (hresA a (List.mem_of_getElem? ha)) (hafvsRead l a ha)).2
            simpa [show nP + i + l - nP = i + l by omega,
              show nP + i + l + 1 = nP + 1 + i + l by omega] using hr)
          (by simpa [ctx] using hbodyRead)
        have hlenTl' : ((tssF j ψ).getD i []).length = mLen := hlenTl
        rw [show ctx.nP + ctx.names.length + i = nP + 1 + i by simp [ctx], ← hlenTl'] at hres
        exact hres
  have hAocc : A.nestOcc [T] 0 0 = false :=
    hoccBuild (fun i xA hxA => (hfieldFacts i xA hxA).1) hrestOcc
  -- Now assemble `LfpCtorReads`
  refine ⟨cA.1, nP, cA.2, by rw [hname]; exact hfC, hCf, fun mm hmm => ?_,
    fun ψ dsC bodyC hrd' hle ρ hsat => ?_, A, hAeq, hAocc, fun ψ => ?_⟩
  · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cvTa, caps, hfT, by rw [hlpsT, hlpsC]⟩
  · have hle' : nP ≤ (dsF j ψ).length := by rw [hD.len ψ]; omega
    have h1 := stripPisAV_mkPisAV_take nP dsC bodyC hle
    have h2 := stripPisAV_mkPisAV_take nP (dsF j ψ) (ctorBodyAVI m T nP cA.2 ψ (esF j ψ)) hle'
    rw [← Option.some.inj (hrd'.symm.trans (hD.read ψ)), h1] at h2
    have htk : dsC.take nP = (dsF j ψ).take nP := (Prod.mk.inj (Option.some.inj h2)).1
    rw [htk]
    exact hpars j cA hjA ψ ρ hsat
  · have hlenP : (D.params ψ).length = nP := by
      simp only [D, nativeLfpDatum, List.length_map, List.length_take, hFD.len ψ]; omega
    have hlenF : (D.fields ψ 0 j).length = cA.2 := by
      show (chainHGo _ _ _ _ _).length = cA.2
      rw [chainHGo_length, hFss₀Len ψ j cA hjA]
    have hrestRead : denoteMeta m.acval envC ψ (nP + 1 + cA.2) restA
        = some (AnnotTerm.mkAppN (.bvar cA.2) (D.resIdx ψ 0 j)) := by
      rw [denoteMeta_erasedEq hEqRest, hrestAbs]
      have hsp := denoteMetaSpine_holeAbs_free (m := m) (ψ := ψ) (lps := lps) (nP := nP)
        hTfresh (Nat.le_add_right nP cA.2)
        (fun e he => (hidxFree e he).1) (fun e he => (hidxFree e he).2) (hD.idxRead ψ)
      rw [Nat.add_sub_cancel_left, show nP + cA.2 + 1 = nP + 1 + cA.2 by omega] at hsp
      have hfvar : denoteMeta m.acval envC ψ (nP + 1 + cA.2) (.fvar nP (.sort .zero))
          = some (.bvar cA.2) := by
        rw [denoteMeta_fvar]
        congr 2; omega
      rw [denoteMeta_mkAppN hsp hfvar]
      show some (AnnotTerm.mkAppN (.bvar cA.2) ((esF j ψ).map (·.liftN 1 cA.2)))
        = some (AnnotTerm.mkAppN (.bvar cA.2) (((Ess₀ ψ).getD j []).map (·.liftN 1 ((Fss₀ ψ).getD j []).length)))
      rw [hEss₀D ψ j cA hjA, hFss₀Len ψ j cA hjA]
    obtain ⟨ab, habRead, habMap⟩ := denoteMeta_of_openPis cA.2
      (ds := (D.fields ψ 0 j).map fun t => (0, 0, t))
      (by simpa [ctx] using hopA) (by simp [hlenF])
      (fun i xA hxA => by
        have hi : i < (D.fields ψ 0 j).length := by
          rw [hlenF, ← hlenXsA]; exact (List.getElem?_eq_some_iff.mp hxA).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi]
        have hf := (hfieldFacts i xA hxA).2 ψ
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hf
        exact hf)
      hrestRead
    have habMap' : ab.map (·.2.2) = D.fields ψ 0 j := by
      rw [habMap, List.map_map]
      exact List.map_id'' (fun _ => rfl) _
    have habLen : ab.length = cA.2 := by
      have := congrArg List.length habMap'; simpa [hlenF] using this
    obtain ⟨bs, hsyn⟩ := hstripT
    obtain ⟨ty, hty, -, hreadTy⟩ := formerHoleTy_read m.acval_closed (ψ := ψ) hTf
      (stripPis_isSome_of_le (Nat.le_add_right nP nIdx) (by rw [hsyn]; rfl))
      (by rw [hFD.len ψ]; omega) (hFD.read ψ)
    refine ⟨hlenP, hlenF, ab, [mkPisAV ((ppsAll ψ).drop nP) (.sort (resSort.eval ψ))],
      by simpa [D, nativeLfpDatum] using habRead, habLen, rfl, fun mm hmm => ?_, ?_⟩
    · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      refine ⟨cvTa, caps, ty, hfT, hty, ?_⟩
      have hr0 := hreadTy nP (Nat.le_refl nP)
      rw [Nat.sub_self, AnnotTerm.liftN_zero] at hr0
      exact hr0
    · rw [habMap']
      exact FieldsEqOn.refl _ _

/-- `LfpStored` for `nativeLfpDatum`. -/
theorem nativeLfp_stored {envC : Env md}
    {T : Key md} {nP nIdx : Nat} {resSort : Level} {cvTa : ConstantVal md} {caps : IndCaps md}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (hfT : envC.find? T = some (.indInfo cvTa caps))
    (hfC : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      envC.find? cA.1.name = some (.ctorInfo cA.1 nP cA.2)) :
    LfpStored envC
      (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀) := by
  refine ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩
  · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cvTa, caps, hfT⟩
  · obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨cA.1, nP, cA.2, ?_⟩
    show envC.find? (ctorsA.getD j default).1.name = _
    rw [List.getD_eq_getElem?_getD, hjA]
    exact hfC j cA hjA

/-- `LfpReads` for `nativeLfpDatum` (telescope former). -/
theorem nativeLfp_reads {envC : Env md} {m : EnvModel V envC}
    {T : Key md} {nP nIdx : Nat} {resSort : Level} {cvTa : ConstantVal md} {caps : IndCaps md}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (hfT : envC.find? T = some (.indInfo cvTa caps))
    (hFD : FormerData m cvTa (nP + nIdx) resSort ppsAll) :
    LfpReads m.acval envC
      (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀) := by
  intro mm hmm
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  refine ⟨cvTa, caps, hfT, fun ψ => ⟨ppsAll ψ, hFD.read ψ, ?_, fun d hd => hFD.bits ψ d hd⟩⟩
  show (ppsAll ψ).map (·.2.2) = ((ppsAll ψ).take nP).map (·.2.2) ++ ((ppsAll ψ).drop nP).map (·.2.2)
  rw [← List.map_append, List.take_append_drop]

/-- `LfpOwn` for `nativeLfpDatum` when the stored former has populated `ctors` and `nparams`. -/
theorem nativeLfp_own {envC : Env md}
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {cvTa : ConstantVal md} {caps : IndCaps md}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ctorsA : List (ConstantVal md × Nat)}
    {ksF : Nat → List RecFieldKind}
    {Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm))}
    {Fss₀ Ess₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    (hfT : envC.find? T = some (.indInfo cvTa caps))
    (hnd : cvTa.levelParams.Nodup)
    (hctorsCap : caps.ctors = ctorsA.map (·.1.name))
    (hnparamsCap : caps.nparams = nP)
    (hlenPps : ∀ ψ, (ppsAll ψ).length = nP + nIdx)
    (hcf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      envC.find? cA.1.name = some (.ctorInfo cA.1 nP cA.2) ∧
      cA.1.levelParams = lps ∧
      ∃ cbs es, cA.1.type.stripPis (nP + cA.2)
        = some (cbs, Expr.mkAppN (.const T (lps.map .param)) (Ix.Kernel.structPsAt cA.2 nP ++ es)) ∧
        es.length = nIdx) :
    LfpOwn envC
      (nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀) := by
  let D := nativeLfpDatum (V := V) T nP nIdx resSort ppsAll uAV ctorsA ksF Tlss₀ Eiss₀ Fss₀ Ess₀
  have hcs : caps.ctors.filterMap (ctorLook envC.find? T)
      = ctorsA.map fun cA => (cA.1, nP, cA.2) := by
    rw [hctorsCap]
    have hgo : ∀ (k : Nat),
        ((ctorsA.drop k).map (·.1.name)).filterMap (ctorLook envC.find? T)
          = (ctorsA.drop k).map fun cA => (cA.1, nP, cA.2) := by
      intro k
      suffices ∀ m, ctorsA.length - k = m →
          ((ctorsA.drop k).map (·.1.name)).filterMap (ctorLook envC.find? T)
            = (ctorsA.drop k).map fun cA => (cA.1, nP, cA.2) from this _ rfl
      intro m
      induction m generalizing k with
      | zero =>
        intro hm
        have hd : ctorsA.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hd]; rfl
      | succ m ih =>
        intro hm
        have hk : k < ctorsA.length := by omega
        obtain ⟨cA, hkA⟩ : ∃ cA, ctorsA[k]? = some cA := ⟨_, List.getElem?_eq_getElem hk⟩
        have hdrop : ctorsA.drop k = cA :: ctorsA.drop (k + 1) := by
          rw [List.drop_eq_getElem_cons hk]
          have : ctorsA[k] = cA := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hkA)
          rw [this]
        obtain ⟨hfc, _, cbs, es, hstrip, _⟩ := hcf k cA hkA
        have hlook : ctorLook envC.find? T cA.1.name = some (cA.1, nP, cA.2) := by
          unfold ctorLook
          rw [hfc]
          exact ctorEntry_self rfl hstrip (by rw [Expr.getAppFn_mkAppN]; rfl)
        rw [hdrop, List.map_cons, List.filterMap_cons, hlook, List.map_cons, ih (k + 1) (by omega)]
    simpa using hgo 0
  have hpick : nestPick caps (ctorsA.map fun cA => (cA.1, nP, cA.2))
      = some (nP, ctorsA) := by
    cases hct : ctorsA with
    | nil => simp [nestPick, hnparamsCap]
    | cons cA rest =>
      simp only [nestPick, List.map_cons, List.map_map]
      have hmap : List.map ((fun c : ConstantVal md × Nat × Nat => (c.1, c.2.2)) ∘
            fun cA : ConstantVal md × Nat => (cA.1, nP, cA.2)) rest = rest := by
        exact List.map_id'' (fun x => rfl) rest
      rw [hmap]
  refine lfpOwn_one (T := T) (cv := cvTa) (caps := caps)
    (cs := ctorsA.map fun cA => (cA.1, nP, cA.2))
    rfl rfl hfT hcs ?_ ?_ hnd ?_
  · refine ⟨nP, ctorsA, hpick, rfl, fun j hj => ?_⟩
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    have hcA : ctorsA[j] = cA := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hjA)
    show envC.find? (ctorsA.getD j default).1.name = some (.ctorInfo ctorsA[j].1 nP ctorsA[j].2)
    rw [List.getD_eq_getElem?_getD, hjA, hcA]
    exact (hcf j cA hjA).1
  · intro nP' hL
    rw [hpick] at hL
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hL)
    refine ⟨hnd, fun ψ => ?_⟩
    simp only [nativeLfpDatum, List.length_map, List.length_take, hlenPps ψ]
    omega
  · intro nP' L hL j hj
    rw [hpick] at hL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    have hcA : ctorsA[j] = cA := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hjA)
    obtain ⟨-, hlpsC, cbs, es, hstrip, hlenEs⟩ := hcf j cA hjA
    refine ⟨cbs, Ix.Kernel.structPsAt cA.2 nP ++ es, ?_, fun ψ => ?_⟩
    · rw [hcA, hlpsC]; exact hstrip
    · simp only [nativeLfpDatum, List.length_append, Ix.Kernel.structPsAt, List.length_map,
        List.length_range, hlenEs, List.length_drop, hlenPps ψ]
      omega

end Ix.Kernel.Model
