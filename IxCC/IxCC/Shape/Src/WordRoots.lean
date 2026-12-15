import IxCC.Shape.Src.WordArgs
import IxCC.Shape.Src.CheckT

/-! # Root checks at word parameters

`rcDataRootOk` with the root's instance at `arrows (paramShapes ts) ρ` in place of
`arrows (List.replicate n .nat) ρ`: a parameter of kind `none` is `Nat`, one of kind `some w` is a
word of width `w`, and the certificate must have the tower entry of every listed width (what
`valsOk_argValsW` needs). The view parts are the `Nat`-root ones: `Lang.obs` of
`CheckedProgramW` is `CheckedProgram`'s. The source the conclusions are about is the front's
source on `argValsW` arguments (`rcSourceW`), at numbers that fit their widths (`ArgsFitW`). -/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang Obs)
open IxCC.Lam.Erase.Proof (CheckedProgram CheckedProgramW argValW argValsW ArgsFitW)
open IxCC.Progress
open IxCC.Shape (Shape arrows)

/-- The front's source with every root's parameters at the kinds `ts`, read through the front's
view. -/
def rcSourceW (f : Recheck.RcReplay.Front) (ts : List (Option Width)) :
    Sem.Viewed CheckedProgramW :=
  ⟨⟨f.src, f.checked, fun _ => ts⟩, f.view⟩

/-- Every width among the kinds has the certificate's tower entry. -/
def wordsOkB (sc : Cert) (ts : List (Option Width)) : Bool :=
  ts.all fun t => t.all fun w => (sc.sig.words w).isSome

theorem wordsOkB_spec {sc : Cert} {ts : List (Option Width)} (h : wordsOkB sc ts = true) :
    ∀ w, some w ∈ ts → (sc.sig.words w).isSome := by
  intro w hw
  have := List.all_eq_true.1 h _ hw
  simpa using this

/-- **A `Nat`-result root at word-or-`Nat` parameters**: `natRootOk` at `paramShapes ts`. -/
def natRootOkW (src : Src.Program) (sc : Cert) (r : Nat) (ts : List (Option Width)) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Levels), arrows (paramShapes ts) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src c = some .nat)
  | none => false

/-- **An enumeration root at word-or-`Nat` parameters**: `rcEnumRootOk` at `paramShapes ts`. -/
def rcEnumRootOkW (f : Recheck.RcReplay.Front) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  match f.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (paramShapes ts) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- **A tree root at word-or-`Nat` parameters**: `treeRootOkOn` at `paramShapes ts`. -/
def treeRootOkOnW (src : Src.Program) (checked : Src.Relevance.Checked) (T : List Lam.CtorInfo)
    (tys : Nat → Option (Rt.Sig × Rt.FoTy)) (sc : Cert) (m : List (Nat × Nat)) (r : Nat)
    (ts : List (Option Width)) : Bool :=
  match src.roots[r]?, tys r with
  | some (_, c), some (G, ty) =>
    sc.insts.any fun e =>
      decide (e.1 = c) && decide (e.2.1 = ([] : Levels)) &&
      decide (e.2.2 = arrows (paramShapes ts) (resAfter ts.length e.2.2)) &&
      readsOk src (IxCC.Lam.Erase.Input.ofProgram src checked) sc.datas m
        (resAfter ts.length e.2.2) ty &&
      mapReads src (IxCC.Lam.Erase.Input.ofProgram src checked) T G sc.datas m
  | _, _ => false

/-- **A root of the plain-RC shape checkers at word-or-`Nat` parameters**: every listed width
has its tower entry, and root `r` is a `Nat`, enumeration or tree root at `paramShapes ts`. -/
def rcDataRootOkW (f : Recheck.RcReplay.Front) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  wordsOkB sc ts &&
    (natRootOkW f.src sc r ts || rcEnumRootOkW f sc r ts ||
      treeRootOkOnW f.src f.checked f.anf.ctors f.tys sc
        (treeMapOn f.src f.checked f.anf.ctors f.tys sc r ts.length) r ts)

/-- The instance and view facts a root check gives, for any judgment `J` on values. -/
private theorem rootW_parts {f : Recheck.RcReplay.Front} {sc : Cert} {r : Nat}
    {ts : List (Option Width)} {J : Value → Shape → Prop}
    (hnat : ∀ {v}, J v .nat → ValOk f.src sc.sig v .nat)
    (henum : ∀ {B cs}, sc.sig.enums B = some cs →
      (∀ c, c ∈ cs → (IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c = 0 ∧
        f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c [] [] []) :
            Lang.Val CheckedProgram)) ≠ none) →
      ∀ v, J v (.enum B) → f.view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none)
    (htree : ∀ {G ty m ρ}, f.tys r = some (G, ty) →
      mapReads f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) f.anf.ctors G sc.datas m =
        true →
      readsOk f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) sc.datas m ρ ty = true →
      ∀ v, J v ρ → f.view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none)
    (hn : (natRootOkW f.src sc r ts || rcEnumRootOkW f sc r ts ||
      treeRootOkOnW f.src f.checked f.anf.ctors f.tys sc
        (treeMapOn f.src f.checked f.anf.ctors f.tys sc r ts.length) r ts) = true) :
    ∃ addr c ρ, f.src.roots[r]? = some (addr, c) ∧
      sc.sig.inst c [] (arrows (paramShapes ts) ρ) ∧
      ∀ v, J v ρ → f.view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  simp only [Bool.or_eq_true] at hn
  rcases hn with (hn | hn) | hn
  · unfold natRootOkW at hn
    cases hroot : f.src.roots[r]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact ⟨addr, c, .nat, rfl, hn.1, fun v hv =>
        rc_view_nat_ok (rc_tys_nat_of_resultTy hroot hn.2) v (hnat hv)⟩
  · unfold rcEnumRootOkW at hn
    cases hroot : f.src.roots[r]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot] at hn
      obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hB, hc⟩, hall⟩ := he
      refine ⟨addr, c, .enum B, rfl, hc, henum hB fun c' hc' => ?_⟩
      have hc2 := List.all_eq_true.1 hall c' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine ⟨hc2.1, fun hnone => ?_⟩
      have h2 := hc2.2
      rw [hnone] at h2
      exact Bool.noConfusion h2
  · unfold treeRootOkOnW at hn
    cases hroot : f.src.roots[r]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      cases hty : f.tys r with
      | none => simp [hroot, hty] at hn
      | some gt =>
        obtain ⟨G, ty⟩ := gt
        simp only [hroot, hty] at hn
        obtain ⟨⟨c', ls', σ⟩, hmem, he⟩ := List.any_eq_true.1 hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hc, hls⟩, hσ⟩, hread⟩, hmap⟩ := he
        subst hc
        subst hls
        refine ⟨addr, c', resAfter ts.length σ, rfl, ?_, htree hty hmap hread⟩
        show (c', ([] : Levels), _) ∈ sc.insts
        rw [← hσ]
        exact hmem

/-- **Functional progress at a root of the plain-RC shape checkers, word parameters**: from
`certOk` and `rcDataRootOkW`, the front's source on `argValsW` arguments goes wrong at no clock,
on numbers of the parameters' count that fit their widths. -/
theorem rc_neverWrong_of_dataRootW {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOk f.src sc = true) {r : Nat} {ts : List (Option Width)} (ns : List Nat)
    (hlen : ns.length = ts.length) (hfit : ArgsFitW ts ns)
    (hn : rcDataRootOkW f sc r ts = true) (k : Nat) :
    ¬ (Lang.run (rcSourceW f ts) (r, ns) k).GoesWrong := by
  unfold rcDataRootOkW at hn
  rw [Bool.and_eq_true] at hn
  obtain ⟨hw, hn⟩ := hn
  obtain ⟨addr, c, ρ, hroot, hc, hview⟩ := rootW_parts (J := ValOk f.src sc.sig) id
    (fun hB hcs v hv => view_enum_ok_any hB hcs v hv)
    (fun hty hmap hread v hv => rc_view_tree_ok hty hmap hread v hv) hn
  exact neverWrongW_of_shape_view (params := fun _ => ts) (view := f.view) (sigOk_of_cert h) hroot
    ns hlen (wordsOkB_spec hw) hfit hc hview k

/-- The arguments `argValsW` builds have the parameter shapes, under the trap-allowing
judgment. -/
theorem valsOkT_argValsW {p : Program} {sig : Sig} (hsig : SigOkT p sig) :
    ∀ (ts : List (Option Width)) (ms : List Nat), ms.length = ts.length →
      (∀ w, some w ∈ ts → (sig.words w).isSome) → ArgsFitW ts ms →
      ValsOkT p sig (argValsW p ts ms) (paramShapes ts)
  | [], [], _, _, _ => .nil
  | t :: ts, m :: ms, hl, hw, hr => by
    have hl' : ms.length = ts.length := by simpa using hl
    have hw' : ∀ w, some w ∈ ts → (sig.words w).isSome :=
      fun w h => hw w (List.mem_cons_of_mem _ h)
    cases t with
    | none =>
      exact .cons .lit (valsOkT_argValsW hsig ts ms hl' hw' hr)
    | some w =>
      obtain ⟨hm, hr'⟩ := hr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hw w (List.mem_cons_self ..))
      obtain ⟨v, hv, has, hok⟩ := hsig.words w d hd m hm
      have e : argValW p (some w) m = v := by simp only [argValW, hv]
      refine .cons ?_ (valsOkT_argValsW hsig ts ms hl' hw' hr')
      show ValOkT p sig (argValW p (some w) m) (.word w)
      rw [e]
      exact .word has hd hok

/-- **Never stuck at a root with word parameters**, trap-allowing: `neverWrongW_of_shape_view`
under `SigOkT`. -/
theorem neverStuckW_of_shape_viewT {src : Program} {ch : Src.Relevance.Checked} {sig : Sig}
    {params : Nat → List (Option Width)} {view : Nat → Option Sem.Obs → Option (Option Sem.Obs)}
    (hsig : SigOkT src sig) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat) (hlen : ns.length = (params r).length)
    (hw : ∀ w, some w ∈ params r → (sig.words w).isSome) (hfit : ArgsFitW (params r) ns)
    {ρ : Shape} (hc : sig.inst c [] (arrows (paramShapes (params r)) ρ))
    (hview : ∀ v, ValOkT src sig v ρ → view r (Lang.obs (S := CheckedProgramW)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgramW)) ≠ none) (k : Nat) :
    Lang.run (⟨⟨src, ch, params⟩, view⟩ : Sem.Viewed CheckedProgramW) (r, ns) k ≠ .stuck := by
  have e : Lang.run (⟨src, ch, params⟩ : CheckedProgramW) (r, ns) k =
      (Src.run src k c (argValsW src (params r) ns)).map
        fun v => (IxCC.Lam.Erase.Input.ofProgram src ch, v) := by
    show IxCC.Lam.Erase.Proof.srcRunW _ _ _ = _
    unfold IxCC.Lam.Erase.Proof.srcRunW
    simp only [hroot]
  intro hs
  change (Lang.run (⟨src, ch, params⟩ : CheckedProgramW) (r, ns) k).bind
    (fun v => Sem.viewResult view r (Lang.obs v)) = .stuck at hs
  rw [e] at hs
  rcases run_okT_vals hsig _ _ (valsOkT_argValsW hsig _ ns hlen hw hfit) hc k with
    hr | hr | ⟨v, hr, hv⟩
  · rw [hr] at hs; cases hs
  · rw [hr] at hs; cases hs
  · rw [hr] at hs
    exact hview v hv (Sem.viewResult_eq_stuck.1 hs)

/-- **Never stuck at a root of the plain-RC shape checkers, word parameters**, trap-allowing:
from `certOkT` and `rcDataRootOkW`. -/
theorem rc_neverStuck_of_dataRootTW {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOkT f.src sc = true) {r : Nat} {ts : List (Option Width)} (ns : List Nat)
    (hlen : ns.length = ts.length) (hfit : ArgsFitW ts ns)
    (hn : rcDataRootOkW f sc r ts = true) (k : Nat) :
    Lang.run (rcSourceW f ts) (r, ns) k ≠ .stuck := by
  unfold rcDataRootOkW at hn
  rw [Bool.and_eq_true] at hn
  obtain ⟨hw, hn⟩ := hn
  obtain ⟨addr, c, ρ, hroot, hc, hview⟩ := rootW_parts (J := ValOkT f.src sc.sig)
    (fun hv => by obtain ⟨n, rfl⟩ := hv.nat_inv; exact .lit)
    (fun hB hcs v hv => view_enum_okT hB hcs v hv)
    (fun hty hmap hread v hv => rc_view_tree_okT hty hmap hread v hv) hn
  exact neverStuckW_of_shape_viewT (params := fun _ => ts) (view := f.view) (sigOkT_of_certT h)
    hroot ns hlen (wordsOkB_spec hw) hfit hc hview k

end IxCC.SrcShape
