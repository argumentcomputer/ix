import IxCC.Ground.EnvWFB
import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.CheckerF

/-! # `envWFB` is sound for `Ix.Kernel.EnvWF`

Each conjunct of `constWFB` is the corresponding clause of `ConstWF`; constant references are
read through `constsResolveF_eq` (the index agrees with `Env.find?`). -/

namespace IxCC.Grounding

open Ix.Kernel

theorem termWFB_sound {env : KEnv} {lps : List LevelParam} {k : Nat} {e : KExpr}
    (h : termWFB (mkFEnv env) lps k e = true) :
    e.hasFvar = false ∧ e.allLevelParamsDefined lps = true ∧ e.constsResolve env = true ∧
      e.looseBVarsBounded k = true := by
  simp only [termWFB, Bool.and_eq_true, Bool.not_eq_true', constsResolveF_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem nestedMajorB_sound {ty : KExpr} {mI rP : Nat} {lvls : List Level} {pins : List KExpr}
    (h : nestedMajorB ty mI rP lvls pins = true) :
    ∃ pre dom body bm D,
      ty.stripPis mI = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
          (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i)) := by
  unfold nestedMajorB at h
  split at h
  · rename_i pre dom body bm hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, ha⟩ := h
    split at hf
    · rename_i D ls hfn
      simp only [decide_eq_true_eq] at hf
      exact ⟨pre, dom, body, bm, D, hs, hf ▸ hfn, ha⟩
    · exact absurd hf (by simp)
  · exact absurd h (by simp)

theorem constWFB_sound {env : KEnv} {c : ConstantInfo .anon}
    (h : constWFB (mkFEnv env) c = true) : ConstWF env c := by
  simp only [constWFB, Bool.and_eq_true] at h
  obtain ⟨hty, hb⟩ := h
  obtain ⟨t1, t2, t3, t4⟩ := termWFB_sound hty
  refine ⟨t1, t2, t3, t4, ?_, ?_, ?_, ?_⟩
  · intro cv value hint hc
    subst hc
    exact termWFB_sound (by simpa [constBodyWFB] using hb)
  · intro cv mI rP rules hc r hr
    subst hc
    have hr' : ruleWFB (mkFEnv env) cv mI rP r = true := by
      simp only [constBodyWFB, List.all_eq_true] at hb
      exact hb r hr
    simp only [ruleWFB, Bool.and_eq_true] at hr'
    obtain ⟨hrhs, hfire⟩ := hr'
    obtain ⟨r1, r2, r3, r4⟩ := termWFB_sound hrhs
    refine ⟨r1, r2, r3, r4, fun lvls pins hn => ?_⟩
    rw [hn] at hfire
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfire
    obtain ⟨⟨⟨hle, hl⟩, hp⟩, hm⟩ := hfire
    exact ⟨hle, hl, fun pin hpin => termWFB_sound (hp pin hpin), nestedMajorB_sound hm⟩
  · intro tbl hc
    subst hc
    simp only [constBodyWFB, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at hb
    obtain ⟨hsz, hall⟩ := hb
    refine ⟨hsz, fun i b hib => ?_⟩
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hib
    exact termWFB_sound (hall i hi)
  · intro cv caps hc
    subst hc
    simp only [constBodyWFB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨hu, he⟩ := hb
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rcases hu with hu | hu
      · rw [h1] at hu; cases hu
      · exact hu
    · rcases he with he | he
      · rw [h1] at he; cases he
      · exact he

theorem envWFB_sound {env : KEnv} (h : envWFB env = true) : EnvWF env := by
  simp only [envWFB, List.all_eq_true] at h
  exact fun c hc => constWFB_sound (h c hc)

end IxCC.Grounding
