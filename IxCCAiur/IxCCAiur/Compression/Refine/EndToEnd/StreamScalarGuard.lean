import IxCCAiur.ScalarGuard
import IxCCAiur.Compression.Refine.EndToEnd.StreamUtf8Caller

/-! Each successful scalar test in the linked FIR carries its branch condition
to subsequent encoder calls, even across arbitrary results of recursive calls. -/

set_option autoImplicit false
namespace IxCC.AiurBackend.ScalarGuard

open IxCC.Fir (Var Val FunId CtorInfo Program Env Code Arg Rhs Alt evalRhs evalArgs)
open IxCC.Key (CtorKey)
open CertifiedBindings23Concrete

variable {P : Program} {cFalse cTrue : CtorInfo} {ρ : Env} {s : Fact}

private def range (high : Bool) (cp : Nat) : Prop :=
  if high then Nat.ble 57344 cp = true else Ix.Kernel.isValidCharScalarFO cp = true

private def asserts (ρ : Env) (x : Var) (high : Bool) : Prop :=
  ∃ cp, ρ.get? x = some (.lit (.nat cp)) ∧ range high cp

private def Holds (P : Program) (trueKey : CtorKey) (ρ : Env) : Fact → Prop
  | .clear => True
  | .high x => asserts ρ x true
  | .valid x => asserts ρ x false
  | .pending x p high =>
    ∀ v fs, ρ.get? p = some v → v.asCtor P.known = some (trueKey, fs) → asserts ρ x high

private theorem keep {y : Var} {v : Val} {trueKey : CtorKey} (hs : Holds P trueKey ρ s) :
    Holds P trueKey (ρ.insert y v) (preserve s y) := by
  cases s with
  | valid x =>
    obtain ⟨n,hn,hr⟩ := hs
    simp only [preserve]
    split
    · exact trivial
    · next h => exact ⟨n, (IxCC.Src.NatMap.get?_insert_ne _ _ h).trans hn, hr⟩
  | _ => exact trivial

private theorem boolReached (hp : FirBoolPins P cFalse cTrue) {b : Bool}
    {fs : List Val} (h : (firBoolVal cFalse cTrue b).asCtor P.known = some (cTrue.key, fs)) :
    b = true := by
  cases b <;> simp [IxCC.Fir.Val.asCtor, firBoolVal, hp.keyNe] at h ⊢

private theorem primLeft {x : Var} {v : Val} {op : IxCC.Lam.Prim} {n : Nat}
    (scalar : op.isArr = false)
    (ev : evalRhs P ρ (.prim op [.var x, .lit (.nat n)]) = .ok v) :
    ∃ cp, ρ.get? x = some (.lit (.nat cp)) := by
  simp only [evalRhs, evalArgs, Arg.eval] at ev
  cases hx : ρ.get? x with
  | none => simp [hx] at ev
  | some w =>
    cases w with
    | lit l =>
      cases l with
      | nat n => exact ⟨n, rfl⟩
      | str => simp [hx, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult_of_not_arr scalar] at ev
    | _ => simp [hx, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult_of_not_arr scalar] at ev

private theorem primRight {x : Var} {v : Val} {n : Nat}
    (ev : evalRhs P ρ (.prim .natBle [.lit (.nat n), .var x]) = .ok v) :
    ∃ cp, ρ.get? x = some (.lit (.nat cp)) := by
  simp only [evalRhs, evalArgs, Arg.eval] at ev
  cases hx : ρ.get? x with
  | none => simp [hx] at ev
  | some w =>
    cases w with
    | lit l =>
      cases l with
      | nat n => exact ⟨n, rfl⟩
      | str => simp [hx, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at ev
    | _ => simp [hx, IxCC.Fir.primResult, IxCC.Fir.natArgs, IxCC.Fir.arrResult] at ev

private theorem step (hp : FirBoolPins P cFalse cTrue) (hs : Holds P cTrue.key ρ s)
    {y : Var} {rhs : Rhs} {v : Val} (ev : evalRhs P ρ rhs = .ok v) :
    Holds P cTrue.key (ρ.insert y v) (update s y rhs) := by
  unfold update
  split
  · next x n =>
    split
    · next h =>
      obtain ⟨cp, he⟩ := primLeft rfl ev
      have eq := (evalRhs_natBlt hp (a := .var x) (b := .lit (.nat n)) he rfl).symm.trans ev
      intro w fs hw hcase
      rw [IxCC.Src.NatMap.get?_insert_self, ← IxCC.Sem.Result.ok.inj eq] at hw
      cases Option.some.inj hw
      have hb := boolReached hp hcase
      refine ⟨cp, (IxCC.Src.NatMap.get?_insert_ne _ _ h.1).trans he, ?_⟩
      simp only [range, Bool.false_eq_true, ↓reduceIte, Ix.Kernel.isValidCharScalarFO]
      rcases h.2 with rfl | ⟨rfl,rfl⟩
      · rw [Bool.or_eq_true]; exact .inl hb
      · obtain ⟨cp', he', hhi⟩ := hs
        cases Option.some.inj (he'.symm.trans he)
        simp only [Bool.or_eq_true, Bool.and_eq_true]; exact .inr ⟨hhi, hb⟩
    · exact trivial
  · next n x =>
    split
    · next h =>
      obtain ⟨hne, rfl⟩ := h
      obtain ⟨cp, he⟩ := primRight ev
      have eq := (evalRhs_natBle hp (a := .lit (.nat 57344)) (b := .var x) rfl he).symm.trans ev
      intro w fs hw hcase
      rw [IxCC.Src.NatMap.get?_insert_self, ← IxCC.Sem.Result.ok.inj eq] at hw
      cases Option.some.inj hw
      exact ⟨cp, (IxCC.Src.NatMap.get?_insert_ne _ _ hne).trans he, boolReached hp hcase⟩
    · exact trivial
  · next x n =>
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨cp, he, hc⟩ := hs
      have eq := (evalRhs_natMod (a := .var x) (b := .lit (.nat 4294967296)) he rfl).symm.trans ev
      have hmod : cp % 4294967296 = cp := Ix.Kernel.uint32_ofNat_toNat_of_valid hc
      rw [hmod] at eq
      exact ⟨cp, by rw [IxCC.Src.NatMap.get?_insert_self, ← IxCC.Sem.Result.ok.inj eq], hc⟩
    · exact trivial
  · exact keep hs

private theorem branch {y : Var} {v : Val} {key trueKey : CtorKey} {fs : List Val}
    (hs : Holds P trueKey ρ s) (hv : ρ.get? y = some v) (hc : v.asCtor P.known = some (key, fs)) :
    Holds P trueKey ρ (enter s y key trueKey) := by
  cases s with
  | pending x p high =>
    simp only [enter]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      cases high <;> exact hs v fs hv hc
    · exact trivial
  | _ => exact hs

/-- The encoder's true precondition at actual FIR applications. -/
def Allowed (encoder : FunId) (g : FunId) (vs : List Val) : Prop :=
  g = encoder → ∃ cp tail, vs = [.lit (.nat cp), tail] ∧ Ix.Kernel.isValidCharScalarFO cp = true

private theorem args {encoder g : FunId} {as : List Arg} {vs : List Val} {trueKey : CtorKey}
    (hs : Holds P trueKey ρ s) (chk : callOk encoder s g as = true) (ev : evalArgs ρ as = some vs) :
    Allowed encoder g vs := by
  intro eq
  subst g
  simp only [callOk, ↓reduceIte] at chk
  split at chk
  · next x a =>
    cases of_decide_eq_true chk
    obtain ⟨cp, he, hc⟩ := hs
    have hv : Arg.eval ρ (.var x) = some (.lit (.nat cp)) := he
    simp only [evalArgs, hv] at ev
    cases ha : a.eval ρ with
    | none => simp [ha] at ev
    | some w =>
      simp only [ha, Option.some.injEq] at ev
      exact ⟨cp, w, ev.symm, hc⟩
  · contradiction

private def Safe (P : Program) (encoder : FunId) (trueKey : CtorKey) (ρ : Env) (c : Code) : Prop :=
  ∃ s n, Holds P trueKey ρ s ∧ check encoder trueKey n s c = true

/-- Turn the executable scan into the induction invariant required by the
backward simulation. No assumption about the encoder's arguments is needed. -/
def guard {encoder : FunId} (hp : FirBoolPins P cFalse cTrue)
    (ok : checkProgram P encoder cTrue.key = true) : BigNatWholeProof.CallGuard P where
  allowed := Allowed encoder
  safe := Safe P encoder cTrue.key
  start := by
    intro f fd vs hf hsz _ _
    have hmem : (f,fd) ∈ P.funList :=
      List.mem_filterMap.mpr ⟨f, List.mem_range.mpr hsz, by simp [hf]⟩
    exact ⟨.clear, fd.body.size, trivial, List.all_eq_true.mp ok _ hmem⟩
  call := by
    rintro ρ x g as k vs ⟨s, _ | n, hs, chk⟩ ev
    · contradiction
    · simp only [check, Bool.and_eq_true] at chk
      exact args hs chk.1 ev
  afterCall := by
    rintro ρ x g as k ⟨s, _ | n, hs, chk⟩ v
    · contradiction
    · simp only [check, Bool.and_eq_true] at chk
      exact ⟨_, n, keep hs, chk.2⟩
  bind := by
    rintro ρ x rhs k v ⟨s, _ | n, hs, chk⟩ ev
    · contradiction
    · simp only [check, Bool.and_eq_true] at chk
      exact ⟨_, n, step hp hs ev, chk.2⟩
  join := by
    rintro ρ j ps recFlag body k ⟨s, _ | n, hs, chk⟩
    · contradiction
    · simp only [check, Bool.and_eq_true] at chk
      exact ⟨fun _ => ⟨.clear, n, trivial, chk.1⟩, ⟨s, n, hs, chk.2⟩⟩
  branch := by
    rintro ρ x alts d v key fs body ⟨s, _ | n, hs, chk⟩ hv hc hm
    · contradiction
    · simp only [check, Bool.and_eq_true] at chk
      exact ⟨_, n, branch hs hv hc, List.all_eq_true.mp chk.1 (.mk key body) hm⟩
  fallback := by
    rintro ρ x alts body ⟨s, _ | n, hs, chk⟩
    · contradiction
    · simp only [check, Bool.and_eq_true, Option.all_some] at chk
      exact ⟨s, n, hs, chk.2⟩
  tail := by
    rintro ρ g as vs ⟨s, _ | n, hs, chk⟩ ev
    · contradiction
    · exact args hs chk ev

/-- info: 'IxCC.AiurBackend.ScalarGuard.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guard

end IxCC.AiurBackend.ScalarGuard
