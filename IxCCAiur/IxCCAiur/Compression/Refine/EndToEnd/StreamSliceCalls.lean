import IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

/-! # Variable-length readers with separate recursive FIR helpers

The front end keeps recursive calls to the skip and take loops and a call to
the list reversal helper in the successful take branch. A failed read returns
the original input. In both cases the clock counts only the traversed prefix.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamSliceCalls

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open IxCC.Fir.Shape (ShapeCert)
open Lower (natLimit)
open CertifiedBindings23Concrete CertifiedBindingsCodecBytes CodecBytesBoundSound StreamElimStageB
open IxCC.Key (CtorKey)
open private IxCC.AiurBackend.StreamSlice.suffix IxCC.AiurBackend.StreamSlice.suffix_spec
  IxCC.AiurBackend.StreamSlice.caseNil IxCC.AiurBackend.StreamSlice.caseCons
  from IxCCAiur.Compression.Refine.EndToEnd.StreamSlice

def skipAuxCode (g : FunId) (z u : CtorKey) (cNil cCons cFalse cTrue cOut : CtorInfo) : Code :=
  .case 0
    [.mk z <| .bind 2 (.ctor cTrue []) <|
      .bind 3 (.ctor cOut [.var 2, .var 1]) (.ret (.var 3)),
     .mk u <| .bind 4 (.proj 0 u 0) <|
       .case 1
         [.mk cNil.key <| .bind 5 (.ctor cFalse []) <|
           .bind 6 (.ctor cNil []) <|
           .bind 7 (.ctor cOut [.var 5, .var 6]) (.ret (.var 7)),
          .mk cCons.key <| .bind 9 (.proj 1 cCons.key 1) <|
            .tcall g [.var 4, .var 9]] none] none

def skipCode (g : FunId) (cFalse cTrue cOut : CtorInfo) : Code :=
  .bind 2 (.call g [.var 0, .var 1]) <|
  .bind 3 (.proj 2 cOut.key 0) <|
  .case 3
    [.mk cFalse.key <| .bind 4 (.ctor cFalse []) <|
       .bind 5 (.ctor cOut [.var 4, .var 1]) (.ret (.var 5)),
     .mk cTrue.key (.ret (.var 2))] none

def SkipBody (P : Program) (cNil cCons cFalse cTrue cOut : CtorInfo) (body : Code) : Prop :=
  cNil.arity = 0 ∧ ∃ g fd r0 r1 z u,
    body = skipCode g cFalse cTrue cOut ∧
    P.known.natZero = some z ∧ P.known.natSucc = some u ∧ z ≠ u ∧
    P.fun? g = some fd ∧ fd.params = [(0, r0), (1, r1)] ∧
    fd.body = skipAuxCode g z u cNil cCons cFalse cTrue cOut

def reverseCode (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 0
    [.mk cNil.key (.ret (.var 1)),
     .mk cCons.key <| .bind 2 (.proj 0 cCons.key 0) <|
       .bind 3 (.proj 0 cCons.key 1) <|
       .bind 4 (.ctor cCons [.var 2, .var 1]) <|
       .tcall g [.var 3, .var 4]] none

def takeAuxCode (g rev : FunId) (z u : CtorKey) (cNil cCons cFalse cTrue cOut : CtorInfo) : Code :=
  .case 1
    [.mk z <| .bind 3 (.ctor cTrue []) <|
       .bind 4 (.ctor cNil []) <|
       .bind 5 (.call rev [.var 0, .var 4]) <|
       .bind 6 (.ctor cOut [.var 3, .var 5, .var 2]) (.ret (.var 6)),
     .mk u <| .bind 7 (.proj 1 u 0) <|
       .case 2
         [.mk cNil.key <| .bind 8 (.ctor cFalse []) <|
            .bind 9 (.ctor cNil []) <|
            .bind 10 (.ctor cNil []) <|
            .bind 11 (.ctor cOut [.var 8, .var 9, .var 10]) (.ret (.var 11)),
          .mk cCons.key <| .bind 12 (.proj 2 cCons.key 0) <|
            .bind 13 (.proj 2 cCons.key 1) <|
            .bind 14 (.ctor cCons [.var 12, .var 0]) <|
            .tcall g [.var 14, .var 7, .var 13]] none] none

def sliceCode (g : FunId) (cNil cFalse cTrue cOut : CtorInfo) : Code :=
  .bind 2 (.ctor cNil []) <|
  .bind 3 (.call g [.var 2, .var 0, .var 1]) <|
  .bind 4 (.proj 3 cOut.key 0) <|
  .case 4
    [.mk cFalse.key <| .bind 5 (.ctor cFalse []) <|
       .bind 6 (.ctor cNil []) <|
       .bind 7 (.ctor cOut [.var 5, .var 6, .var 1]) (.ret (.var 7)),
     .mk cTrue.key (.ret (.var 3))] none

def SliceBody (P : Program) (cNil cCons cFalse cTrue cOut : CtorInfo) (body : Code) : Prop :=
  ∃ g rev fd fr r0 r1 r2 r3 r4 z u,
    body = sliceCode g cNil cFalse cTrue cOut ∧
    P.known.natZero = some z ∧ P.known.natSucc = some u ∧ z ≠ u ∧
    P.fun? g = some fd ∧ fd.params = [(0, r0), (1, r1), (2, r2)] ∧
    fd.body = takeAuxCode g rev z u cNil cCons cFalse cTrue cOut ∧
    P.fun? rev = some fr ∧ fr.params = [(0, r3), (1, r4)] ∧ fr.body = reverseCode rev cNil cCons

private theorem zeroCase {P : Program} {k : Nat} {ρ : Env} {z u : CtorKey} {x : Nat} {a b : Code}
    (hz : P.known.natZero = some z) (hx : ρ.get? x = some (.lit (.nat 0))) :
    IxCC.Fir.eval P k ρ [] (.case x [.mk z a, .mk u b] none) =
      IxCC.Fir.eval P k ρ [] a := by
  rw [IxCC.Fir.eval]
  simp [hx, Val.asCtor, hz, IxCC.Fir.evalAlts]

private theorem succCase {P : Program} {k n : Nat} {ρ : Env} {z u : CtorKey} {x y : Nat} {a b : Code}
    (hu : P.known.natSucc = some u) (hzu : z ≠ u)
    (hx : ρ.get? x = some (.lit (.nat (n + 1)))) :
    IxCC.Fir.eval P k ρ [] (.case x [.mk z a, .mk u (.bind y (.proj x u 0) b)] none) =
      IxCC.Fir.eval P k (ρ.insert y (.lit (.nat n))) [] b := by
  rw [IxCC.Fir.eval]
  simp only [hx, Val.asCtor, hu, Option.map_some]
  rw [IxCC.Fir.evalAlts, ite_eq_right hzu, IxCC.Fir.evalAlts, ite_eq_left rfl, IxCC.Fir.eval]
  simp [IxCC.Fir.evalRhs, hx, Val.asCtor, hu, IxCC.Sem.Result.ofOption]
  intros; contradiction

private theorem skipAux {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {z u : CtorKey} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hOutAr : cOut.arity = 2)
    (hz : P.known.natZero = some z) (hu : P.known.natSucc = some u) (hzu : z ≠ u)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = skipAuxCode g z u cNil cCons cFalse cTrue cOut)
    (n : Nat) {ns : List Nat} {v : Val} (hv : FirNatListVal cNil.key cCons.key ns v) :
    IxCC.Fir.run P (min n ns.length + 1) g [.lit (.nat n), v] =
      .ok (if n ≤ ns.length then .ctor cOut [.ctor cTrue [], IxCC.AiurBackend.StreamSlice.suffix n v]
           else .ctor cOut [.ctor cFalse [], .ctor cNil []]) := by
  induction n generalizing ns v with
  | zero =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, skipAuxCode]
    rw [zeroCase hz (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
    rw [firEval_bind_ctor (vs := [.ctor cTrue [], v])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl), ite_eq_left (Nat.zero_le _)]
    rfl
  | succ n ih =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, skipAuxCode]
    rw [succCase hu hzu (n := n) (by simp [IxCC.Src.NatMap.get?_insert])]
    cases hv with
    | nil hk =>
      rw [IxCC.AiurBackend.StreamSlice.caseNil hk (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
      rw [firEval_bind_ctor (vs := [.ctor cFalse [], .ctor cNil []])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | @cons c hk b bs tl ht =>
      rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := tl)
        (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      rw [firEval_tcall (vs := [.lit (.nat n), tl])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
      simp only [List.length_cons, Nat.succ_le_succ_iff, Nat.succ_min_succ]
      exact ih ht

private theorem reverseAux {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = reverseCode g cNil cCons)
    (xs acc : List Nat) :
    IxCC.Fir.run P (xs.length + 1) g [firNatByteList cNil cCons xs, firNatByteList cNil cCons acc] =
      .ok (firNatByteList cNil cCons (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, reverseCode, firNatByteList]
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := cNil) rfl (by simp [IxCC.Src.NatMap.get?_insert])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  | cons x xs ih =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, reverseCode, firNatByteList]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hne (c := cCons) rfl
      (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
    rw [firEval_bind_proj2_0 (v0 := .lit (.nat x)) (v1 := firNatByteList cNil cCons xs)
      (ci := cCons) (by simp [IxCC.Src.NatMap.get?_insert]) rfl]
    rw [firEval_bind_proj2_1 (v0 := .lit (.nat x)) (v1 := firNatByteList cNil cCons xs)
      (ci := cCons) (by simp [IxCC.Src.NatMap.get?_insert]) rfl]
    rw [firEval_bind_ctor (vs := [.lit (.nat x), firNatByteList cNil cCons acc])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
    rw [firEval_tcall (vs := [firNatByteList cNil cCons xs, firNatByteList cNil cCons (x :: acc)])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList])]
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (x :: acc)

/-- Include the cost of reversing only on the success branch. -/
private def takeTicks (n len acc : Nat) : Nat :=
  min n len + (if n ≤ len then acc + n + 1 else 0)

private theorem takeAux {P : Program} {g rev : FunId} {fd fr : Fun}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {z u : CtorKey} {r0 r1 r2 r3 r4 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hz : P.known.natZero = some z) (hu : P.known.natSucc = some u) (hzu : z ≠ u)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1), (2, r2)])
    (hbody : fd.body = takeAuxCode g rev z u cNil cCons cFalse cTrue cOut)
    (hrev : P.fun? rev = some fr) (hrp : fr.params = [(0, r3), (1, r4)])
    (hrb : fr.body = reverseCode rev cNil cCons)
    (n : Nat) (acc : List Nat) {ns : List Nat} {v : Val} (hv : FirNatListVal cNil.key cCons.key ns v) :
    IxCC.Fir.run P (takeTicks n ns.length acc.length + 1) g
      [firNatByteList cNil cCons acc, .lit (.nat n), v] =
      .ok (if n ≤ ns.length then .ctor cOut [.ctor cTrue [],
           firNatByteList cNil cCons (acc.reverse ++ ns.take n), IxCC.AiurBackend.StreamSlice.suffix n v]
           else .ctor cOut [.ctor cFalse [], .ctor cNil [], .ctor cNil []]) := by
  induction n generalizing ns v acc with
  | zero =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, takeAuxCode]
    rw [zeroCase hz (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    have h := reverseAux hne hConsAr hrev hrp hrb acc []
    rw [List.append_nil] at h
    simp only [takeTicks, Nat.zero_min, Nat.zero_le, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      firNatByteList]) h]
    rw [firEval_bind_ctor (vs := [.ctor cTrue [], firNatByteList cNil cCons acc.reverse, v])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl), List.take_zero, List.append_nil]
    rfl
  | succ n ih =>
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, takeAuxCode]
    rw [succCase hu hzu (n := n) (by simp [IxCC.Src.NatMap.get?_insert])]
    cases hv with
    | nil hk =>
      rw [IxCC.AiurBackend.StreamSlice.caseNil hk (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
      rw [firEval_bind_ctor (vs := [.ctor cFalse [], .ctor cNil [], .ctor cNil []])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | @cons c hk b bs tl ht =>
      rw [IxCC.AiurBackend.StreamSlice.caseCons hne hk (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b)) (v1 := tl)
        (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := tl)
        (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      rw [firEval_bind_ctor (vs := [.lit (.nat b), firNatByteList cNil cCons acc])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
      rw [firEval_tcall (vs := [firNatByteList cNil cCons (b :: acc), .lit (.nat n), tl])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList])]
      have htime : takeTicks (n + 1) (b :: bs).length acc.length =
          takeTicks n bs.length (b :: acc).length + 1 := by
        simp only [takeTicks, List.length_cons, Nat.succ_min_succ]
        split_ifs <;> omega
      rw [htime]
      have hi := ih (b :: acc) ht
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.take_succ_cons,
        List.length_cons, Nat.succ_le_succ_iff] at hi ⊢
      exact hi


/-- The skip wrapper runs its tail-recursive helper and restores the original
input if the loop found a short buffer. -/
theorem skipBody {P : Program} {cert : ShapeCert} {g : FunId} {fd : Fun}
    {slope slack dOut idx dByte : Nat} {rOk : TypedRep.Rep} {entry : IxCC.Lam.CtorInfo}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 7 ≤ slope) (hSlack : 2 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : SkipBody P cNil cCons cFalse cTrue cOut fd.body)
    (L : SkipResLayout P cert dOut cOut idx entry rOk (.data dByte))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∃ vRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, vIn]) := by
  intro d' n vIn ns _ hval hmin
  obtain ⟨hNilAr, aux, fa, _, _, z, u, hbody, hz, hu, hzu, hf, hp', hb⟩ := hbody
  have ha := skipAux hp hne hNilAr hOutAr hz hu hzu hf hp' hb n hval
  have hk := Nat.add_le_add (hmin.trans (Nat.mul_le_mul_right _ (show 8 ≤ slope + 1 by omega))) hSlack
  split <;> rename_i hn
  · refine ⟨_, IxCC.AiurBackend.StreamSlice.suffix_spec hval n, _, hk, ?_⟩
    rw [ite_eq_left hn] at ha
    rw [hOkM true, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, skipCode]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) ha]
    rw [firEval_bind_proj2_0 (v0 := .ctor cTrue []) (v1 := IxCC.AiurBackend.StreamSlice.suffix n vIn)
      (ci := cOut) (by simp [IxCC.Src.NatMap.get?_insert]) rfl]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.keyNe (c := cTrue) (vs := []) rfl
      (by simp [IxCC.Src.NatMap.get?_insert])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
  · refine ⟨_, hk, ?_⟩
    rw [ite_eq_right hn] at ha
    rw [hOkM false, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, skipCode]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) ha]
    rw [firEval_bind_proj2_0 (v0 := .ctor cFalse []) (v1 := .ctor cNil [])
      (ci := cOut) (by simp [IxCC.Src.NatMap.get?_insert]) rfl]
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := cFalse) rfl (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cFalse [], vIn])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

/-- The slice wrapper starts with an empty accumulator. Successful reads cost
two passes over the prefix plus the three function entries. -/
theorem sliceBody {P : Program} {cert : ShapeCert} {g : FunId} {fd : Fun}
    {slope slack dOut idx dByte : Nat} {rOk : TypedRep.Rep} {entry : IxCC.Lam.CtorInfo}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 15 ≤ slope) (hSlack : 3 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : SliceBody P cNil cCons cFalse cTrue cOut fd.body)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk (.data dByte) (.data dByte))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue false) :
    ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∃ vSl vRest,
          FirNatListVal cNil.key cCons.key (ns.take n) vSl ∧
          FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vSl, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, .ctor cNil [], vIn]) := by
  intro d' n vIn ns _ hval hmin
  obtain ⟨aux, rev, fa, fr, _, _, _, _, _, z, u, hbody, hz, hu, hzu, hf, hp', hb,
    hr, hrp, hrb⟩ := hbody
  have ha := takeAux hp hne hNilAr hConsAr hOutAr hz hu hzu hf hp' hb hr hrp hrb n [] hval
  simp only [List.length_nil, List.reverse_nil, List.nil_append] at ha
  have hk : takeTicks n ns.length 0 + 2 ≤ (slope + 1) * (d' + 1) + slack := by
    have hmul := Nat.mul_le_mul_right (d' + 1) (show 16 ≤ slope + 1 by omega)
    unfold takeTicks
    split <;> rename_i hn
    · rw [Nat.min_eq_left hn] at hmin ⊢
      omega
    · omega
  split <;> rename_i hn
  · refine ⟨_, _, firNatByteList_firNatListVal _ _ _, IxCC.AiurBackend.StreamSlice.suffix_spec hval n,
      _, hk, ?_⟩
    rw [ite_eq_left hn] at ha
    rw [hOkM true, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, sliceCode]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      firNatByteList]) ha]
    rw [firEval_bind_proj (ci := cOut) (v := .ctor cTrue [])
      (fs := [.ctor cTrue [], firNatByteList cNil cCons (ns.take n),
        IxCC.AiurBackend.StreamSlice.suffix n vIn])
      (by simp [IxCC.Src.NatMap.get?_insert]) rfl rfl]
    rw [IxCC.AiurBackend.StreamSlice.caseCons hp.keyNe (c := cTrue) (vs := []) rfl
      (by simp [IxCC.Src.NatMap.get?_insert])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert]; rfl)
  · refine ⟨_, hk, ?_⟩
    rw [ite_eq_right hn] at ha
    rw [hOkM false, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, sliceCode]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [firEval_bind_call (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
      firNatByteList]) ha]
    rw [firEval_bind_proj (ci := cOut) (v := .ctor cFalse [])
      (fs := [.ctor cFalse [], .ctor cNil [], .ctor cNil []])
      (by simp [IxCC.Src.NatMap.get?_insert]) rfl rfl]
    rw [IxCC.AiurBackend.StreamSlice.caseNil (c := cFalse) rfl (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [firEval_bind_ctor (vs := [.ctor cFalse [], .ctor cNil [], vIn])
      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hOutAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

/-- info: 'IxCC.AiurBackend.StreamSliceCalls.skipBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipBody

/-- info: 'IxCC.AiurBackend.StreamSliceCalls.sliceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceBody

end IxCC.AiurBackend.StreamSliceCalls
