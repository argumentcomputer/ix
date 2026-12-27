import IxCCAiur.StreamElimStageB
import IxCCAiur.CertifiedBindings23Concrete
import IxCCAiur.CertifiedBindingsCodecBytes

/-! # Exact FIR simulations of the two variable-length Stage B readers

The byte-list relation keeps constructor keys, while the FIR value also stores
constructor metadata. These simulations retain the actual tail value and do
not truncate input fields to UInt8. Only the copied slice uses fresh nodes.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamSlice

open IxCC.Fir (Program FunId Fun CtorInfo Val Code Arg Env)
open IxCC.Fir.Shape (ShapeCert)
open Lower (natLimit)
open CertifiedBindings23Concrete CertifiedBindingsCodecBytes CodecBytesBoundSound StreamElimStageB
open private CertifiedBindingsCodecBytes.firEval_jmp_second_rec_uncharged
  from IxCCAiur.CertifiedBindingsCodecBytes

/-- Return the suffix by following the fields of the original value. -/
private def suffix : Nat → Val → Val
  | n + 1, .ctor _ [_, tl] => suffix n tl
  | _, v => v

private theorem suffix_spec {kNil kCons : IxCC.Key.CtorKey} {ns : List Nat} {v : Val}
    (h : FirNatListVal kNil kCons ns v) (n : Nat) :
    FirNatListVal kNil kCons (ns.drop n) (suffix n v) := by
  induction n generalizing ns v with
  | zero => exact h
  | succ m ih =>
    cases h with
    | nil hk => exact .nil hk
    | cons _ ht => exact ih ht

private theorem caseNil {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons c : CtorInfo} {x : IxCC.Fir.Var} {cN cC : Code}
    (hk : c.key = cNil.key) (hx : ρ.get? x = some (.ctor c [])) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cNil.key cN, .mk cCons.key cC] none) =
      IxCC.Fir.eval P k ρ J cN := by
  rw [IxCC.Fir.eval]
  simp only [hx, Val.asCtor]
  rw [IxCC.Fir.evalAlts]
  simp only [hk, ↓reduceIte]

private theorem caseCons {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons c : CtorInfo} {x : IxCC.Fir.Var} {cN cC : Code} {vs : List Val}
    (hne : cNil.key ≠ cCons.key) (hk : c.key = cCons.key)
    (hx : ρ.get? x = some (.ctor c vs)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cNil.key cN, .mk cCons.key cC] none) =
      IxCC.Fir.eval P k ρ J cC := by
  rw [IxCC.Fir.eval]
  simp only [hx, Val.asCtor]
  rw [IxCC.Fir.evalAlts]
  simp only [hk, hne, ↓reduceIte]
  rw [IxCC.Fir.evalAlts]
  simp only [↓reduceIte]

private theorem firEval_skipBytesNLoop {P : Program} {ρj : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {origBs : Val}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hOrig : ρj.get? 1 = some origBs) :
    let loopBody : Code :=
      .bind 4 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
      .case 4
        [ .mk cTrue.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 5 <|
             .bind 6 (.ctor cOut [.var 5, .var 3]) (.ret (.var 6)))
        , .mk cFalse.key
            (.case 3
              [ .mk cNil.key
                  (bindBoolConstCode cFalse cTrue asFieldNat false 5 <|
                   .bind 6 (.ctor cOut [.var 5, .var 1]) (.ret (.var 6)))
              , .mk cCons.key
                  (.bind 5 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                   .bind 6 (.proj 3 cCons.key 1) <|
                   .jmp 0 [.var 5, .var 6]) ]
              none) ]
        none
    ∀ (n : Nat) (curBs : List Nat) (cur : Val), FirNatListVal cNil.key cCons.key curBs cur →
      IxCC.Fir.eval P (Nat.min n curBs.length)
        (IxCC.Fir.bindAll ρj [2, 3] [.lit (.nat n), cur])
        [{ id := 0, charged := true, env := ρj, params := [2, 3], body := loopBody, isRec := true }]
        loopBody =
        .ok (if n ≤ curBs.length then
               .ctor cOut [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                           suffix n cur]
             else
               .ctor cOut [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                           origBs]) := by
  intro loopBody n
  induction n with
  | zero =>
    intro curBs cur hcur
    dsimp only [loopBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  cur])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp [suffix]
  | succ m ih =>
    intro curBs cur hcur
    dsimp only [loopBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq (m + 1) 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases hcur with
    | nil hk =>
      rw [caseNil hk (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bindBoolConstCode hp]
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    origBs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hOrig])
            (by simp [hOutAr])]
      rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
      rfl
    | @cons c hk b rest tl ht =>
      rw [caseCons hne hk (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := tl)
            (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      have hmin : Nat.min (m + 1) (b :: rest).length = Nat.min m rest.length + 1 := by
        simp [List.length_cons]
      rw [hmin]
      rw [firEval_jmp_head_rec_charged
            (vs := [.lit (.nat m), tl])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
      simpa [suffix, List.length_cons, Nat.succ_le_succ_iff] using ih rest tl ht

private theorem firEval_revLoop {P : Program} {ρ0 : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3) :
    let revBody : Code :=
      .case 5
        [ .mk cNil.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 8 <|
             .bind 9 (.ctor cOut [.var 8, .var 6, .var 7]) (.ret (.var 9)))
        , .mk cCons.key
            (.bind 8 (.proj 5 cCons.key 0) <|
             .bind 9 (.proj 5 cCons.key 1) <|
             .bind 10 (.ctor cCons [.var 8, .var 6]) <|
             .jmp 0 [.var 9, .var 10, .var 7]) ]
        none
    ∀ (acc out : List Nat) (restBs : Val),
      IxCC.Fir.eval P acc.length
        (IxCC.Fir.bindAll ρ0 [5, 6, 7]
          [firNatByteList cNil cCons acc, firNatByteList cNil cCons out, restBs])
        [{ id := 0, charged := true, env := ρ0, params := [5, 6, 7], body := revBody, isRec := true }]
        revBody =
        .ok (.ctor cOut
          [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
           firNatByteList cNil cCons (acc.reverse ++ out),
           restBs]) := by
  intro revBody acc
  induction acc with
  | nil =>
    intro out restBs
    dsimp only [revBody, IxCC.Fir.bindAll, List.length_nil]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
    rw [firEval_bindBoolConstCode hp]
    rw [firEval_bind_ctor
          (vs := [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  firNatByteList cNil cCons out, restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hOutAr])]
    rw [firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp
  | cons b accRest ih =>
    intro out restBs
    dsimp only [revBody, IxCC.Fir.bindAll, List.length_cons]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firNatByteList]; rfl)]
    rw [firEval_bind_proj2_0 (v0 := .lit (.nat b)) (v1 := firNatByteList cNil cCons accRest)
          (by simp [IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
    rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := firNatByteList cNil cCons accRest)
          (by simp [IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
    rw [firEval_bind_ctor
          (vs := [.lit (.nat b), firNatByteList cNil cCons out])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hConsAr])]
    rw [firEval_jmp_head_rec_charged
          (vs := [firNatByteList cNil cCons accRest, firNatByteList cNil cCons (b :: out),
                  restBs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: out) restBs

private theorem firEval_takeLoop {P : Program} {ρ0 : Env}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {origBs : Val}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hOrig : ρ0.get? 1 = some origBs) :
    let revBody : Code :=
      .case 5
        [ .mk cNil.key
            (bindBoolConstCode cFalse cTrue asFieldNat true 8 <|
             .bind 9 (.ctor cOut [.var 8, .var 6, .var 7]) (.ret (.var 9)))
        , .mk cCons.key
            (.bind 8 (.proj 5 cCons.key 0) <|
             .bind 9 (.proj 5 cCons.key 1) <|
             .bind 10 (.ctor cCons [.var 8, .var 6]) <|
             .jmp 0 [.var 9, .var 10, .var 7]) ]
        none
    let takeBody : Code :=
      .bind 8 (.prim .natBeq [.var 2, .lit (.nat 0)]) <|
      .case 8
        [ .mk cTrue.key
            (.bind 9 (.ctor cNil []) <| .jmp 0 [.var 4, .var 9, .var 3])
        , .mk cFalse.key
            (.case 3
              [ .mk cNil.key
                  (bindBoolConstCode cFalse cTrue asFieldNat false 9 <|
                   .bind 10 (.ctor cNil []) <|
                   .bind 11 (.ctor cOut [.var 9, .var 10, .var 1]) (.ret (.var 11)))
              , .mk cCons.key
                  (.bind 9 (.prim .natSub [.var 2, .lit (.nat 1)]) <|
                   .bind 10 (.proj 3 cCons.key 0) <|
                   .bind 11 (.proj 3 cCons.key 1) <|
                   .bind 12 (.ctor cCons [.var 10, .var 4]) <|
                   .jmp 1 [.var 9, .var 11, .var 12]) ]
              none) ]
        none
    ∀ (n : Nat) (curBs acc : List Nat) (cur : Val), FirNatListVal cNil.key cCons.key curBs cur →
      IxCC.Fir.eval P (if n ≤ curBs.length then n + (n + acc.length) else curBs.length)
        (IxCC.Fir.bindAll ρ0 [2, 3, 4]
          [.lit (.nat n), cur, firNatByteList cNil cCons acc])
        [ { id := 1, charged := true, env := ρ0, params := [2, 3, 4], body := takeBody, isRec := true }
        , { id := 0, charged := false, env := ρ0, params := [5, 6, 7], body := revBody, isRec := true } ]
        takeBody =
        .ok (if n ≤ curBs.length then
               .ctor cOut
                 [if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true,
                  firNatByteList cNil cCons (acc.reverse ++ curBs.take n),
                  suffix n cur]
             else
               .ctor cOut
                 [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                  firNatByteList cNil cCons [],
                  origBs]) := by
  intro revBody takeBody n
  induction n with
  | zero =>
    intro curBs acc cur hcur
    dsimp only [takeBody, IxCC.Fir.bindAll]
    simp only [Nat.zero_le, ↓reduceIte, Nat.zero_add, List.take_zero, suffix, List.append_nil]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [CertifiedBindingsCodecBytes.firEval_jmp_second_rec_uncharged (by simp)
          (vs := [firNatByteList cNil cCons acc, firNatByteList cNil cCons [], cur])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
    simpa using firEval_revLoop hp hne hConsAr hOutAr acc [] cur
  | succ m ih =>
    intro curBs acc cur hcur
    dsimp only [takeBody, IxCC.Fir.bindAll]
    rw [firEval_bind_prim (evalRhs_natBeq hp (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
    rw [firEval_case_bool hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    simp only [show Nat.beq (m + 1) 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases hcur with
    | nil hk =>
      simp only [List.length_nil]
      rw [caseNil hk (by simp [IxCC.Src.NatMap.get?_insert])]
      rw [firEval_bindBoolConstCode hp]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
      rw [firEval_bind_ctor
            (vs := [if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false,
                    firNatByteList cNil cCons [], origBs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, hOrig, firNatByteList])
            (by simp [hOutAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | @cons c hk b rest tl ht =>
      rw [caseCons hne hk (by simp [IxCC.Src.NatMap.get?_insert]; rfl)]
      rw [firEval_bind_prim (evalRhs_natSub (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]; rfl) rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b)) (v1 := tl)
            (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b)) (v1 := tl)
            (by simp [IxCC.Src.NatMap.get?_insert]) hk]
      rw [firEval_bind_ctor
            (vs := [.lit (.nat b), firNatByteList cNil cCons acc])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hConsAr])]
      have hkEq :
          (if m + 1 ≤ (b :: rest).length then m + 1 + (m + 1 + acc.length) else (b :: rest).length) =
          (if m ≤ rest.length then m + (m + (b :: acc).length) else rest.length) + 1 := by
        simp only [List.length_cons, Nat.succ_le_succ_iff]
        split <;> omega
      rw [hkEq]
      rw [firEval_jmp_head_rec_charged
            (vs := [.lit (.nat m), tl, firNatByteList cNil cCons (b :: acc)])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
      simpa [List.length_cons, Nat.succ_le_succ_iff, suffix, List.reverse_cons, List.append_assoc] using
        ih rest (b :: acc) tl ht

/-- Skip at most the length of the represented list, retaining the original
value on short input. The first jump is free. -/
theorem skipBody {P : Program} {cert : ShapeCert} {g : FunId} {fd : Fun}
    {slope slack dOut idx dByte : Nat} {rOk : TypedRep.Rep} {entry : IxCC.Lam.CtorInfo}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 7 ≤ slope) (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) (hOutAr : cOut.arity = 2)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeSkipBytesN cNil cCons cFalse cTrue cOut asFieldNat)
    (L : SkipResLayout P cert dOut cOut idx entry rOk (.data dByte))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat) :
    ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
      if n ≤ ns.length then
        ∃ vRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
            IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool true, vRest])
      else
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run P k g [.lit (.nat n), vIn] = .ok (.ctor cOut [L.okL.firBool false, vIn]) := by
  intro d' n vIn ns _ hval hmin
  have hrun : IxCC.Fir.run P (Nat.min n ns.length + 1) g [.lit (.nat n), vIn] =
      .ok (if n ≤ ns.length then .ctor cOut [L.okL.firBool true, suffix n vIn]
           else .ctor cOut [L.okL.firBool false, vIn]) := by
    rw [hOkM true, hOkM false, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeSkipBytesN]
    rw [firEval_jp_rec]
    rw [firEval_jmp_head_rec_uncharged
          (vs := [.lit (.nat n), vIn])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
    exact firEval_skipBytesNLoop hp hne hOutAr (by simp [IxCC.Src.NatMap.get?_insert_self]) n ns vIn hval
  have hk := Nat.add_le_add (hmin.trans (Nat.mul_le_mul_right _ (show 8 ≤ slope + 1 by omega))) hSlack
  split <;> rename_i hn
  · exact ⟨_, suffix_spec hval n, _, hk, by simpa [hn] using hrun⟩
  · exact ⟨_, hk, by simpa [hn] using hrun⟩

/-- The successful read copies and reverses exactly the requested prefix. The
failed read pays for the traversal only and returns the original value. -/
theorem sliceBody {P : Program} {cert : ShapeCert} {g : FunId} {fd : Fun}
    {slope slack dOut idx dByte : Nat} {rOk : TypedRep.Rep} {entry : IxCC.Lam.CtorInfo}
    {cNil cCons cFalse cTrue cOut : CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hSlope : 15 ≤ slope) (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hNilAr : cNil.arity = 0) (hConsAr : cCons.arity = 2) (hOutAr : cOut.arity = 3)
    (hfun : P.fun? g = some fd) (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeReadBytesSlice cNil cCons cFalse cTrue cOut asFieldNat)
    (L : ParseBytesLayout P cert dOut cOut idx entry rOk (.data dByte) (.data dByte))
    (hOkM : FirBoolLayoutMatches L.okL cFalse cTrue asFieldNat) :
    ∀ d' (n : Nat) (vIn : Val) (ns : List Nat),
      n < natLimit → FirNatListVal cNil.key cCons.key ns vIn →
      Nat.min n ns.length ≤ 8 * (d' + 1) →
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
  have hrun : IxCC.Fir.run P (readBytesSliceFuel n ns.length) g [.lit (.nat n), vIn] =
      .ok (if n ≤ ns.length then
          .ctor cOut [L.okL.firBool true, firNatByteList cNil cCons (ns.take n), suffix n vIn]
        else .ctor cOut [L.okL.firBool false, .ctor cNil [], vIn]) := by
    unfold readBytesSliceFuel
    rw [hOkM true, hOkM false, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeReadBytesSlice]
    rw [firEval_jp_rec, firEval_jp_rec]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hNilAr])]
    rw [firEval_jmp_head_rec_uncharged
          (vs := [.lit (.nat n), vIn, firNatByteList cNil cCons []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, firNatByteList]) rfl]
    have h := firEval_takeLoop (asFieldNat := asFieldNat)
      (ρ0 := (IxCC.Src.NatMap.leaf.insert 0 (.lit (.nat n))).insert 1 vIn)
      (origBs := vIn) hp hne hNilAr hConsAr hOutAr
      (by simp [IxCC.Src.NatMap.get?_insert_self]) n ns [] vIn hval
    simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append] at h
    exact h
  have hk : readBytesSliceFuel n ns.length ≤ (slope + 1) * (d' + 1) + slack := by
    have := readBytesSliceFuel_le n ns.length
    have := Nat.mul_le_mul_right (d' + 1) (show 16 ≤ slope + 1 by omega)
    omega
  split <;> rename_i hn
  · exact ⟨_, _, firNatByteList_firNatListVal _ _ _, suffix_spec hval n, _, hk, by simpa [hn] using hrun⟩
  · exact ⟨_, hk, by simpa [hn] using hrun⟩

/-- info: 'IxCC.AiurBackend.StreamSlice.skipBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skipBody

/-- info: 'IxCC.AiurBackend.StreamSlice.sliceBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sliceBody

end IxCC.AiurBackend.StreamSlice
