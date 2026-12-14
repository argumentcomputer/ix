import IxCC.Cfg.Rc.Proof.Array.CellsStepPrim
import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsTableFacts
import IxCC.Cfg.Rc.Proof.NatCells.RawResultGate

/-! # Facts at a natural primitive's binding (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Facts at a binding `x := op [a, a']` that the frame state after it reads:

* `cells_regBound_adm`: a cells compile passed the register-bound check (`RegBoundOk`);
* `CellsActivation.operand_opd`: an available operand register of an activation denotes a source
  value of its certified shape;
* `cells_cmp_operands_lt`: an operand register `below64` marks holds a natural below `2^64`;
* `arrValueCtorOk_of_evalPrim`: the result of a scalar primitive is constructor-compatible with
  the tables (a `Bool` is a pinned field-less constructor). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap)
open IxCC.Rt.Rc.Array (ListLayout)

/-- **`RegBoundOk` of a cells compile**, from the register-bound check its lowering passed. -/
theorem cells_regBound_adm {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (f : Fir.FunId) (y : Fir.Var) : RegBoundOk F f y :=
  cells_regBoundOk (NatCells.lowerFunctions_regBound adm.lowering) f y

/-- **An available operand register of an activation** holds the value the owned state relates
to a source value, and that source value has the register's certified shape. -/
theorem CellsActivation.operand_opd {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {S : StaticSet}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Own.Plain.Ctx} {Δ : Own.Plain.JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    {as : List Fir.Arg} (havail : ∀ y, .var y ∈ as → Γ.avail y = true) :
    ∀ y u, .var y ∈ as → source.env.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
          (((cellsL F P).cert.fn source.fn).var y) wy := by
  intro y u hy hu
  obtain ⟨v, w, hv, hw, hd⟩ := before.owned.den y (havail y hy)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsub, -⟩ := before.layout
  rw [hsub y v hv] at hu
  cases hu
  exact ⟨w, hd, before.shape.envOk y w hw⟩

/-- **The operands of a comparison below `2^64`**: in a cells compile, an operand register of
`x := op [a, a']` that `below64` marks holds a natural below `2^64`, given each operand
register's denotation and certified shape (`CellsActivation.operand_opd`). -/
theorem cells_cmp_operands_lt {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {a a' : Fir.Arg} {H : Own.Heap true} {ρ : Own.Env}
    (hopd : ∀ y u, .var y ∈ [a, a'] → ρ.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) wy) :
    ∀ y u n, (a = .var y ∨ a' = .var y) → (cellsTablesOf F P pairs slow).below64 f y = true →
      ρ.get? y = some u → u.natIn H = some n → n < 2 ^ 64 := by
  intro y u n hy
  exact cells_hb64 (pairs := pairs) (slow := slow) (fun z _ => cells_regBound_adm adm f z) hopd
    y u n (by rcases hy with rfl | rfl <;> simp)

/-- **The result of a scalar primitive is constructor-compatible**: a natural is a literal or a
fresh cell, and a `Bool` is the pinned field-less constructor the tables' Boolean words name. -/
theorem arrValueCtorOk_of_evalPrim {T : Rt.Lower.Tables} (hT : BoolsOk T)
    (hb : ∃ t e, T.bools = some (t, e)) {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal}
    (h : Own.Plain.evalPrim (ownTables T) H op vs = .ok (v, H')) : ArrValueCtorOk T v := by
  unfold Own.Plain.evalPrim at h
  split at h
  · split at h
    · split at h
      · cases h
        trivial
      · unfold Own.Plain.placeNat at h
        split at h
        · cases h
          trivial
        · have hv : v = .loc H.size := (congrArg Prod.fst (Sem.Result.ok.inj h)).symm
          rw [hv]
          trivial
    · rename_i b _
      obtain ⟨t, e, hte⟩ := hb
      split at h
      · rename_i c hk
        cases hc : Own.ctor0Of (ownTables T) c with
        | none =>
          rw [hc] at h
          cases h
        | some v0 =>
          rw [hc] at h
          have hv0 : v0 = v := congrArg Prod.fst (Sem.Result.ok.inj h)
          subst hv0
          have hv : (match (if b then T.known.boolTrue else T.known.boolFalse) with
              | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
              | none => .stuck) = .ok v0 := by
            rw [show (if b then T.known.boolTrue else T.known.boolFalse) = some c from hk]
            simp only [hc, Sem.Result.ofOption]
          have hrel := bool_rel (P := []) hT hte hv
          cases v0 with
          | ctor0 c0 => exact .inl hrel.2
          | _ => trivial
      · cases h
    · cases h
  · cases h

end IxCC.Cfg.Rc.Proof.Array.Cells
