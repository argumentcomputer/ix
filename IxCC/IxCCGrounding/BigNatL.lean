import IxCCGrounding.LetTyped

/-! # `BigNat` operations over the typed-let check (`IxCCGrounding.BigNatL`)

`bigNat_binop_src_sound` / `bigNat_cmp_src_sound`: a frozen `Array UInt64` `BigNat` root that
`groundCheckBigNatL` (with `noCanonAB`, `litDefsB`, `instCheckB`, `headRegimeSBL`, `bigNatOkB`)
accepts, run by `IxCC.Src.run` on limb arrays, agrees with `op.eval2` on `BigNat.toNat`, in every
`Ix.Kernel.Model` of `env`. The facts come from `allPK_of_checkBigNatL` and the check's extraction
lemmas; the semantics is `BigNatRoot.bigNat_{binop,cmp}_src_sound_of_allP`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (CId Program Value Slot Levels Term Width PrimOp)

universe w

section BigNatL

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **End-to-end `Src.run` → Layer-1 `Nat` soundness for binary `BigNat` operations** over
`groundCheckBigNatL`: the root's run on limb arrays agrees with `op.eval2` on `BigNat.toNat`. -/
theorem bigNat_binop_src_sound {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciOp ciNatOp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env) (hBeq : NatBeqStored env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hLC : ListCanonStored env arrAux.lc)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨
      p.known.finMk = some c) →
      c ∈ Sl ∧ lpsOf c = [])
    (hAPins : ArrayPinsOk p env κ lpsOf (· ∈ Sl) arrAux.ak)
    (hkU64 : κ cU64 = tk.ty) (har : op.arity = 2)
    (hfAdd : env.find? natAddName = some ciAdd) (hlAdd : ciAdd.toConstantVal.levelParams = [])
    (hfMul : env.find? natMulName = some ciMul) (hlMul : ciMul.toConstantVal.levelParams = [])
    (hfPow : env.find? natPowName = some ciPow) (hlPow : ciPow.toConstantVal.levelParams = [])
    (hfTN : env.find? bn.toNat = some ciToNat) (hlTN : ciToNat.toConstantVal.levelParams = [])
    (hfOp : env.find? (κ root) = some ciOp) (hlOp : ciOp.toConstantVal.levelParams = [])
    (htOp : ciOp.toConstantVal.type =
      .forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (.forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
          (.app (.const arrAux.ak.array [.zero]) (.const tk.ty [])) mb2) mb1)
    (hmb1 : mb1.pw = .never) (hmb2 : mb2.pw = .never)
    (hfNO : env.find? (primKey op) = some ciNatOp) (hlNO : ciNatOp.toConstantVal.levelParams = [])
    (hThm : BigNatBinThmStored env tk arrAux.ak bn (κ root) (primKey op) kThm)
    (hTN : ToNatModel M tk arrAux.ak bn (fun _ => 0))
    {k : Nat} {xs ys zs : Array UInt64} {va vb vr : Value} {r : Nat}
    (hmkA : mkLimbArrayVal? p cU64 xs = some va)
    (hmkB : mkLimbArrayVal? p cU64 ys = some vb)
    (hrun : IxCC.Src.run p k root [va, vb] = .ok vr)
    (hrd : readLimbArrayVal? p vr = some zs)
    (hev : op.eval2 (IxCC.BigNat.toNat xs) (IxCC.BigNat.toNat ys) = .nat r) :
    IxCC.BigNat.toNat zs = r := by
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS (sansKS_of_checkBigNatL hchk)
      (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk)) (caseRecK_of_checkBigNatL hchk)
  exact bigNat_binop_src_sound_of_allP hfaith hN
    (allPK_of_checkBigNatL (M := M) hchk hnc hld hinst hhr hbok) (listCtors_of_checkBigNatL hchk)
    hld hinst hbok hSroot hOkRoot hB hE hLB hBeq hNe hBr hT hU hAB hLC hWPins hWInS hAPins hkU64
    har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfOp hlOp htOp hmb1 hmb2 hfNO hlNO hThm hTN
    hmkA hmkB hrun hrd hev

/-- **End-to-end `Src.run` → Layer-1 `Bool` soundness for `BigNat` comparisons (`beq`, `ble`)**
over `groundCheckBigNatL`. -/
theorem bigNat_cmp_src_sound {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {tk : TowKeys} {bn : BigNatSpecKeys}
    {kB kR kS kNe kThm : KKey} {op : PrimOp} {root cU64 : CId}
    {Inst : List (CId × Levels)} {ta : TowAux}
    {ciAdd ciMul ciPow ciToNat ciCmp ciNatCmp : ConstantInfo .anon} {mb1 mb2 : BinderMeta}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hSroot : root ∈ Sl) (hOkRoot : Ok p ann root [])
    (hB : BoolBasis env) (hE : EqBasis env) (hLB : ListBasis env)
    (hNe : BoolTrueNeFalseStored env kNe) (hBr : BridgeStored env tk 64 size64 kB kR kS)
    (hT : TowerStored env tk ta) (hU : UInt64Basis env tk) (hAB : ArrayBasis env arrAux.ak)
    (hWPins : TowPins p κ .w64 tk)
    (hWInS : ∀ c, (p.wordCtor? .w64 = some c ∨ p.known.bitVecOfFin = some c ∨
      p.known.finMk = some c) →
      c ∈ Sl ∧ lpsOf c = [])
    (hAPins : ArrayPinsOk p env κ lpsOf (· ∈ Sl) arrAux.ak)
    (hTruePin : ∀ c, p.known.boolTrue = some c → κ c = boolTrueName)
    (hFalsePin : ∀ c, p.known.boolFalse = some c → κ c = boolFalseName)
    (hkU64 : κ cU64 = tk.ty) (har : op.arity = 2)
    (hfAdd : env.find? natAddName = some ciAdd) (hlAdd : ciAdd.toConstantVal.levelParams = [])
    (hfMul : env.find? natMulName = some ciMul) (hlMul : ciMul.toConstantVal.levelParams = [])
    (hfPow : env.find? natPowName = some ciPow) (hlPow : ciPow.toConstantVal.levelParams = [])
    (hfTN : env.find? bn.toNat = some ciToNat) (hlTN : ciToNat.toConstantVal.levelParams = [])
    (hfCmp : env.find? (κ root) = some ciCmp) (hlCmp : ciCmp.toConstantVal.levelParams = [])
    (htCmp : ciCmp.toConstantVal.type =
      .forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
        (.forallE (.app (.const arrAux.ak.array [.zero]) (.const tk.ty []))
          (.const boolKey []) mb2) mb1)
    (hmb1 : mb1.pw = .never) (hmb2 : mb2.pw = .never)
    (hfNC : env.find? (primKey op) = some ciNatCmp) (hlNC : ciNatCmp.toConstantVal.levelParams = [])
    (hThm : BigNatCmpThmStored env tk arrAux.ak bn (κ root) (primKey op) kThm)
    (hTN : ToNatModel M tk arrAux.ak bn (fun _ => 0))
    {k : Nat} {xs ys : Array UInt64} {va vb vr : Value} {b res : Bool}
    (hmkA : mkLimbArrayVal? p cU64 xs = some va)
    (hmkB : mkLimbArrayVal? p cU64 ys = some vb)
    (hrun : IxCC.Src.run p k root [va, vb] = .ok vr)
    (hb : p.asBool? vr = some b)
    (hev : op.eval2 (IxCC.BigNat.toNat xs) (IxCC.BigNat.toNat ys) = .bool res) :
    b = res := by
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS (sansKS_of_checkBigNatL hchk)
      (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk)) (caseRecK_of_checkBigNatL hchk)
  exact bigNat_cmp_src_sound_of_allP hfaith hN
    (allPK_of_checkBigNatL (M := M) hchk hnc hld hinst hhr hbok) (listCtors_of_checkBigNatL hchk)
    hld hinst hbok hSroot hOkRoot hB hE hLB hNe hBr hT hU hAB hWPins hWInS hAPins hTruePin
    hFalsePin hkU64 har hfAdd hlAdd hfMul hlMul hfPow hlPow hfTN hlTN hfCmp hlCmp htCmp hmb1 hmb2
    hfNC hlNC hThm hTN hmkA hmkB hrun hb hev

end BigNatL

end IxCC.Grounding
