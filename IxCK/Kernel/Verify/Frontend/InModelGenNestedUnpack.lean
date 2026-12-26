module

public import IxCK.Kernel.Verify.Frontend.InModelGenNestedKit

@[expose] public section

/-!
# Nested-block parametricity: Steps 3–6 (`_impl.unpack`, container groups, `_impl.packUnpack`, constructor models)
-/

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

variable {md md' : Mode} {P : KeyScope md} {f : md.Id → md'.Id}

/-! ## Step 3: `_impl.unpack` -/

def gnMotU (T : Key md) (lps : List LevelParam) (nP : Nat) (u : Level)
    (mems : List (Mem md)) (fam : Family md) (o : Nat) : Expr md :=
  gnDispatchMotive T lps nP u o u fun o2 =>
    mems.map fun mem => mkLams (gnIdxBsAt fam mem o2 ++ [auxAt fam mem.tag (o2 + mem.nIdx) (varsAt 0 mem.nIdx)])
      (match mem.real? with
       | some _ => auxAt fam mem.tag (o2 + mem.nIdx + 1) (varsAt 1 mem.nIdx)
       | none => carrierAt fam mem (o2 + mem.nIdx + 1) (varsAt 1 mem.nIdx) true)

theorem RG.gnMotU (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) (u : Level) {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RG P f (gnMotU T lps nP u mems fam o)
      (gnMotU (T.map f) lps nP u (mems.map (Mem.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnMotU
  exact RG.gnDispatchMotive hT lps nP u o u (by rg_gn)

def gnUnpackMinors (T : Key md) (lps : List LevelParam) (nP r : Nat) (u : Level)
    (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md) (o : Nat) : List (Expr md) :=
  cs.map fun c =>
    let nIh := gnNIhOf c
    let fbs := gnSpecDoms fam c o
    let ihbs := (List.range c.nF).filterMap fun i =>
      match c.kinds.getD i none with
      | some t =>
        let k := gnIhPos c i
        let fo := c.nF + k
        some <| gnIhBinder T lps nP fam (fun d => gnMotU T lps nP u mems fam (o + fo + d)) c i t o fo
      | none => none
    let fieldVar := fun (i : Nat) => Expr.bvar (nIh + c.nF - 1 - i)
    let ihVar := fun (i : Nat) => Expr.bvar (nIh - 1 - gnIhPos c i)
    let body := match (mems.getD c.mem default).real? with
      | some _ =>
        Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (c.nF + nIh) nP ++ (List.range c.nF).map fieldVar)
      | none =>
        let mem := mems.getD c.mem default
        Expr.mkAppN (.const c.cname c.clv)
          ((carrierAt fam mem (c.nF + nIh) [] true).getAppArgs.take mem.pins.length ++
           (List.range c.nF).map fun i =>
             match c.kinds.getD i none with
             | some t' => if t' ≥ r then ihVar i else fieldVar i
             | none => fieldVar i)
    mkLams (fbs ++ ihbs) body

theorem RGL.gnUnpackMinors (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) (u : Level) {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    (hmD : ∀ t, (mems.getD t default).Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RGL P f (gnUnpackMinors T lps nP r u mems cs fam o)
      (gnUnpackMinors (T.map f) lps nP r u (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnUnpackMinors
  refine RGL.mapG hcsG fun c hcG => ?_
  refine RG.lams (RGL.append (RGL.gnSpecDoms hf hfam hcG o) ?_) ?_
  · refine RGL.filterMap rfl fun i _ => ?_
    simp only [ACtor.mapKeys_kinds]
    cases c.kinds.getD i none with
    | none => exact ORG.none
    | some t =>
      exact ORG.some (RG.gnIhBinder hf hT lps nP hfam hcG i t o (c.nF + gnIhPos c i)
        (RG.gnMotU hf hT lps nP u hmG hfam _))
  · rg_gn

def gnUnpackAllTy (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (mems : List (Mem md)) (fam : Family md) : Expr md :=
  mkPis (pbs ++ [Expr.mkAppN (constP (tagName T) lps) (varsAt 0 nP),
      Expr.mkAppN (constP (auxName T) lps) (varsAt 1 nP ++ [.bvar 0])])
    (Expr.mkAppN (gnMotU T lps nP u mems fam 2) [.bvar 1, .bvar 0])

theorem gnUnpackAllTy_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnUnpackAllTy T lps nP pbs u mems fam)
      (gnUnpackAllTy (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (mems.map (Mem.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnUnpackAllTy
  have hM := RG.gnMotU hf hT lps nP u hmG hfam 2
  rg_gn

def gnUnpackAllVal (T : Key md) (lps : List LevelParam) (nP r : Nat) (pbs : List (Expr md)) (u : Level)
    (large : Bool) (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md) : Expr md :=
  mkLams pbs
    (Expr.mkAppN (.const (auxKey (auxName T) .recursor) ((bif large then [u] else []) ++ lps.map .param))
      (varsAt 0 nP ++ [gnMotU T lps nP u mems fam 0] ++ gnUnpackMinors T lps nP r u mems cs fam 0))

theorem gnUnpackAllVal_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level) (large : Bool)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P) (hmD : ∀ t, (mems.getD t default).Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnUnpackAllVal T lps nP r pbs u large mems cs fam)
      (gnUnpackAllVal (T.map f) lps nP r (pbs.map (Expr.mapKeys f)) u large
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnUnpackAllVal
  have hM := RG.gnMotU hf hT lps nP u hmG hfam 0
  have hMin := RGL.gnUnpackMinors hf hT lps nP r u hmG hmD hcsG hfam 0
  rg_gn

/-! ## Step 4: container group (`pack_j`, `unpack_j`, `congrPack_j`, `unpackPack_j`) -/

def gnPackTy (pbs : List (Expr md)) (bn : List (Key md))
    (mems : List (Mem md)) (fam : Family md) (g : Group md) (k : Nat) : Expr md :=
  let t := g.tags.getD k 0
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsX := pbs ++ gnIdxBsAtM bn mem 0 ++ [carrierAt fam mem nI (varsAt 0 nI) true]
  mkPis bsX (auxAt fam t o0 (varsAt 1 nI))

theorem gnPackTy_RG (hf : InjOn f P)
    {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (g : Group md) (k : Nat) :
    RG P f (gnPackTy pbs bn mems fam g k)
      (gnPackTy (pbs.map (Expr.mapKeys f)) (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (g.mapKeys f) k) := by
  unfold gnPackTy; rg_gn; exact hmD _

def gnPackVal (T : Key md) (lps : List LevelParam) (nP r : Nat) (pbs : List (Expr md))
    (u : Level) (bn : List (Key md)) (mems : List (Mem md)) (fam : Family md)
    (g : Group md) (gctors : List (ACtor md)) (rn : Key md) (k : Nat) : Expr md :=
  let t := g.tags.getD k 0
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsX := pbs ++ gnIdxBsAtM bn mem 0 ++ [carrierAt fam mem nI (varsAt 0 nI) true]
  let pinsAt := fun (o : Nat) => (carrierAt fam (mems.getD (g.tags.getD 0 0) default) o [] true).getAppArgs.take g.nPI
  let packMotives := fun (o : Nat) => g.tags.map fun t =>
    let mem := mems.getD t default
    mkLams (gnIdxBsAtM bn mem o ++ [carrierAt fam mem (o + mem.nIdx) (varsAt 0 mem.nIdx) true])
      (auxAt fam t (o + mem.nIdx + 1) (varsAt 1 mem.nIdx))
  let packMinors := fun (o : Nat) => gctors.map fun c =>
    let grpRec := (List.range c.nF).filter fun i =>
      match c.kinds.getD i none with | some t' => g.tags.contains t' | none => false
    let nIhI := grpRec.length
    let gbs := gnModelDoms bn c o
    let ihbs := grpRec.map fun i =>
      let kk := (grpRec.filter (· < i)).length
      let fo := c.nF + kk
      let nT := c.teles.getD i 0
      mkPis (liftTele (teleDoms c i) i o (fo - i))
        (auxAt fam ((c.kinds.getD i none).getD 0) (o + fo + nT) (gnFieldIdxAt fam c i o (fo - i)))
    let gVar := fun (i : Nat) => Expr.bvar (nIhI + c.nF - 1 - i)
    let ihVarI := fun (i : Nat) => Expr.bvar (nIhI - 1 - (grpRec.filter (· < i)).length)
    let fo := c.nF + nIhI
    mkLams (gbs ++ ihbs)
      (Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (o + fo) nP ++
        (List.range c.nF).map fun i =>
          match c.kinds.getD i none with
          | some t' =>
            bif g.tags.contains t' then ihVarI i
            else if t' ≥ r then
              let mem' := mems.getD t' default
              let nT := c.teles.getD i 0
              mkLams (liftTele (teleDoms c i) i o (fo - i))
                (gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (o + fo + nT) (gnFieldIdxAt fam c i o (fo - i))
                  [Expr.mkAppN (.bvar (nIhI + c.nF - 1 - i + nT)) (varsAt 0 nT)])
            else gVar i
          | none => gVar i))
  mkLams bsX
    (Expr.mkAppN (Expr.const rn ((bif g.large then [u] else []) ++ g.lv))
      (pinsAt o0 ++ packMotives o0 ++ packMinors o0 ++ varsAt 1 nI ++ [.bvar 0]))

theorem gnPackVal_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (g : Group md)
    {gctors : List (ACtor md)} (hgcG : ∀ c ∈ gctors, c.Good P)
    {rn : Key md} (hrnG : rn.Good P) (k : Nat) :
    RG P f (gnPackVal T lps nP r pbs u bn mems fam g gctors rn k)
      (gnPackVal (T.map f) lps nP r (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (g.mapKeys f)
        (gctors.map (ACtor.mapKeys f)) (rn.map f) k) := by
  unfold gnPackVal; rg_gn <;> exact hmD _

def gnUnpackTy (pbs : List (Expr md)) (bn : List (Key md))
    (mems : List (Mem md)) (fam : Family md) (t : Nat) : Expr md :=
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsS := pbs ++ gnIdxBsAtM bn mem 0 ++ [auxAt fam t nI (varsAt 0 nI)]
  mkPis bsS (carrierAt fam mem o0 (varsAt 1 nI) true)

theorem gnUnpackTy_RG (hf : InjOn f P)
    {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (t : Nat) :
    RG P f (gnUnpackTy pbs bn mems fam t)
      (gnUnpackTy (pbs.map (Expr.mapKeys f)) (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) t) := by
  unfold gnUnpackTy; rg_gn

def gnUnpackVal (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md))
    (bn : List (Key md)) (mems : List (Mem md)) (fam : Family md) (t : Nat) : Expr md :=
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsS := pbs ++ gnIdxBsAtM bn mem 0 ++ [auxAt fam t nI (varsAt 0 nI)]
  mkLams bsS
    (Expr.mkAppN (constP (auxKey (implKey T) .unpackAll) lps)
      (varsAt o0 nP ++ [Expr.mkAppN (constP (tagCtorName T t) lps) (varsAt o0 nP ++ varsAt 1 nI), .bvar 0]))

theorem gnUnpackVal_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (t : Nat) :
    RG P f (gnUnpackVal T lps nP pbs bn mems fam t)
      (gnUnpackVal (T.map f) lps nP (pbs.map (Expr.mapKeys f)) (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) t) := by
  unfold gnUnpackVal; rg_gn

def gnCpTy (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (bn : List (Key md)) (mems : List (Mem md)) (fam : Family md) (t : Nat) : Expr md :=
  let mem := mems.getD t default
  let j := mem.j
  let nI := mem.nIdx
  let carrAt := fun (o : Nat) => carrierAt fam mem o (varsAt (o - nI) nI) true
  let cpBs := pbs ++ gnIdxBsAtM bn mem 0 ++
    [carrAt nI, carrAt (nI + 1), mkEq u (carrAt (nI + 2)) (.bvar 1) (.bvar 0)]
  let packApp := fun (o : Nat) (x : Expr md) => gnAppImpl lps nP (auxKey (implKey T) (.pack j)) o (varsAt (o - nI) nI) [x]
  mkPis cpBs (mkEq u (auxAt fam t (nI + 3) (varsAt 3 nI)) (packApp (nI + 3) (.bvar 2)) (packApp (nI + 3) (.bvar 1)))

theorem gnCpTy_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (t : Nat) :
    RG P f (gnCpTy T lps nP pbs u bn mems fam t)
      (gnCpTy (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) t) := by
  unfold gnCpTy; rg_gn

def gnCpVal (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (bn : List (Key md)) (mems : List (Mem md)) (fam : Family md) (t : Nat) : Expr md :=
  let mem := mems.getD t default
  let j := mem.j
  let nI := mem.nIdx
  let carrAt := fun (o : Nat) => carrierAt fam mem o (varsAt (o - nI) nI) true
  let cpBs := pbs ++ gnIdxBsAtM bn mem 0 ++
    [carrAt nI, carrAt (nI + 1), mkEq u (carrAt (nI + 2)) (.bvar 1) (.bvar 0)]
  let packApp := fun (o : Nat) (x : Expr md) => gnAppImpl lps nP (auxKey (implKey T) (.pack j)) o (varsAt (o - nI) nI) [x]
  mkLams cpBs
    (mkEqRec .zero u (carrAt (nI + 3)) (.bvar 2)
      (.lam (carrAt (nI + 3))
        (.lam (mkEq u (carrAt (nI + 4)) (.bvar 3) (.bvar 0))
          (mkEq u (auxAt fam t (nI + 5) (varsAt 5 nI)) (packApp (nI + 5) (.bvar 4)) (packApp (nI + 5) (.bvar 1))) bm) bm)
      (mkRefl u (auxAt fam t (nI + 3) (varsAt 3 nI)) (packApp (nI + 3) (.bvar 2)))
      (.bvar 1) (.bvar 0))

theorem gnCpVal_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (t : Nat) :
    RG P f (gnCpVal T lps nP pbs u bn mems fam t)
      (gnCpVal (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) t) := by
  unfold gnCpVal; rg_gn

def gnUpStmtOf (T : Key md) (lps : List LevelParam) (nP : Nat) (u : Level) (fam : Family md)
    (mem : Mem md) (o : Nat) (idx : List (Expr md)) (x : Expr md) : Expr md :=
  mkEq u (carrierAt fam mem o idx true)
    (gnAppImpl lps nP (auxKey (implKey T) (.unpack mem.j)) o idx
      [gnAppImpl lps nP (auxKey (implKey T) (.pack mem.j)) o idx [x]]) x

theorem RG.gnUpStmtOf (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) (u : Level) {fam : Family md} (hfam : fam.Good P)
    {mem : Mem md} (hmem : mem.Good P) (o : Nat)
    {idx : List (Expr md)} {idx' : List (Expr md')} (hidx : RGL P f idx idx')
    {x : Expr md} {x' : Expr md'} (hx : RG P f x x') :
    RG P f (gnUpStmtOf T lps nP u fam mem o idx x)
      (gnUpStmtOf (T.map f) lps nP u (fam.mapKeys f) (mem.mapKeys f) o idx' x') := by
  unfold InModel.gnUpStmtOf; rg_gn

def gnUpTy (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (bn : List (Key md)) (mems : List (Mem md)) (fam : Family md) (g : Group md) (k : Nat) : Expr md :=
  let t := g.tags.getD k 0
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsX := pbs ++ gnIdxBsAtM bn mem 0 ++ [carrierAt fam mem nI (varsAt 0 nI) true]
  mkPis bsX (gnUpStmtOf T lps nP u fam mem o0 (varsAt 1 nI) (.bvar 0))

theorem gnUpTy_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (g : Group md) (k : Nat) :
    RG P f (gnUpTy T lps nP pbs u bn mems fam g k)
      (gnUpTy (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (g.mapKeys f) k) := by
  unfold gnUpTy
  refine RG.pis (by rg_gn; exact hmD _) (by
    simp only [Group.mapKeys_tags, getD_map_default Mem.mapKeys_default, Mem.mapKeys_nIdx]
    exact RG.gnUpStmtOf hP hf hT lps nP u hfam (hmD _) _ (RGL.vars _ _) (RG.bvar 0))

def gnUpVal (T : Key md) (lps : List LevelParam) (nP r : Nat) (pbs : List (Expr md)) (u : Level)
    (bn : List (Key md)) (ctorSorts : List (List (List Level))) (mems : List (Mem md))
    (fam : Family md) (g : Group md) (gctors : List (ACtor md)) (rn : Key md) (k : Nat) : Expr md :=
  let fieldSorts := fun (c : ACtor md) (i : Nat) => (ctorSorts.getD c.J []).getD i []
  let fieldLevel := fun (c : ACtor md) (i : Nat) => teleSort u (fieldSorts c i)
  let t := g.tags.getD k 0
  let mem := mems.getD t default
  let nI := mem.nIdx
  let o0 := nI + 1
  let bsX := pbs ++ gnIdxBsAtM bn mem 0 ++ [carrierAt fam mem nI (varsAt 0 nI) true]
  let pinsAt := fun (o : Nat) => (carrierAt fam (mems.getD (g.tags.getD 0 0) default) o [] true).getAppArgs.take g.nPI
  let upMotives := fun (o : Nat) => g.tags.map fun t =>
    let mem := mems.getD t default
    mkLams (gnIdxBsAtM bn mem o ++ [carrierAt fam mem (o + mem.nIdx) (varsAt 0 mem.nIdx) true])
      (gnUpStmtOf T lps nP u fam mem (o + mem.nIdx + 1) (varsAt 1 mem.nIdx) (.bvar 0))
  let upMinors := fun (o : Nat) => gctors.map fun c =>
    let memC := mems.getD c.mem default
    let grpRec := (List.range c.nF).filter fun i =>
      match c.kinds.getD i none with | some t' => g.tags.contains t' | none => false
    let nIhI := grpRec.length
    let gbs := gnModelDoms bn c o
    let fo := c.nF + nIhI
    let gVarAt := fun (i : Nat) (o' : Nat) => Expr.bvar (o' + nIhI + c.nF - 1 - i)
    let ihbs := grpRec.map fun i =>
      let kk := (grpRec.filter (· < i)).length
      let fo' := c.nF + kk
      let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
      let nT := c.teles.getD i 0
      mkPis (liftTele (teleDoms c i) i o (fo' - i))
        (gnUpStmtOf T lps nP u fam mem' (o + fo' + nT) (gnFieldIdxAt fam c i o (fo' - i))
          (Expr.mkAppN (.bvar (fo' - 1 - i + nT)) (varsAt 0 nT)))
    let F := fun (o' : Nat) (args : List (Expr md)) =>
      Expr.mkAppN (.const c.cname c.clv)
        ((carrierAt fam memC (o + fo + o') [] true).getAppArgs.take memC.pins.length ++ args)
    let upF := fun (i : Nat) (mem' : Mem md) =>
      let nT := c.teles.getD i 0
      let idx := gnFieldIdxAt fam c i o (fo - i)
      mkLams (liftTele (teleDoms c i) i o (fo - i))
        (gnAppImpl lps nP (auxKey (implKey T) (.unpack mem'.j)) (o + fo + nT) idx
          [gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (o + fo + nT) idx
            [Expr.mkAppN (gVarAt i nT) (varsAt 0 nT)]])
    let ls := (List.range c.nF).map fun i =>
      match c.kinds.getD i none with
      | some t' => if t' ≥ r then upF i (mems.getD t' default) else gVarAt i 0
      | none => gVarAt i 0
    let rs := (List.range c.nF).map fun i => gVarAt i 0
    let moved := (List.range c.nF).filterMap fun i =>
      match c.kinds.getD i none with
      | some t' =>
        bif (g.tags.contains t' || decide (t' ≥ r)) then
          let mem' := mems.getD t' default
          let nT := c.teles.getD i 0
          let tele := liftTele (teleDoms c i) i o (fo - i)
          let idx := gnFieldIdxAt fam c i o (fo - i)
          let cod := carrierAt fam mem' (o + fo + nT) idx true
          let ptPf :=
            bif g.tags.contains t' then
              Expr.mkAppN (.bvar (nIhI - 1 - (grpRec.filter (· < i)).length + nT)) (varsAt 0 nT)
            else
              gnAppImpl lps nP (auxKey (implKey T) (.unpackPack mem'.j)) (o + fo + nT) idx
                [Expr.mkAppN (gVarAt i nT) (varsAt 0 nT)]
          let e := mkFunextTele u tele (fieldSorts c i) cod (upF i mem') (gVarAt i 0) ptPf
          some (i, e, mkPis tele cod, fieldLevel c i)
        else none
      | none => none
    mkLams (gbs ++ ihbs)
      (congrChain u (carrierAt fam memC (o + fo) (gnCtorIdxAt c o nIhI) true) F ls rs moved)
  mkLams bsX
    (Expr.mkAppN (Expr.const rn ((bif g.large then [Level.zero] else []) ++ g.lv))
      (pinsAt o0 ++ upMotives o0 ++ upMinors o0 ++ varsAt 1 nI ++ [.bvar 0]))

theorem gnUpVal_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P) (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) (g : Group md)
    {gctors : List (ACtor md)} (hgcG : ∀ c ∈ gctors, c.Good P)
    {rn : Key md} (hrnG : rn.Good P) (k : Nat) :
    RG P f (gnUpVal T lps nP r pbs u bn ctorSorts mems fam g gctors rn k)
      (gnUpVal (T.map f) lps nP r (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f)) ctorSorts
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (g.mapKeys f)
        (gctors.map (ACtor.mapKeys f)) (rn.map f) k) := by
  unfold gnUpVal
  refine RG.lams (by rg_gn; exact hmD _) (RG.appN (by rg_gn) ?_)
  simp only [Group.mapKeys_tags, Group.mapKeys_nPI, getD_map_default Mem.mapKeys_default, Mem.mapKeys_nIdx]
  refine RGL.append (RGL.append (RGL.append (RGL.append (by rg_gn) ?_) ?_) (RGL.vars _ _)) (RGL.cons (RG.bvar 0) RGL.nil)
  · refine RGL.map rfl fun t _ => ?_
    refine RG.lams (by rg_gn; exact hmD _) (RG.gnUpStmtOf hP hf hT lps nP u hfam (hmD t) _ (RGL.vars _ _) (RG.bvar 0))
  · refine RGL.mapG hgcG fun c hcG => ?_
    refine RG.lams (RGL.append (RGL.gnModelDoms hf hbnG hcG _) ?_) ?_
    · refine RGL.map rfl fun i _ => ?_
      simp only [ACtor.mapKeys_kinds, ACtor.mapKeys_teles, ACtor.mapKeys_nF]
      exact RG.pis (RGL.liftT (RGL.tele hcG i) i _ _)
        (RG.gnUpStmtOf hP hf hT lps nP u hfam (hmD _) _
          (RGL.gnFieldIdxAt hf hfam hcG i _ _) (RG.appN (RG.bvar _) (RGL.vars 0 _)))
    · rg_gn

/-! ## Step 5: `_impl.packUnpack` and `packUnpack_j` -/

def gnMotPU (T : Key md) (lps : List LevelParam) (nP : Nat) (u : Level)
    (mems : List (Mem md)) (fam : Family md) (o : Nat) : Expr md :=
  gnDispatchMotive T lps nP u o .zero fun o2 =>
    mems.map fun mem =>
      let sAt := fun (o' : Nat) => auxAt fam mem.tag o' (varsAt (o' - (o2 + mem.nIdx)) mem.nIdx)
      mkLams (gnIdxBsAt fam mem o2 ++ [sAt (o2 + mem.nIdx)])
        (let o3 := o2 + mem.nIdx + 1
         match mem.real? with
         | some _ => mkEq u (sAt o3) (.bvar 0) (.bvar 0)
         | none =>
           let idx := varsAt 1 mem.nIdx
           mkEq u (sAt o3)
             (gnAppImpl lps nP (auxKey (implKey T) (.pack mem.j)) o3 idx
               [gnAppImpl lps nP (auxKey (implKey T) (.unpack mem.j)) o3 idx [.bvar 0]]) (.bvar 0))

theorem RG.gnMotPU (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) (u : Level) {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RG P f (gnMotPU T lps nP u mems fam o)
      (gnMotPU (T.map f) lps nP u (mems.map (Mem.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnMotPU
  exact RG.gnDispatchMotive hT lps nP u o .zero (by rg_gn)

def gnPuMinors (T : Key md) (lps : List LevelParam) (nP r : Nat) (u : Level)
    (ctorSorts : List (List (List Level))) (mems : List (Mem md)) (cs : List (ACtor md))
    (fam : Family md) (o : Nat) : List (Expr md) :=
  let fieldSorts := fun (c : ACtor md) (i : Nat) => (ctorSorts.getD c.J []).getD i []
  let fieldLevel := fun (c : ACtor md) (i : Nat) => teleSort u (fieldSorts c i)
  cs.map fun c =>
    let nIh := gnNIhOf c
    let fbs := gnSpecDoms fam c o
    let fo := c.nF + nIh
    let fieldVar := fun (i : Nat) => Expr.bvar (nIh + c.nF - 1 - i)
    let ihbs := (List.range c.nF).filterMap fun i =>
      match c.kinds.getD i none with
      | some t =>
        let k := gnIhPos c i
        let fo' := c.nF + k
        some <| gnIhBinder T lps nP fam (fun d => gnMotPU T lps nP u mems fam (o + fo' + d)) c i t o fo'
      | none => none
    let self := Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (o + fo) nP ++ (List.range c.nF).map fieldVar)
    let body := match (mems.getD c.mem default).real? with
      | some _ => mkRefl u (auxAt fam c.mem (o + fo) (c.idx.map (·.liftLooseBVars nIh 0))) self
      | none =>
        let F := fun (o' : Nat) (args : List (Expr md)) =>
          Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (o + fo + o') nP ++ args)
        let puF := fun (i : Nat) (mem' : Mem md) =>
          let nT := c.teles.getD i 0
          let idx := gnFieldIdxAt fam c i o (fo - i)
          mkLams (liftTele (teleDoms c i) i o (fo - i))
            (gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (o + fo + nT) idx
              [gnAppImpl lps nP (auxKey (implKey T) (.unpack mem'.j)) (o + fo + nT) idx
                [Expr.mkAppN (.bvar (nIh + c.nF - 1 - i + nT)) (varsAt 0 nT)]])
        let ls := (List.range c.nF).map fun i =>
          match c.kinds.getD i none with
          | some t' => if t' ≥ r then puF i (mems.getD t' default) else fieldVar i
          | none => fieldVar i
        let rs := (List.range c.nF).map fieldVar
        let moved := (List.range c.nF).filterMap fun i =>
          match c.kinds.getD i none with
          | some t' =>
            if t' ≥ r then
              let mem' := mems.getD t' default
              let nT := c.teles.getD i 0
              let tele := liftTele (teleDoms c i) i o (fo - i)
              let idx := gnFieldIdxAt fam c i o (fo - i)
              let cod := auxAt fam t' (o + fo + nT) idx
              let ptPf := Expr.mkAppN (.bvar (nIh - 1 - gnIhPos c i + nT)) (varsAt 0 nT)
              let e := mkFunextTele u tele (fieldSorts c i) cod (puF i mem') (fieldVar i) ptPf
              some (i, e, mkPis tele cod, fieldLevel c i)
            else none
          | none => none
        congrChain u (auxAt fam c.mem (o + fo) (c.idx.map (·.liftLooseBVars nIh 0))) F ls rs moved
    mkLams (fbs ++ ihbs) body

theorem RGL.gnPuMinors (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r : Nat) (u : Level) (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RGL P f (gnPuMinors T lps nP r u ctorSorts mems cs fam o)
      (gnPuMinors (T.map f) lps nP r u ctorSorts (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnPuMinors
  refine RGL.mapG hcsG fun c hcG => ?_
  refine RG.lams (RGL.append (RGL.gnSpecDoms hf hfam hcG o) ?_) ?_
  · refine RGL.filterMap rfl fun i _ => ?_
    simp only [ACtor.mapKeys_kinds]
    cases c.kinds.getD i none with
    | none => exact ORG.none
    | some t =>
      exact ORG.some (RG.gnIhBinder hf hT lps nP hfam hcG i t o (c.nF + gnIhPos c i)
        (RG.gnMotPU hP hf hT lps nP u hmG hfam _))
  · rg_gn

def gnPuTy (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (mems : List (Mem md)) (fam : Family md) : Expr md :=
  mkPis (pbs ++ [Expr.mkAppN (constP (tagName T) lps) (varsAt 0 nP),
      Expr.mkAppN (constP (auxName T) lps) (varsAt 1 nP ++ [.bvar 0])])
    (Expr.mkAppN (gnMotPU T lps nP u mems fam 2) [.bvar 1, .bvar 0])

theorem gnPuTy_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnPuTy T lps nP pbs u mems fam)
      (gnPuTy (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (mems.map (Mem.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnPuTy
  have hM := RG.gnMotPU hP hf hT lps nP u hmG hfam 2
  rg_gn

def gnPuVal (T : Key md) (lps : List LevelParam) (nP r : Nat) (pbs : List (Expr md)) (u : Level)
    (large : Bool) (ctorSorts : List (List (List Level)))
    (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md) : Expr md :=
  mkLams pbs
    (Expr.mkAppN (.const (auxKey (auxName T) .recursor) ((bif large then [Level.zero] else []) ++ lps.map .param))
      (varsAt 0 nP ++ [gnMotPU T lps nP u mems fam 0] ++ gnPuMinors T lps nP r u ctorSorts mems cs fam 0))

theorem gnPuVal_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level) (large : Bool)
    (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnPuVal T lps nP r pbs u large ctorSorts mems cs fam)
      (gnPuVal (T.map f) lps nP r (pbs.map (Expr.mapKeys f)) u large ctorSorts
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnPuVal
  have hM := RG.gnMotPU hP hf hT lps nP u hmG hfam 0
  have hMin := RGL.gnPuMinors hP hf hT lps nP r u ctorSorts hmG hcsG hfam 0
  rg_gn

def gnPuMimicTy (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md)) (u : Level)
    (bn : List (Key md)) (fam : Family md) (mem : Mem md) : Expr md :=
  let t := mem.tag
  let nI := mem.nIdx
  let o0 := nI + 1
  let idx := varsAt 1 nI
  let bs := pbs ++ gnIdxBsAtM bn mem 0 ++ [auxAt fam t nI (varsAt 0 nI)]
  mkPis bs (mkEq u (auxAt fam t o0 idx)
    (gnAppImpl lps nP (auxKey (implKey T) (.pack mem.j)) o0 idx
      [gnAppImpl lps nP (auxKey (implKey T) (.unpack mem.j)) o0 idx [.bvar 0]]) (.bvar 0))

theorem gnPuMimicTy_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs) (u : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P) :
    RG P f (gnPuMimicTy T lps nP pbs u bn fam mem)
      (gnPuMimicTy (T.map f) lps nP (pbs.map (Expr.mapKeys f)) u (bn.map (Key.map f))
        (fam.mapKeys f) (mem.mapKeys f)) := by
  unfold gnPuMimicTy; rg_gn

def gnPuMimicVal (T : Key md) (lps : List LevelParam) (nP : Nat) (pbs : List (Expr md))
    (bn : List (Key md)) (fam : Family md) (mem : Mem md) : Expr md :=
  let t := mem.tag
  let nI := mem.nIdx
  let o0 := nI + 1
  let idx := varsAt 1 nI
  let bs := pbs ++ gnIdxBsAtM bn mem 0 ++ [auxAt fam t nI (varsAt 0 nI)]
  mkLams bs (Expr.mkAppN (constP (auxKey (implKey T) .packUnpackAll) lps)
    (varsAt o0 nP ++ [Expr.mkAppN (constP (tagCtorName T t) lps) (varsAt o0 nP ++ idx), .bvar 0]))

theorem gnPuMimicVal_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P) :
    RG P f (gnPuMimicVal T lps nP pbs bn fam mem)
      (gnPuMimicVal (T.map f) lps nP (pbs.map (Expr.mapKeys f)) (bn.map (Key.map f))
        (fam.mapKeys f) (mem.mapKeys f)) := by
  unfold gnPuMimicVal; rg_gn

/-! ## Step 6: constructor models -/

def gnCtorModelBody (T : Key md) (lps : List LevelParam) (nP r : Nat)
    (mems : List (Mem md)) (fam : Family md) (c : ACtor md) : Expr md :=
  let nF := c.nF
  Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt nF nP ++
    (List.range nF).map fun i =>
      match c.kinds.getD i none with
      | some t' =>
        if t' ≥ r then
          let nT := c.teles.getD i 0
          mkLams (liftTele (teleDoms c i) i 0 (nF - i))
            (gnAppImpl lps nP (auxKey (implKey T) (.pack (mems.getD t' default).j)) (nF + nT) (gnFieldIdx fam c i (nF - i))
              [Expr.mkAppN (.bvar (nF - 1 - i + nT)) (varsAt 0 nT)])
        else .bvar (nF - 1 - i)
      | none => .bvar (nF - 1 - i))

theorem gnCtorModelBody_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP r : Nat) (mems : List (Mem md)) {fam : Family md} (hfam : fam.Good P)
    {c : ACtor md} (hcG : c.Good P) :
    RG P f (gnCtorModelBody T lps nP r mems fam c)
      (gnCtorModelBody (T.map f) lps nP r (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (c.mapKeys f)) := by
  unfold gnCtorModelBody; rg_gn

end Ix.Kernel.Frontend.InModel
