module

public import IxCK.Kernel.Verify.Frontend.InModelGenNestedKit

@[expose] public section

/-!
# Nested-block parametricity: Steps 7–8 (`_impl.rec` and recursor models)
-/

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

variable {md md' : Mode} {P : KeyScope md} {f : md.Id → md'.Id}

/-! ## Step 7: `_impl.rec` -/

def gnMotR (T : Key md) (lps : List LevelParam) (nP M n : Nat) (u ℓ : Level)
    (mems : List (Mem md)) (fam : Family md) (o : Nat) : Expr md :=
  let motVar := fun (o : Nat) (m : Nat) => Expr.bvar (o + n + (M - 1 - m))
  gnDispatchMotive T lps nP u (o + M + n) ℓ fun o2 =>
    let oo := o2 - M - n
    mems.map fun mem =>
      match mem.real? with
      | some m => motVar oo m
      | none =>
        let sAt := fun (o' : Nat) => auxAt fam mem.tag o' (varsAt (o' - (o2 + mem.nIdx)) mem.nIdx)
        mkLams (gnIdxBsAt fam mem o2 ++ [sAt (o2 + mem.nIdx)])
          (let o3 := o2 + mem.nIdx + 1
           Expr.mkAppN (motVar (oo + mem.nIdx + 1) mem.tag)
             (varsAt 1 mem.nIdx ++ [gnAppImpl lps nP (auxKey (implKey T) (.unpack mem.j)) o3 (varsAt 1 mem.nIdx) [.bvar 0]]))

theorem RG.gnMotR (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP M n : Nat) (u ℓ : Level) {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RG P f (gnMotR T lps nP M n u ℓ mems fam o)
      (gnMotR (T.map f) lps nP M n u ℓ (mems.map (Mem.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnMotR
  exact RG.gnDispatchMotive hT lps nP u (o + M + n) ℓ (by rg_gn)

def gnRecMinors (T : Key md) (lps : List LevelParam) (nP r M n : Nat) (u ℓ : Level)
    (ctorSorts : List (List (List Level))) (mems : List (Mem md)) (cs : List (ACtor md))
    (fam : Family md) (o : Nat) : List (Expr md) :=
  let fieldSorts := fun (c : ACtor md) (i : Nat) => (ctorSorts.getD c.J []).getD i []
  let fieldLevel := fun (c : ACtor md) (i : Nat) => teleSort u (fieldSorts c i)
  let motVar := fun (o : Nat) (m : Nat) => Expr.bvar (o + n + (M - 1 - m))
  let minVar := fun (o : Nat) (J : Nat) => Expr.bvar (o + (n - 1 - J))
  cs.map fun c =>
    let nIh := gnNIhOf c
    let oP := o + M + n
    let fbs := gnSpecDoms fam c oP
    let fo := c.nF + nIh
    let fieldVar := fun (i : Nat) => Expr.bvar (nIh + c.nF - 1 - i)
    let ihVar := fun (i : Nat) => Expr.bvar (nIh - 1 - gnIhPos c i)
    let ihbs := (List.range c.nF).filterMap fun i =>
      match c.kinds.getD i none with
      | some t =>
        let k := gnIhPos c i
        let fo' := c.nF + k
        some <| gnIhBinder T lps nP fam (fun d => gnMotR T lps nP M n u ℓ mems fam (o + fo' + d)) c i t oP fo'
      | none => none
    let unpacked := fun (i : Nat) =>
      match c.kinds.getD i none with
      | some t' =>
        if t' ≥ r then
          let nT := c.teles.getD i 0
          mkLams (liftTele (teleDoms c i) i oP (fo - i))
            (gnAppImpl lps nP (auxKey (implKey T) (.unpack (mems.getD t' default).j)) (oP + fo + nT) (gnFieldIdxAt fam c i oP (fo - i))
              [Expr.mkAppN (.bvar (nIh + c.nF - 1 - i + nT)) (varsAt 0 nT)])
        else fieldVar i
      | none => fieldVar i
    let X := Expr.mkAppN (minVar (o + fo) c.J)
      ((List.range c.nF).map unpacked ++ (List.range c.nF).filterMap fun i =>
        bif (c.kinds.getD i none).isSome then some (ihVar i) else none)
    let body := match (mems.getD c.mem default).real? with
      | none => X
      | some m =>
        let packed := (List.range c.nF).filter fun i =>
          match c.kinds.getD i none with | some t' => decide (t' ≥ r) | none => false
        let idxC := gnCtorIdxAt c oP nIh
        let spineAt := fun (o' : Nat) (args : List (Expr md)) =>
          Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (oP + fo + o') nP ++ args)
        let motApp := fun (o' : Nat) (args : List (Expr md)) =>
          Expr.mkAppN (motVar (o + fo + o') m) (liftAll o' idxC ++ [spineAt o' args])
        let packUnpackOf := fun (i : Nat) =>
          let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
          let nT := c.teles.getD i 0
          let tele := liftTele (teleDoms c i) i oP (fo - i)
          let idx := gnFieldIdxAt fam c i oP (fo - i)
          let fApp := Expr.mkAppN (.bvar (nIh + c.nF - 1 - i + nT)) (varsAt 0 nT)
          let cod := auxAt fam mem'.tag (oP + fo + nT) idx
          let pu := mkLams tele
            (gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (oP + fo + nT) idx
              [gnAppImpl lps nP (auxKey (implKey T) (.unpack mem'.j)) (oP + fo + nT) idx [fApp]])
          let ptPrf := gnAppImpl lps nP (auxKey (implKey T) (.packUnpack mem'.j)) (oP + fo + nT) idx [fApp]
          (pu,
           mkFunextTele u tele (fieldSorts c i) cod pu (fieldVar i) ptPrf,
           mkPis tele cod)
        genNested.go ℓ fieldLevel c fieldVar packed motApp packUnpackOf packed [] X
    mkLams (fbs ++ ihbs) body

theorem RGL.gnRecMinors (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r M n : Nat) (u ℓ : Level)
    (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) (o : Nat) :
    RGL P f (gnRecMinors T lps nP r M n u ℓ ctorSorts mems cs fam o)
      (gnRecMinors (T.map f) lps nP r M n u ℓ ctorSorts
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f) o) := by
  unfold InModel.gnRecMinors
  refine RGL.mapG hcsG fun c hcG => ?_
  refine RG.lams (RGL.append (RGL.gnSpecDoms hf hfam hcG (o + M + n)) ?_) ?_
  · refine RGL.filterMap rfl fun i _ => ?_
    simp only [ACtor.mapKeys_kinds]
    cases c.kinds.getD i none with
    | none => exact ORG.none
    | some t =>
      exact ORG.some (RG.gnIhBinder hf hT lps nP hfam hcG i t (o + M + n) (c.nF + gnIhPos c i)
        (RG.gnMotR hf hT lps nP M n u ℓ hmG hfam _))
  · rg_gn

def gnRecAllTy (T : Key md) (lps : List LevelParam) (nP M n : Nat) (u ℓ : Level)
    (prefixBsL : List (Expr md)) (mems : List (Mem md)) (fam : Family md) : Expr md :=
  mkPis (prefixBsL ++ [Expr.mkAppN (constP (tagName T) lps) (varsAt (M + n) nP),
      Expr.mkAppN (constP (auxName T) lps) (varsAt (M + n + 1) nP ++ [.bvar 0])])
    (Expr.mkAppN (gnMotR T lps nP M n u ℓ mems fam 2) [.bvar 1, .bvar 0])

theorem gnRecAllTy_RG (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP M n : Nat) (u ℓ : Level) {prefixBsL : List (Expr md)} (hpreG : Expr.GoodList P prefixBsL)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnRecAllTy T lps nP M n u ℓ prefixBsL mems fam)
      (gnRecAllTy (T.map f) lps nP M n u ℓ (prefixBsL.map (Expr.mapKeys f))
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnRecAllTy
  have hM := RG.gnMotR hf hT lps nP M n u ℓ hmG hfam 2
  rg_gn

def gnRecAllVal (T : Key md) (lps : List LevelParam) (nP r M n : Nat) (u ℓ : Level)
    (rlvls : List Level) (prefixBsL : List (Expr md)) (ctorSorts : List (List (List Level)))
    (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md) : Expr md :=
  mkLams prefixBsL
    (Expr.mkAppN (.const (auxKey (auxName T) .recursor) rlvls)
      (varsAt (M + n) nP ++ [gnMotR T lps nP M n u ℓ mems fam 0] ++
        gnRecMinors T lps nP r M n u ℓ ctorSorts mems cs fam 0))

theorem gnRecAllVal_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r M n : Nat) (u ℓ : Level) (rlvls : List Level)
    {prefixBsL : List (Expr md)} (hpreG : Expr.GoodList P prefixBsL)
    (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) :
    RG P f (gnRecAllVal T lps nP r M n u ℓ rlvls prefixBsL ctorSorts mems cs fam)
      (gnRecAllVal (T.map f) lps nP r M n u ℓ rlvls (prefixBsL.map (Expr.mapKeys f)) ctorSorts
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f)) := by
  unfold gnRecAllVal
  have hM := RG.gnMotR hf hT lps nP M n u ℓ hmG hfam 0
  have hMin := RGL.gnRecMinors hP hf hT lps nP r M n u ℓ ctorSorts hmG hcsG hfam 0
  rg_gn

/-! ## Step 8: recursor models -/

def gnRecModelBody (T : Key md) (lps rlps : List LevelParam) (nP M n : Nat) (u ℓ : Level)
    (fam : Family md) (mem : Mem md) : Expr md :=
  let motVar := fun (o : Nat) (m : Nat) => Expr.bvar (o + n + (M - 1 - m))
  let nI := mem.nIdx
  let e := nI + 1
  let prefixVars := varsAt (e + M + n) nP ++ varsAt (e + n) M ++ varsAt e n
  let tagApp := Expr.mkAppN (constP (tagCtorName T mem.tag) lps) (varsAt (e + M + n) nP ++ varsAt 1 nI)
  match mem.real? with
  | some _ => Expr.mkAppN (constP (auxKey (implKey T) .implRec) rlps) (prefixVars ++ [tagApp, .bvar 0])
  | none =>
    let idx := varsAt 1 nI
    let oP := e + M + n
    let packX := gnAppImpl lps nP (auxKey (implKey T) (.pack mem.j)) oP idx [.bvar 0]
    let carr := carrierAt fam mem oP idx true
    let inner := Expr.mkAppN (constP (auxKey (implKey T) .implRec) rlps) (prefixVars ++ [tagApp, packX])
    let up := gnAppImpl lps nP (auxKey (implKey T) (.unpack mem.j)) oP idx [packX]
    mkEqRec ℓ u carr up
      (.lam carr
        (.lam (mkEq u (carr.liftLooseBVars 1 0) (up.liftLooseBVars 1 0) (.bvar 0))
          (Expr.mkAppN (motVar (e + 2) mem.tag) (liftAll 2 idx ++ [.bvar 1])) bm) bm)
      inner (.bvar 0) (gnAppImpl lps nP (auxKey (implKey T) (.unpackPack mem.j)) oP idx [.bvar 0])

theorem gnRecModelBody_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps rlps : List LevelParam) (nP M n : Nat) (u ℓ : Level)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P) :
    RG P f (gnRecModelBody T lps rlps nP M n u ℓ fam mem)
      (gnRecModelBody (T.map f) lps rlps nP M n u ℓ (fam.mapKeys f) (mem.mapKeys f)) := by
  unfold gnRecModelBody; rg_gn

end Ix.Kernel.Frontend.InModel
