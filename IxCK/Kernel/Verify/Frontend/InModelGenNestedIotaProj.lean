module

public import IxCK.Kernel.Verify.Frontend.InModelGenNestedKit

@[expose] public section

/-!
# Nested-block parametricity: Steps 9–10 (iota theorems and projection artifacts)
-/

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

variable {md md' : Mode} {P : KeyScope md} {f : md.Id → md'.Id}

/-! ## Step 9: iota theorems -/

def gnIotaParts (lps : List LevelParam) (nP M n : Nat) (rlvls : List Level)
    (bn : List (Key md)) (recs : List (IndRecRec md)) (fam : Family md)
    (mem : Mem md) (rrName : Key md) (c : ACtor md) : Expr md × Expr md × Expr md :=
  let rn : Expr md → Expr md := Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
  let nF := c.nF
  let oP := nF + M + n
  let fields := (List.range nF).map fun i => Expr.bvar (nF - 1 - i)
  let prefixVars := varsAt (nF + M + n) nP ++ varsAt (nF + n) M ++ varsAt nF n
  let idxC := (c.idx.map rn).map (·.liftLooseBVars (M + n) nF)
  let ctorApp := match mem.real? with
    | some _ => Expr.mkAppN (constP (modelName c.cname) lps) (varsAt oP nP ++ fields)
    | none => Expr.mkAppN (.const c.cname c.clv) ((carrierAt fam mem oP [] true).getAppArgs.take mem.pins.length ++ fields)
  let α := Expr.mkAppN (.bvar (nF + n + (M - 1 - mem.tag))) (idxC ++ [ctorApp])
  let lhs := Expr.mkAppN (.const (modelName rrName) rlvls) (prefixVars ++ idxC ++ [ctorApp])
  let ihApp := fun (i : Nat) =>
    let t' := (c.kinds.getD i none).getD 0
    let rn' := modelName (recs.getD t' default).cv.name
    let idxI := (gnFieldIdxAt fam c i (M + n) (nF - i)).map rn
    mkLams ((liftTele (teleDoms c i) i (M + n) (nF - i)).map rn)
      (Expr.mkAppN (.const rn' rlvls) (liftAll (c.teles.getD i 0) prefixVars ++ idxI ++
        [Expr.mkAppN (.bvar (nF - 1 - i + c.teles.getD i 0)) (varsAt 0 (c.teles.getD i 0))]))
  let rhs := Expr.mkAppN (.bvar (nF + (n - 1 - c.J)))
    (fields ++ (List.range nF).filterMap fun i =>
      bif (c.kinds.getD i none).isSome then some (ihApp i) else none)
  (α, lhs, rhs)

theorem gnIotaParts_RG (hf : InjOn f P) (lps : List LevelParam) (nP M n : Nat)
    (rlvls : List Level) {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P)
    {rrName : Key md} (hrrN : rrName.Good P) {c : ACtor md} (hcG : c.Good P) :
    let p := gnIotaParts lps nP M n rlvls bn recs fam mem rrName c
    let p' := gnIotaParts lps nP M n rlvls (bn.map (Key.map f)) (recs.map (IndRecRec.mapKeys f))
      (fam.mapKeys f) (mem.mapKeys f) (rrName.map f) (c.mapKeys f)
    RG P f p.1 p'.1 ∧ RG P f p.2.1 p'.2.1 ∧ RG P f p.2.2 p'.2.2 := by
  dsimp only [gnIotaParts]
  refine ⟨?_, ?_, ?_⟩ <;> rg_gn

def gnIotaStmt (lps : List LevelParam) (nP M n : Nat) (ℓ : Level) (rlvls : List Level)
    (bn : List (Key md)) (prefixBsL : List (Expr md)) (recs : List (IndRecRec md))
    (fam : Family md) (mem : Mem md) (rrName : Key md) (c : ACtor md) : Expr md :=
  let (α, lhs, rhs) := gnIotaParts lps nP M n rlvls bn recs fam mem rrName c
  mkPis (prefixBsL ++ gnModelDoms bn c (M + n)) (mkEq ℓ α lhs rhs)

theorem gnIotaStmt_RG (hP : P.Pre) (hf : InjOn f P) (lps : List LevelParam) (nP M n : Nat)
    (ℓ : Level) (rlvls : List Level) {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {prefixBsL : List (Expr md)} (hpreG : Expr.GoodList P prefixBsL)
    {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P)
    {rrName : Key md} (hrrN : rrName.Good P) {c : ACtor md} (hcG : c.Good P) :
    RG P f (gnIotaStmt lps nP M n ℓ rlvls bn prefixBsL recs fam mem rrName c)
      (gnIotaStmt lps nP M n ℓ rlvls (bn.map (Key.map f)) (prefixBsL.map (Expr.mapKeys f))
        (recs.map (IndRecRec.mapKeys f)) (fam.mapKeys f) (mem.mapKeys f) (rrName.map f) (c.mapKeys f)) := by
  unfold gnIotaStmt
  obtain ⟨hα, hL, hR⟩ := gnIotaParts_RG hf lps nP M n rlvls hbnG hrD hfam hmemG hrrN hcG
  exact RG.pis (RGL.append (RGL.of_good hpreG) (RGL.gnModelDoms hf hbnG hcG (M + n))) (RG.eq hP hα hL hR)

def gnIotaProofEmpty (lps : List LevelParam) (nP M n : Nat) (ℓ : Level) (rlvls : List Level)
    (bn : List (Key md)) (recs : List (IndRecRec md)) (fam : Family md)
    (mem : Mem md) (rrName : Key md) (c : ACtor md) : Expr md :=
  let (α, lhs, _) := gnIotaParts lps nP M n rlvls bn recs fam mem rrName c
  mkRefl ℓ α lhs

theorem gnIotaProofEmpty_RG (hP : P.Pre) (hf : InjOn f P) (lps : List LevelParam) (nP M n : Nat)
    (ℓ : Level) (rlvls : List Level) {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P)
    {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P)
    {rrName : Key md} (hrrN : rrName.Good P) {c : ACtor md} (hcG : c.Good P) :
    RG P f (gnIotaProofEmpty lps nP M n ℓ rlvls bn recs fam mem rrName c)
      (gnIotaProofEmpty lps nP M n ℓ rlvls (bn.map (Key.map f)) (recs.map (IndRecRec.mapKeys f))
        (fam.mapKeys f) (mem.mapKeys f) (rrName.map f) (c.mapKeys f)) := by
  unfold gnIotaProofEmpty
  obtain ⟨hα, hL, -⟩ := gnIotaParts_RG hf lps nP M n rlvls hbnG hrD hfam hmemG hrrN hcG
  exact RG.refl hP hα hL

def gnIotaProofPacked (T : Key md) (lps rlps : List LevelParam) (nP r M n : Nat) (u ℓ : Level)
    (rlvls : List Level) (bn : List (Key md)) (ctorSorts : List (List (List Level)))
    (recs : List (IndRecRec md)) (mems : List (Mem md)) (fam : Family md)
    (mem : Mem md) (c : ACtor md) : Expr md :=
  let rn : Expr md → Expr md := Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
  let fieldSorts := fun (c : ACtor md) (i : Nat) => (ctorSorts.getD c.J []).getD i []
  let fieldLevel := fun (c : ACtor md) (i : Nat) => teleSort u (fieldSorts c i)
  let motVar := fun (o : Nat) (m : Nat) => Expr.bvar (o + n + (M - 1 - m))
  let minVar := fun (o : Nat) (J : Nat) => Expr.bvar (o + (n - 1 - J))
  let nF := c.nF
  let oP := nF + M + n
  let prefixVars := varsAt (nF + M + n) nP ++ varsAt (nF + n) M ++ varsAt nF n
  let idxC := (c.idx.map rn).map (·.liftLooseBVars (M + n) nF)
  let ihApp := fun (i : Nat) =>
    let t' := (c.kinds.getD i none).getD 0
    let rn' := modelName (recs.getD t' default).cv.name
    let idxI := (gnFieldIdxAt fam c i (M + n) (nF - i)).map rn
    mkLams ((liftTele (teleDoms c i) i (M + n) (nF - i)).map rn)
      (Expr.mkAppN (.const rn' rlvls) (liftAll (c.teles.getD i 0) prefixVars ++ idxI ++
        [Expr.mkAppN (.bvar (nF - 1 - i + c.teles.getD i 0)) (varsAt 0 (c.teles.getD i 0))]))
  let packed := (List.range nF).filter fun i =>
    match c.kinds.getD i none with | some t' => decide (t' ≥ r) | none => false
  let teleOf := fun (o' : Nat) (i : Nat) => liftTele (teleDoms c i) i (M + n) (nF - i + o')
  let idxOf := fun (o' : Nat) (i : Nat) =>
    ((gnFieldIdxAt fam c i (M + n) (nF - i)).map rn).map (·.liftLooseBVars o' (c.teles.getD i 0))
  let fAppOf := fun (o' : Nat) (i : Nat) =>
    Expr.mkAppN (.bvar (nF - 1 - i + o' + c.teles.getD i 0)) (varsAt 0 (c.teles.getD i 0))
  let uOf := fun (o' : Nat) (i : Nat) =>
    let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
    let nT := c.teles.getD i 0
    let idx := idxOf o' i
    mkLams (teleOf o' i)
      (gnAppImpl lps nP (auxKey (implKey T) (.unpack mem'.j)) (oP + o' + nT) idx
        [gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (oP + o' + nT) idx [fAppOf o' i]])
  let carrOf := fun (o' : Nat) (i : Nat) =>
    let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
    let nT := c.teles.getD i 0
    mkPis (teleOf o' i) (carrierAt fam mem' (oP + o' + nT) (idxOf o' i) true)
  let eOf := fun (o' : Nat) (i : Nat) =>
    let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
    let nT := c.teles.getD i 0
    let idx := idxOf o' i
    let cod := carrierAt fam mem' (oP + o' + nT) idx true
    let ptPf := gnAppImpl lps nP (auxKey (implKey T) (.unpackPack mem'.j)) (oP + o' + nT) idx [fAppOf o' i]
    mkFunextTele u (teleOf o' i) (fieldSorts c i) cod (uOf o' i)
      ((Expr.bvar (nF - 1 - i)).liftLooseBVars o' 0) ptPf
  let rOf := fun (o' : Nat) (i : Nat) =>
    let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
    let nT := c.teles.getD i 0
    let idx := idxOf o' i
    mkLams (teleOf o' i)
      (Expr.mkAppN (constP (auxKey (implKey T) .implRec) rlps) (liftAll (o' + nT) prefixVars ++
        [Expr.mkAppN (constP (tagCtorName T mem'.tag) lps) (varsAt (oP + o' + nT) nP ++ idx),
         gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (oP + o' + nT) idx [fAppOf o' i]]))
  let stmtAt := fun (o' : Nat) (zs : Nat → Option (Expr md)) (hs : Nat → Option (Expr md)) =>
    let zOf := fun (k : Nat) => (zs k).getD ((Expr.bvar (nF - 1 - k)).liftLooseBVars o' 0)
    let hOfk := fun (k : Nat) => (hs k).getD (eOf o' k)
    let fieldsG := (List.range nF).map fun i =>
      bif packed.contains i then zOf i else (Expr.bvar (nF - 1 - i)).liftLooseBVars o' 0
    let idxCG := liftAll o' idxC
    let ctorAppG := match mem.real? with
      | some _ => Expr.mkAppN (constP (modelName c.cname) lps) (varsAt (oP + o') nP ++ fieldsG)
      | none => Expr.mkAppN (.const c.cname c.clv) ((carrierAt fam mem (oP + o') [] true).getAppArgs.take mem.pins.length ++ fieldsG)
    let αG := Expr.mkAppN (motVar (nF + o') mem.tag) (idxCG ++ [ctorAppG])
    let rhsG := Expr.mkAppN (minVar (nF + o') c.J)
      (fieldsG ++ (List.range nF).filterMap fun i =>
        match c.kinds.getD i none with
        | some t' =>
          if t' ≥ r then
            let mem' := mems.getD t' default
            let nT := c.teles.getD i 0
            let idx := idxOf o' i
            some (mkRhsPacked ℓ u (fieldLevel c i) nT (teleOf o' i) idx
              (carrierAt fam mem' (oP + o' + nT) idx true) (carrOf o' i) (uOf o' i) (zOf i)
              (rOf o' i) (hOfk i) (motVar (nF + o' + nT + 2) mem'.tag))
          else some ((ihApp i).liftLooseBVars o' 0)
        | none => none)
    let X := Expr.mkAppN (minVar (nF + o') c.J)
      ((List.range nF).map (fun i => bif packed.contains i then uOf o' i else (Expr.bvar (nF - 1 - i)).liftLooseBVars o' 0) ++
       (List.range nF).filterMap fun i =>
         match c.kinds.getD i none with
         | some t' => if t' ≥ r then some (rOf o' i) else some ((ihApp i).liftLooseBVars o' 0)
         | none => none)
    let lhsG := match mem.real? with
      | some _ =>
        let packOf := fun (o'' : Nat) (i : Nat) (x : Expr md) =>
          let mem' := mems.getD ((c.kinds.getD i none).getD 0) default
          let nT := c.teles.getD i 0
          let idx := idxOf (o' + o'') i
          mkLams (teleOf (o' + o'') i)
            (gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (oP + o' + o'' + nT) idx
              [Expr.mkAppN (x.liftLooseBVars nT 0) (varsAt 0 nT)])
        let spineAt := fun (o'' : Nat) (args : List (Expr md)) =>
          Expr.mkAppN (constP (auxCtorName T c.mem c.jIn) lps) (varsAt (oP + o' + o'') nP ++ args)
        let motApp := fun (o'' : Nat) (args : List (Expr md)) =>
          Expr.mkAppN (motVar (nF + o' + o'') mem.tag) (liftAll o'' idxCG ++ [spineAt o'' args])
        genNested.goT mems fam ℓ fieldLevel (fun j => auxKey (implKey T) (.congrPack j))
          (gnAppImpl lps nP) c nF oP packed teleOf idxOf uOf carrOf o' zOf hOfk packOf motApp packed [] X
      | none =>
        let pinsAt := fun (o'' : Nat) => (carrierAt fam mem (oP + o' + o'') [] true).getAppArgs.take mem.pins.length
        let F := fun (o'' : Nat) (args : List (Expr md)) => Expr.mkAppN (.const c.cname c.clv) (pinsAt o'' ++ args)
        let ls := (List.range nF).map fun i => bif packed.contains i then uOf o' i else (Expr.bvar (nF - 1 - i)).liftLooseBVars o' 0
        let rs := fieldsG
        let moved := packed.map fun k => (k, hOfk k, carrOf o' k, fieldLevel c k)
        let carr := carrierAt fam mem (oP + o') idxCG true
        let chain := congrChain u carr F ls rs moved
        mkEqRec ℓ u carr (F 0 ls)
          (.lam carr
            (.lam (mkEq u (carr.liftLooseBVars 1 0) ((F 0 ls).liftLooseBVars 1 0) (.bvar 0))
              (Expr.mkAppN (motVar (nF + o' + 2) mem.tag) (liftAll 2 idxCG ++ [.bvar 1])) bm) bm)
          X (F 0 rs) chain
    (αG, lhsG, rhsG)
  genNested.nest ℓ fieldLevel c nF uOf carrOf eOf stmtAt packed 0 (fun _ => none) (fun _ => none)

theorem gnIotaProofPacked_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps rlps : List LevelParam) (nP r M n : Nat) (u ℓ : Level) (rlvls : List Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P) (ctorSorts : List (List (List Level)))
    {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmemG : mem.Good P)
    {c : ACtor md} (hcG : c.Good P) :
    RG P f (gnIotaProofPacked T lps rlps nP r M n u ℓ rlvls bn ctorSorts recs mems fam mem c)
      (gnIotaProofPacked (T.map f) lps rlps nP r M n u ℓ rlvls (bn.map (Key.map f)) ctorSorts
        (recs.map (IndRecRec.mapKeys f)) (mems.map (Mem.mapKeys f)) (fam.mapKeys f)
        (mem.mapKeys f) (c.mapKeys f)) := by
  unfold gnIotaProofPacked; rg_gn

/-! ## Step 10: projection artifacts -/

def gnMotP (T : Key md) (lps : List LevelParam) (nP : Nat) (u ℓi : Level)
    (mems : List (Mem md)) (fam : Family md) (fdom : Expr md) (m o : Nat) : Expr md :=
  gnDispatchMotive T lps nP u o ℓi fun o2 =>
    mems.map fun mem =>
      let sAt := fun (o' : Nat) => auxAt fam mem.tag o' (varsAt (o' - (o2 + mem.nIdx)) mem.nIdx)
      mkLams (gnIdxBsAt fam mem o2 ++ [sAt (o2 + mem.nIdx)])
        (bif mem.tag == m then fdom.liftLooseBVars o2 1 else .const punitName [ℓi])

theorem RG.gnMotP (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) (u ℓi : Level) {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {fam : Family md} (hfam : fam.Good P) {fdom : Expr md} (hfdomG : fdom.Good P) (m o : Nat) :
    RG P f (gnMotP T lps nP u ℓi mems fam fdom m o)
      (gnMotP (T.map f) lps nP u ℓi (mems.map (Mem.mapKeys f))
        (fam.mapKeys f) (fdom.mapKeys f) m o) := by
  unfold InModel.gnMotP
  refine RG.gnDispatchMotive hT lps nP u o ℓi ?_
  refine RGL.mapG hmG fun mem hmemG => ?_
  refine RG.lams (RGL.append (RGL.gnIdxBsAt hf hfam hmemG _) (RGL.cons (RG.aux hfam _ _ (RGL.vars _ _)) RGL.nil)) ?_
  simp only [Mem.mapKeys_tag]
  exact rel_cond (fun _ => RG.lift (RG.of_good hfdomG) _ 1)
    (fun _ => RG.const (k := punitName) rfl (hP _ (by decide)) rfl)

def gnMinorsP (T : Key md) (lps : List LevelParam) (nP r : Nat) (u ℓi : Level)
    (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md)
    (fdom : Expr md) (m i o : Nat) : List (Expr md) :=
  cs.map fun c' =>
    let nIh := gnNIhOf c'
    let fbs := gnSpecDoms fam c' o
    let ihbs := (List.range c'.nF).filterMap fun i' =>
      match c'.kinds.getD i' none with
      | some t' =>
        let k := gnIhPos c' i'
        let fo' := c'.nF + k
        some <| gnIhBinder T lps nP fam
          (fun d => gnMotP T lps nP u ℓi mems fam fdom m (o + fo' + d)) c' i' t' o fo'
      | none => none
    let fo := c'.nF + nIh
    let fieldVar := fun (i' : Nat) => Expr.bvar (nIh + c'.nF - 1 - i')
    let body := bif c'.mem == m then
        match c'.kinds.getD i none with
        | some t' =>
          if t' ≥ r then
            let nT := c'.teles.getD i 0
            mkLams (liftTele (teleDoms c' i) i o (fo - i))
              (gnAppImpl lps nP (auxKey (implKey T) (.unpack (mems.getD t' default).j)) (o + fo + nT) (gnFieldIdxAt fam c' i o (fo - i))
                [Expr.mkAppN (.bvar (nIh + c'.nF - 1 - i + nT)) (varsAt 0 nT)])
          else fieldVar i
        | none => fieldVar i
      else .const punitUnitName [ℓi]
    mkLams (fbs ++ ihbs) body

theorem RGL.gnMinorsP (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r : Nat) (u ℓi : Level)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) {fdom : Expr md} (hfdomG : fdom.Good P) (m i o : Nat) :
    RGL P f (gnMinorsP T lps nP r u ℓi mems cs fam fdom m i o)
      (gnMinorsP (T.map f) lps nP r u ℓi
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f)
        (fdom.mapKeys f) m i o) := by
  unfold InModel.gnMinorsP
  refine RGL.mapG hcsG fun c' hc'G => ?_
  refine RG.lams (RGL.append (RGL.gnSpecDoms hf hfam hc'G o) ?_) ?_
  · refine RGL.filterMap rfl fun i' _ => ?_
    simp only [ACtor.mapKeys_kinds]
    cases c'.kinds.getD i' none with
    | none => exact ORG.none
    | some t' =>
      exact ORG.some (RG.gnIhBinder hf hT lps nP hfam hc'G i' t' o (c'.nF + gnIhPos c' i')
        (RG.gnMotP hP hf hT lps nP u ℓi hmG hfam hfdomG m _))
  · rg_gn

def gnProjVal (T : Key md) (lps : List LevelParam) (nP r : Nat) (pbs : List (Expr md))
    (u ℓi : Level) (large : Bool)
    (mems : List (Mem md)) (cs : List (ACtor md)) (fam : Family md)
    (tName : Key md) (fdom : Expr md) (m i : Nat) : Expr md :=
  mkLams (pbs ++ [Expr.mkAppN (constP (modelName tName) lps) (varsAt 0 nP)])
    (Expr.mkAppN (.const (auxKey (auxName T) .recursor) ((bif large then [ℓi] else []) ++ lps.map .param))
      (varsAt 1 nP ++ [gnMotP T lps nP u ℓi mems fam fdom m 1] ++
       gnMinorsP T lps nP r u ℓi mems cs fam fdom m i 1 ++
       [Expr.mkAppN (constP (tagCtorName T m) lps) (varsAt 1 nP), .bvar 0]))

theorem gnProjVal_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r : Nat) {pbs : List (Expr md)} (hpbsG : Expr.GoodList P pbs)
    (u ℓi : Level) (large : Bool)
    {mems : List (Mem md)} (hmG : ∀ m ∈ mems, m.Good P)
    {cs : List (ACtor md)} (hcsG : ∀ c ∈ cs, c.Good P)
    {fam : Family md} (hfam : fam.Good P) {tName : Key md} (htn : tName.Good P)
    {fdom : Expr md} (hfdomG : fdom.Good P) (m i : Nat) :
    RG P f (gnProjVal T lps nP r pbs u ℓi large mems cs fam tName fdom m i)
      (gnProjVal (T.map f) lps nP r (pbs.map (Expr.mapKeys f)) u ℓi large
        (mems.map (Mem.mapKeys f)) (cs.map (ACtor.mapKeys f)) (fam.mapKeys f)
        (tName.map f) (fdom.mapKeys f) m i) := by
  unfold gnProjVal
  have hM := RG.gnMotP hP hf hT lps nP u ℓi hmG hfam hfdomG m 1
  have hMin := RGL.gnMinorsP hP hf hT lps nP r u ℓi hmG hcsG hfam hfdomG m i 1
  rg_gn

def gnProjStmt (lps : List LevelParam) (nP : Nat) (ℓi : Level) (cbsL : List (Expr md))
    (dom : Expr md) (tName : Key md) (c : ACtor md) (i : Nat) : Expr md :=
  let nF := c.nF
  let fields := (List.range nF).map fun l => Expr.bvar (nF - 1 - l)
  let slot := dom.liftLooseBVars (nF - i) 0
  let lhs := Expr.mkAppN (constP (projModelName tName i) lps)
    (varsAt nF nP ++ [Expr.mkAppN (constP (modelName c.cname) lps) (varsAt nF nP ++ fields)])
  mkPis cbsL (mkEq ℓi slot lhs (.bvar (nF - 1 - i)))

theorem gnProjStmt_RG (hP : P.Pre) (lps : List LevelParam) (nP : Nat) (ℓi : Level)
    {cbsL : List (Expr md)} (hcbsL : Expr.GoodList P cbsL)
    {dom : Expr md} (hdomG : dom.Good P) {tName : Key md} (htn : tName.Good P)
    {c : ACtor md} (hcG : c.Good P) (i : Nat) :
    RG P f (gnProjStmt lps nP ℓi cbsL dom tName c i)
      (gnProjStmt lps nP ℓi (cbsL.map (Expr.mapKeys f)) (dom.mapKeys f) (tName.map f) (c.mapKeys f) i) := by
  unfold gnProjStmt; rg_gn

def gnProjPf (T : Key md) (lps : List LevelParam) (nP r : Nat) (u ℓi : Level)
    (bn : List (Key md)) (ctorSorts : List (List (List Level))) (mems : List (Mem md))
    (fam : Family md) (dom : Expr md) (c : ACtor md) (i : Nat) : Expr md :=
  let fieldSorts := fun (c : ACtor md) (i : Nat) => (ctorSorts.getD c.J []).getD i []
  let rn : Expr md → Expr md := Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
  let nF := c.nF
  let slot := dom.liftLooseBVars (nF - i) 0
  match c.kinds.getD i none with
  | some t' =>
    if t' ≥ r then
      let mem' := mems.getD t' default
      let nT := c.teles.getD i 0
      let tele := liftTele (teleDoms c i) i 0 (nF - i)
      let idx := (gnFieldIdx fam c i (nF - i)).map rn
      let cod := carrierAt fam mem' (nF + nT) idx true
      let fApp := Expr.mkAppN (.bvar (nF - 1 - i + nT)) (varsAt 0 nT)
      let upF := mkLams tele
        (gnAppImpl lps nP (auxKey (implKey T) (.unpack mem'.j)) (nF + nT) idx
          [gnAppImpl lps nP (auxKey (implKey T) (.pack mem'.j)) (nF + nT) idx [fApp]])
      let ptPf := gnAppImpl lps nP (auxKey (implKey T) (.unpackPack mem'.j)) (nF + nT) idx [fApp]
      mkFunextTele u tele (fieldSorts c i) cod upF (.bvar (nF - 1 - i)) ptPf
    else mkRefl ℓi slot (.bvar (nF - 1 - i))
  | none => mkRefl ℓi slot (.bvar (nF - 1 - i))

theorem gnProjPf_RG (hP : P.Pre) (hf : InjOn f P) {T : Key md} (hT : T.Good P)
    (lps : List LevelParam) (nP r : Nat) (u ℓi : Level)
    {bn : List (Key md)} (hbnG : ∀ k ∈ bn, k.Good P) (ctorSorts : List (List (List Level)))
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P)
    {fam : Family md} (hfam : fam.Good P) {dom : Expr md} (hdomG : dom.Good P)
    {c : ACtor md} (hcG : c.Good P) (i : Nat) :
    RG P f (gnProjPf T lps nP r u ℓi bn ctorSorts mems fam dom c i)
      (gnProjPf (T.map f) lps nP r u ℓi (bn.map (Key.map f)) ctorSorts
        (mems.map (Mem.mapKeys f)) (fam.mapKeys f) (dom.mapKeys f) (c.mapKeys f) i) := by
  unfold gnProjPf; rg_gn

end Ix.Kernel.Frontend.InModel
