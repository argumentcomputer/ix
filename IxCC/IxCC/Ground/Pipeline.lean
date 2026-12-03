import Std.Data.HashSet
import IxCC.Src.Proof.NatMap
import IxCC.Lam.Erase.Proof.Correct
import IxCC.Recheck.Run
import IxCC.Recheck.Rc.Replay
import IxCC.Shape.Src.Hook
import IxCC.Shape.Src.Produce
import IxCC.Ground.ExtraCheck
import IxCC.Ground.Claim

/-!
# Production `Denotes`-free pipeline grounding check (`IxCC.Ground.Pipeline`)

The decidable pipeline grounding and combined grounding+shape decisions (`groundCheck`,
`groundCheckRecheck`, `groundCheckRc`, `shapeRootB`, `groundShapeCheck`, `groundShapeCheckP`,
`groundShapeCheckRc`, `tier1Check`), moved from `IxCCCorrect.{GroundCheck,Compose,GroundShape}`
into production so `IxCC.Compile`, `IxCC.Exe.CertShaped`, and `IxCC.Cli` run the exact same
grounding checker that `IxCCCorrect` proves `Admits ∧ LayoutIs ∧ Tier1 ∧ Tier2` for.

Imports neither `IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang)
open IxCC.Grounding

/-! ## The closure (a producer: the checks verify what it returns) -/

/-- The worklist of `reach`: at most `fuel` constants are expanded. -/
def reachGo (p : Program) : Nat → List CId → Std.HashSet CId → Array CId → Array CId
  | 0, _, _, sl => sl
  | _ + 1, [], _, sl => sl
  | fuel + 1, c :: todo, seen, sl =>
    let st := ((runTerms p c).flatMap constsOf).foldl
      (fun (st : Std.HashSet CId × Array CId × List CId) d =>
        if st.1.contains d then st else (st.1.insert d, st.2.1.push d, d :: st.2.2))
      (seen, sl, [])
    reachGo p fuel (todo ++ st.2.2.reverse) st.1 st.2.1

/-- The constants named by the terms SrcEval runs from `seeds`, in discovery order. -/
def reach (p : Program) (seeds : List CId) : List CId :=
  let seeds := seeds.eraseDups
  (reachGo p (p.size + seeds.length + 1) seeds
    (seeds.foldl (fun (s : Std.HashSet CId) c => s.insert c) {}) seeds.toArray).toList

/-- The constructors of the enumeration the root's declared type ends in (none at any other
result type). -/
def resultCtors (p : Program) (root : CId) : List CId :=
  match p.decl? root with
  | some d =>
    match (Src.Term.pis d.type).2 with
    | .const r [] => (enumCtors p r).getD []
    | _ => []
  | none => []

/-- **The closure the check runs on**, for one root. -/
def closureOf (p : Program) (root : CId) : List CId :=
  let pins := [p.known.boolTrue, p.known.boolFalse].filterMap id ++ resultCtors p root
  let sl := reach p (root :: pins.filter (· != root))
  let refs := (sl.flatMap fun c => match p.table.resolveOf c with
    | some (.word ..) => (p.runtimeRefs c).map (·.1)
    | _ => []).eraseDups
  sl ++ refs.filter (!sl.contains ·)

/-- The fuel of the instance walk. -/
def instFuel : Nat := 1000000

/-! ## What the check reads off the artifact -/

/-- The kernel key of a Src constant under the reading (`Nat`'s where the reading has none). -/
def keyMap (rd : Src.KernelFront.Reading) : CId → KKey :=
  fun c => (rd.key? c).getD Ix.Kernel.natName

/-- The kernel level parameters of a Src constant, as stored. -/
def lpsMap (env : KEnv) (κ : CId → KKey) : CId → List Nat := fun c =>
  match env.find? (κ c) with
  | some ci => ci.toConstantVal.levelParams
  | none => []

/-- The constant a root's declared type ends in. -/
def resConst (p : Program) (root : CId) : Option CId :=
  match p.decl? root with
  | some d =>
    match (Src.Term.pis d.type).2 with
    | .const r [] => some r
    | _ => none
  | none => none

/-- **The root's first-order result type**, read off its declaration. -/
def resTy (p : Program) (root : CId) : Option FoTy :=
  (resConst p root).map fun r => if some r = p.known.nat then FoTy.nat else FoTy.enum r

/-- The number of parameters the root declares. -/
def arityOf (p : Program) (root : CId) : Nat :=
  match p.decl? root with
  | some d => (Src.Term.pis d.type).1.length
  | none => 0

/-! ## The view on the result enumeration's constructors -/

/-- A root's view: the compiler's reading of a source observation at the root's readback type. -/
abbrev View := Option Obs → Option (Option Obs)

/-- The compiler's observation of a SrcEval value (`Lang.obs` of the checked source). -/
def obsOf (I : Lam.Erase.Input) (v : Value) : Option Obs :=
  (Lam.Erase.eraseVal I v).bind Lam.Erase.Proof.obsV

/-- The index the root's view gives the field-less value of constructor `c`. -/
def viewTag (I : Lam.Erase.Input) (view : View) (c : CId) : Option Nat :=
  match view (obsOf I (.con c [] [] [])) with
  | some (some (.ctor t [])) => some t
  | _ => none

theorem viewTag_some {I : Lam.Erase.Input} {view : View} {c : CId} {t : Nat}
    (h : viewTag I view c = some t) :
    view (obsOf I (.con c [] [] [])) = some (some (.ctor t [])) := by
  unfold viewTag at h
  split at h
  · rename_i t' heq
    cases h
    exact heq
  · cases h

/-- **The claim's constructor list**: the listed constructors' addresses, by the index the view
gives each. -/
def enumAddrs (p : Program) (I : Lam.Erase.Input) (view : View) (cs : List CId) :
    List Ixon.Address :=
  (List.range cs.length).filterMap fun t =>
    (cs.find? fun c => viewTag I view c == some t).map p.addr

/-- A declaration of `c` as a constructor of `D` with no parameter and no field puts `c` in `cs`. -/
def ctorOfB (D : CId) (cs : List CId) (c : CId) : Src.Decl → Bool
  | .ctor _ _ D' _ 0 0 _ => decide (D' = D → c ∈ cs)
  | _ => true

/-- Every constructor the program declares for `D` with no parameter and no field is in `cs`. -/
def ctorsListedB (p : Program) (D : CId) (cs : List CId) : Bool :=
  p.consts.toList.all fun x => ctorOfB D cs x.1 x.2.decl

theorem ctorsListed_sound {p : Program} {D : CId} {cs : List CId}
    (h : ctorsListedB p D cs = true) {c : CId} {s : Bool} {lv i : Nat} {ty : Term}
    (hd : p.decl? c = some (.ctor s lv D i 0 0 ty)) : c ∈ cs := by
  unfold Program.decl? Program.entry? at hd
  cases he : p.consts.get? c with
  | none => rw [he] at hd; cases hd
  | some e =>
    rw [he] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    have hm := IxCC.Src.NatMap.mem_toList he
    have h1 : ctorOfB D cs c e.decl = true := List.all_eq_true.mp h (c, e) hm
    rw [hd] at h1
    have h2 : decide (D = D → c ∈ cs) = true := h1
    exact of_decide_eq_true h2 rfl

/-- **The result part of the check.** -/
def resultOkB (p : Program) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (κ : CId → KKey) : FoTy → Bool
  | .nat => true
  | .enum D =>
    match enumCtors p D with
    | some cs =>
      decide ((enumAddrs p I view cs).length < 2 ^ 63) && ctorsListedB p D cs &&
        cs.all fun c => decide (I.lvls c = 0) &&
          match viewTag I view c with
          | some t => decide ((enumAddrs p I view cs)[t]? = some (p.addr c)) &&
              decide (key (p.addr c) = some (κ c))
          | none => false
    | none => false

/-- The claim's result type for a first-order result. -/
def resOf (p : Program) (I : Lam.Erase.Input) (view : View) : FoTy → ResTy
  | .nat => .nat
  | .enum D =>
    match enumCtors p D with
    | some cs => .enum (enumAddrs p I view cs)
    | none => .enum []

/-! ## The budget -/

/-- Whether the kernel terms in `todo` hold at most `fuel` nodes, counted as trees. -/
def kWithin : Nat → List KExpr → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | fuel + 1, e :: todo =>
    match e with
    | .app f a => kWithin fuel (f :: a :: todo)
    | .lam d b _ | .forallE d b _ => kWithin fuel (d :: b :: todo)
    | .letE t v b _ => kWithin fuel (t :: v :: b :: todo)
    | .proj _ _ e => kWithin fuel (e :: todo)
    | .fvar _ t => kWithin fuel (t :: todo)
    | _ => kWithin fuel todo

/-- The tree nodes the checks may walk: `2 ^ 24`. -/
def kBudget : Nat := 1 <<< 24

/-- The stored terms the checks read at a constant of the closure. -/
def storedTerms (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : List KExpr :=
  let own := match env.find? (κ c) with
    | some (.defnInfo cv v _) => [cv.type, v]
    | some (.thmInfo cv v) => [cv.type, v]
    | some (.recInfo cv _ _ rules) => cv.type :: rules.map (·.rhs)
    | some ci => [ci.toConstantVal.type]
    | none => []
  let thm := match p.table.resolveOf c with
    | some (.eqn thm _) | some (.csimp _ _ thm) | some (.word _ _ thm) =>
      match env.find? (κ thm) with
      | some ci => [ci.toConstantVal.type]
      | none => []
    | _ => []
  own ++ thm

/-- **The budget**: the stored terms of the closure are within `kBudget` tree nodes. -/
def budgetB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Bool :=
  kWithin kBudget (Sl.flatMap (storedTerms p env κ))

/-! ## The grounding decision -/

/-- **The pipeline's grounding decision** on root `root` of `src`. -/
def groundOkB (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) : Bool :=
  rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res &&
  groundCheckWPP src env' κ lpsOf ann Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSB src env' κ lpsOf ann Sl &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  resultOkB src I view key κ res

theorem groundOkB_sound {src : Program} {ann : Src.Relevance.Ann} {I : Lam.Erase.Input}
    {view : View} {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {res : FoTy} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)}
    (h : groundOkB src ann I view key target addr root res κ lpsOf Sl env' Inst = true) :
    rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res = true ∧
    groundCheckWPP src env' κ lpsOf ann Sl = true ∧ noCanonAB src env' κ Sl = true ∧
    litDefsB env' = true ∧ instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSB src env' κ lpsOf ann Sl = true ∧ addr = target ∧
    key target = some (κ root) ∧ resultOkB src I view key κ res = true := by
  simp only [groundOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **The first refusal, by name** (diagnostic: evaluated only when `groundOkB` is false). -/
def groundRefusal (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (walked : Bool) : String :=
  let args := List.replicate (arityOf src root) FoTy.nat
  let falseOf := fun (ps : List (String × Bool)) => ps.filterMap fun x => if x.2 then none else some x.1
  let parts : List (String × (Unit → Bool) × (Unit → String)) :=
    [("root", fun _ => rootCheck src env' κ Sl ann root args res,
        fun _ => ",".intercalate (falseOf (rootParts src env' κ Sl ann root args res))),
     ("check", fun _ => groundCheckWPP src env' κ lpsOf ann Sl,
        fun _ =>
          let bad := falseOf (checkPartsWP src env' κ lpsOf ann Sl)
          ",".intercalate (if bad.isEmpty then ["punitSort"] else bad)),
     ("noCanon", fun _ => noCanonAB src env' κ Sl, fun _ => ""),
     ("litDefs", fun _ => litDefsB env', fun _ => ""),
     ("instCheck", fun _ => instCheckB src env' κ lpsOf [root] Inst,
        fun _ => if walked then "" else "the instance walk ran out of fuel"),
     ("headRegime", fun _ => headRegimeSB src env' κ lpsOf ann Sl, fun _ => ""),
     ("target", fun _ => decide (addr = target) && decide (key target = some (κ root)),
        fun _ => if addr = target then "the reader's key for the target is not the reading's"
          else "root 0 is not the claimed address"),
     ("result", fun _ => resultOkB src I view key κ res, fun _ => "")]
  match parts.find? fun x => !x.2.1 () with
  | some (name, _, detail) =>
    let d := detail ()
    if d.isEmpty then name else s!"{name}: {d}"
  | none => "none"

/-- The claim's calling convention for a root the check accepts. -/
def abiOf (src : Program) (I : Lam.Erase.Input) (view : View) (root : CId) (res : FoTy) : Abi :=
  { params := List.replicate (arityOf src root) ArgTy.nat, result := resOf src I view res }

/-- **The pipeline's grounding check**: decides that the checked source agrees with the kernel's
reading of the admitted environment at `target`, returning the validated `Abi`. -/
def groundCheck (k : Src.KernelFront.Kernel) (src : Program) (checked : Src.Relevance.Checked)
    (ann : Src.Relevance.Ann) (view : View) (target : Ixon.Address) : Except String Abi :=
  match src.roots.head? with
  | none => .error "noRoot"
  | some (addr, root) =>
    match resTy src root with
    | none => .error "resultType: the root's declared type does not end in a constant"
    | some res =>
      let κ := keyMap k.rd
      let Sl := closureOf src root
      if budgetB src k.acc.env κ Sl then
        let lpsOf := lpsMap k.acc.env κ
        let env' := selEnv src k.acc.env κ Sl
        let walk := instWalk src [root] instFuel
        let Inst := walk.getD []
        let cx := k.acc.ctx
        let key : Ixon.Address → Option KKey :=
          fun a => (cx.keyAt (Src.KernelFront.kaddr a)).toOption
        let I := Lam.Erase.Input.ofProgram src checked
        if groundOkB src ann I view key target addr root res κ lpsOf Sl env' Inst then
          .ok (abiOf src I view root res)
        else
          .error (groundRefusal src ann I view key target addr root res κ lpsOf Sl env' Inst
            walk.isSome)
      else
        .error "budget: the kernel's stored terms of the root's closure exceed 2^24 tree nodes"

/-- **`groundCheck` on what `Recheck.run` checked** (immortal and zero-RC). -/
def groundCheckRecheck (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  groundCheck inp.kernel a.src a.checked c.relevance (a.front.view 0) target

/-- **`groundCheck` on what `RcReplay` checked** (plain-RC). -/
def groundCheckRc (inp : Recheck.Input) (c : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  groundCheck inp.kernel a.front.src a.front.checked c.base.relevance (a.front.view 0) target

/-! ## Combined grounding + shape check (`groundShapeCheck`, `groundShapeCheckRc`, `tier1Check`) -/

/-- **The shape side of the combined check** at root `root` of `n` parameters and first-order
result type `res`. -/
def shapeRootB (src : Program) (sc : SrcShape.Cert) (root : CId) (n : Nat) : FoTy → Bool
  | .nat =>
    decide ((root, ([] : Levels), Shape.arrows (List.replicate n .nat) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src root = some .nat)
  | .enum D =>
    decide ((root, ([] : Levels), Shape.arrows (List.replicate n .nat) (.enum D)) ∈ sc.insts) &&
      (SrcShape.lookupEnum sc.enums D).isSome

/-- **The pipeline grounding check with the shape check (immortal / zero-RC)**:
`groundCheckRecheck` then `SrcShape.certOk` and `shapeRootB` at root 0. -/
def groundShapeCheck (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) (target : Ixon.Address) : Except String Abi :=
  match groundCheckRecheck inp c a target with
  | .error e => .error e
  | .ok abi =>
    match a.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy a.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk a.src sc then
          if shapeRootB a.src sc root (arityOf a.src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- The same, with the certificate the untrusted producer proposes for root 0 (at most 4000
steps). -/
def groundShapeCheckP (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (target : Ixon.Address) : Except String Abi :=
  match a.src.roots.head? with
  | none => .error "noRoot"
  | some (_, root) =>
    let sc := SrcShape.Produce.produce a.src root 400 4000
    if sc.insts.length < 4000 then groundShapeCheck inp c a sc target
    else .error "shape: the producer did not converge (4000 instances)"

/-- **The pipeline grounding check with the shape check (plain-RC)**:
`groundCheckRc` then `SrcShape.certOk` and `shapeRootB` at root 0 on `rc.front.src`. -/
def groundShapeCheckRc (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (rc : Recheck.RcReplay.Artifact) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  match groundCheckRc inp c rc target with
  | .error e => .error e
  | .ok abi =>
    match rc.front.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match resTy rc.front.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk rc.front.src sc then
          if shapeRootB rc.front.src sc root (arityOf rc.front.src root) res then .ok abi
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- **The tier-1 check**: the committed environment the checker ingested has the claim's root and
role table, and the combined check accepts the claim's target at the claim's calling convention. -/
def tier1Check (claim : Claim) (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) : Bool :=
  decide (inp.env.root = claim.env) && decide (inp.env.bindingAddress = some claim.roleTable) &&
    match groundShapeCheck inp c a sc claim.target with
    | .ok abi => decide (abi = claim.abi)
    | .error _ => false

end IxCC.Correct
