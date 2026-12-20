module

public import IxCK.Kernel.Verify.BlockFastTail
public import IxCK.Kernel.Checker.BlockFastGate

public section

/-!
# The pass gate's first-order copy equals the gate

`gatePassFO_eq`: `gatePassFO recs? natOps (mkTrieOfEnv env₁) block p rd sortsss nfs`
(`IxCK/Kernel/Checker/BlockFastGate.lean`) is `gatePass recs? (blockFastOps natOps) block q` at
the pass record `q` with those fields.  The copies of the Gate functions equal the functions at
the view `gateContainerViewFO trie names`, which is `gateContainerView env.find? names` wherever
`EnvAgree trie 0 env`.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-- Splits the `match`es and `if`s of both sides one at a time, rewriting with each branch's
hypotheses. -/
local macro "gsplit" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (split <;> try simp_all only [Option.bind_eq_bind, Option.bind_some, Option.bind_none,
        Option.pure_def, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte])))

/-! ## The environment's inductive types -/

theorem gateCtorTypesFO_gen {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (F : Key md → Option (Expr md))
    (hF : ∀ c, F c = match env.find? c with
      | some (.ctorInfo cvC _ _) => some cvC.type
      | _ => none) :
    ∀ cs, gateCtorTypesFO trie cs = cs.mapM F
  | [] => rfl
  | c :: cs => by
    rw [gateCtorTypesFO, List.mapM_cons, hF, hag, gateCtorTypesFO_gen hag F hF cs]
    rcases env.find? c with _ | ci
    · rfl
    cases ci <;> try rfl
    cases cs.mapM F <;> rfl

theorem gateMembersFO_gen {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (F : Key md → Option (ContainerMember md))
    (hF : ∀ J, F J = match env.find? J with
      | some (.indInfo cvJ capsJ) =>
        match gateCtorTypesFO trie capsJ.ctors with
        | some cts => some { key := J, type := cvJ.type, ctorTypes := cts }
        | none => none
      | _ => none) :
    ∀ Js, gateMembersFO trie Js = Js.mapM F
  | [] => rfl
  | J :: Js => by
    rw [gateMembersFO, List.mapM_cons, hF, hag, gateMembersFO_gen hag F hF Js]
    rcases env.find? J with _ | ci
    · rfl
    cases ci <;> try rfl
    dsimp only
    rcases gateCtorTypesFO trie _ with _ | cts
    · rfl
    cases Js.mapM F <;> rfl

theorem gateContainerViewFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env)
    (names : List (Key md)) :
    gateContainerViewFO trie names = gateContainerView env.find? names := by
  funext I
  unfold gateContainerViewFO gateContainerView
  split
  · rfl
  rw [hag]
  rcases env.find? I with _ | ci
  · rfl
  cases ci <;> try rfl
  dsimp only
  split
  · rfl
  rw [← gateMembersFO_gen hag _ ?hF]
  · rcases gateMembersFO trie _ with _ | _ <;> rfl
  case hF =>
    intro J
    rcases env.find? J with _ | ci
    · rfl
    cases ci <;> try rfl
    dsimp only
    rw [← gateCtorTypesFO_gen hag _ ?hG]
    · rcases gateCtorTypesFO trie _ with _ | _ <;> rfl
    case hG =>
      intro c
      rcases env.find? c with _ | ci
      · rfl
      cases ci <;> rfl

/-! ## G3 -/

theorem nestedAppFO_eq (names : List (Key md)) (trie : FinalTrie md) (e : Expr md) :
    nestedAppFO names trie e = nestedApp? names (gateContainerViewFO trie names) e := by
  unfold nestedAppFO nestedApp?
  gsplit

theorem scanFO_eq (names : List (Key md)) (trie : FinalTrie md) :
    ∀ (e : Expr md) (d : Nat) (aux : List (AuxType md)),
      scanFO names trie d e aux = scan names (gateContainerViewFO trie names) d e aux := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d aux
    rw [scanFO, scan, nestedAppFO_eq]
    simp only [ihf, iha]
    gsplit
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro d aux
    rw [scanFO, scan]
    simp only [iht, ihb]
    gsplit
  | letE t v b _ iht ihv ihb =>
    intro d aux
    rw [scanFO, scan]
    simp only [iht, ihv, ihb]
    gsplit
  | proj _ _ x ih =>
    intro d aux
    rw [scanFO, scan, ih]
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d aux
    rw [scanFO, scan]

theorem scanAllFO_eq (names : List (Key md)) (trie : FinalTrie md) :
    ∀ (bs : List (Expr md)) (aux : List (AuxType md)),
      scanAllFO names trie bs aux = scanAll names (gateContainerViewFO trie names) bs aux
  | [], _ => rfl
  | b :: bs, aux => by
    rw [scanAllFO, scanAll, scanFO_eq]
    simp only [scanAllFO_eq names trie bs]
    gsplit

theorem auxLoopFO_eq (names : List (Key md)) (trie : FinalTrie md) (cap : Nat) :
    ∀ (fuel i : Nat) (aux : List (AuxType md)),
      auxLoopFO names trie cap fuel i aux = auxLoop names (gateContainerViewFO trie names) cap fuel i aux
  | 0, _, _ => rfl
  | fuel + 1, i, aux => by
    rw [auxLoopFO, auxLoop]
    simp only [scanAllFO_eq, auxLoopFO_eq names trie cap fuel]
    gsplit

theorem auxListFO_eq (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (trie : FinalTrie md) (cap : Nat) :
    auxListFO names nP memberCtors trie cap =
      auxList names nP memberCtors (gateContainerViewFO trie names) cap := by
  unfold auxListFO auxList
  simp only [scanAllFO_eq, auxLoopFO_eq]
  gsplit

theorem inputClassesGoFO_eq (names : List (Key md)) (trie : FinalTrie md) (nP k : Nat) :
    ∀ (n j : Nat) (e : Expr md),
      inputClassesGoFO names trie nP k n j e =
        inputClassesGo names (gateContainerViewFO trie names) nP k n j e
  | 0, _, _ => rfl
  | n + 1, j, e => by
    cases e with
    | forallE motiveTy rest _ =>
      rw [inputClassesGoFO, inputClassesGo]
      simp only [inputClassesGoFO_eq names trie nP k n]
      rcases motiveMajor motiveTy with _ | ⟨major, off⟩
      · rfl
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases hj : j < k
      · simp only [hj, ↓reduceIte, Option.pure_def, Option.bind_some]
        rcases classOfMajor nP (nP + j + off) nP major with _ | c
        · rfl
        simp only [Option.bind_some]
      · simp only [hj, ↓reduceIte]
        cases appHead major <;> try rfl
        dsimp only
        rcases gateContainerViewFO trie names _ with _ | view
        · rfl
        simp only [Option.map_some, Option.bind_some]
        rcases classOfMajor nP (nP + j + off) view.nParams major with _ | c
        · rfl
        simp only [Option.bind_some]
        rcases inputClassesGo names (gateContainerViewFO trie names) nP k n (j + 1) rest
          with _ | _ <;> rfl
    | _ => rfl

theorem inputClassesFO_eq (names : List (Key md)) (trie : FinalTrie md) (nP nM : Nat)
    (recType : Expr md) :
    inputClassesFO names trie nP nM recType =
      inputClasses names (gateContainerViewFO trie names) nP nM recType := by
  unfold inputClassesFO inputClasses
  simp only [inputClassesGoFO_eq]
  rcases stripPiN nP recType with _ | _ <;> rfl

theorem auxClassesFO_eq (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (trie : FinalTrie md) (nM : Nat) (recType : Expr md) :
    auxClassesFO names nP memberCtors trie nM recType =
      auxClasses names nP memberCtors (gateContainerViewFO trie names) nM recType := by
  unfold auxClassesFO auxClasses
  simp only [inputClassesFO_eq, auxListFO_eq]
  gsplit

/-! ## G4's rewriting -/

theorem lowerAllFO_eq (d : Nat) : ∀ ds : List (Expr md), lowerAllFO d ds = ds.map (Expr.lowerBVars d 0)
  | [] => rfl
  | e :: es => by rw [lowerAllFO, lowerAllFO_eq d es, List.map_cons]

theorem rewriteNestedFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) :
    ∀ (e : Expr md) (d : Nat),
      rewriteNestedFO names trie nLvls nP aux auxKeys d e =
        rewriteNested names (gateContainerViewFO trie names) nLvls nP aux auxKeys d e := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d
    rw [rewriteNestedFO, rewriteNested, nestedAppFO_eq]
    simp only [ihf, iha, lowerAllFO_eq]
    gsplit
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro d
    rw [rewriteNestedFO, rewriteNested]
    simp only [iht, ihb]
    gsplit
  | letE t v b _ iht ihv ihb =>
    intro d
    rw [rewriteNestedFO, rewriteNested]
    simp only [iht, ihv, ihb]
    gsplit
  | proj _ _ x ih =>
    intro d
    rw [rewriteNestedFO, rewriteNested, ih]
    gsplit
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d
    rw [rewriteNestedFO, rewriteNested]

theorem auxRewriteFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) (ctorType : Expr md) :
    auxRewriteFO names trie nLvls nP aux auxKeys ctorType =
      auxRewrite names (gateContainerViewFO trie names) nLvls nP aux auxKeys ctorType := by
  unfold auxRewriteFO auxRewrite
  simp only [rewriteNestedFO_eq]
  gsplit

/-! ## G7 -/

theorem recsAtClassesFO_eq (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (trie : FinalTrie md) :
    ∀ (j : Nat) (rs : List (Expr md)),
      recsAtClassesFO names nP prefixLen aux trie j rs =
        recsAtClasses names nP prefixLen aux (gateContainerViewFO trie names) j rs
  | _, [] => rfl
  | j, r :: rs => by
    rw [recsAtClassesFO, recsAtClasses]
    simp only [recsAtClassesFO_eq names nP prefixLen aux trie (j + 1) rs]
    gsplit

theorem oneRecPerClassFO_eq (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (trie : FinalTrie md) (recTypes : List (Expr md)) :
    oneRecPerClassFO names nP prefixLen aux trie recTypes =
      oneRecPerClass names nP prefixLen aux (gateContainerViewFO trie names) recTypes := by
  unfold oneRecPerClassFO oneRecPerClass
  simp only [recsAtClassesFO_eq]
  gsplit

/-! ## The `let` placement -/

theorem membersHaveLetFO_eq : ∀ ms : List (MemberShape md),
    membersHaveLetFO ms = ms.any fun ms => gateHasLet ms.cvT.type
  | [] => rfl
  | m :: rest => by rw [membersHaveLetFO, membersHaveLetFO_eq rest, List.any_cons]

theorem exprsHaveLetFO_eq : ∀ es : List (Expr md), exprsHaveLetFO es = es.any gateHasLet
  | [] => rfl
  | e :: rest => by rw [exprsHaveLetFO, exprsHaveLetFO_eq rest, List.any_cons]

theorem auxHasLetFO_eq : ∀ aux : List (AuxType md),
    auxHasLetFO aux = aux.any fun a => gateHasLet a.type || a.ctorBodies.any gateHasLet
  | [] => rfl
  | a :: rest => by rw [auxHasLetFO, auxHasLetFO_eq rest, List.any_cons, exprsHaveLetFO_eq]

theorem membersLetFreeFO_eq : ∀ ms : List (MemberShape md),
    membersLetFreeFO ms = ms.all fun ms => !gateHasLet ms.cvT.type
  | [] => rfl
  | m :: rest => by rw [membersLetFreeFO, membersLetFreeFO_eq rest, List.all_cons]

theorem domsMemberFreeFO_eq (names : List (Key md)) : ∀ bs : List (Expr md × BinderMeta),
    domsMemberFreeFO names bs = bs.all fun (d, _) => !occConst names d
  | [] => rfl
  | (d, m) :: rest => by rw [domsMemberFreeFO, domsMemberFreeFO_eq names rest, List.all_cons]

theorem ctorsLetsPlacedFO_gen (names : List (Key md)) (nP : Nat)
    (F : ConstantVal md × Nat → Bool)
    (hF : ∀ cv nF, F (cv, nF) = if gateHasLet cv.type then
      match cv.type.stripPis (nP + nF) with
      | some (bs, res) => !gateHasLet res && domsMemberFreeFO names (bs.drop nP)
      | none => false
    else true) :
    ∀ cs : List (ConstantVal md × Nat), ctorsLetsPlacedFO names nP cs = cs.all F
  | [] => rfl
  | (cv, nF) :: rest => by
    rw [ctorsLetsPlacedFO, ctorsLetsPlacedFO_gen names nP F hF rest, List.all_cons, hF]
    gsplit

theorem gateLetsPlacedFO_eq (names : List (Key md)) (p : BlockParts md) :
    gateLetsPlacedFO names p = gateLetsPlaced names p := by
  unfold gateLetsPlacedFO gateLetsPlaced BlockShape.allCtors
  rw [List.all_flatten, List.all_map]
  have hc : ∀ ms : List (MemberShape md), membersCtorsLetsPlacedFO names p.nP ms =
      ms.all (fun m => m.ctors.all fun (cv, nF) =>
        if gateHasLet cv.type then
          match cv.type.stripPis (p.nP + nF) with
          | some (bs, res) => !gateHasLet res && (bs.drop p.nP).all (fun (d, _) => !occConst names d)
          | none => false
        else true) := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m rest ih =>
      rw [membersCtorsLetsPlacedFO, ih, List.all_cons, ctorsLetsPlacedFO_gen names p.nP _ ?hF]
      intro cv nF
      simp only [domsMemberFreeFO_eq]
      gsplit
  rw [hc]
  simp only [membersLetFreeFO_eq]
  gsplit

theorem gateLetsDeclineFO_eq (names : List (Key md)) (p : BlockParts md)
    (memberCtors : List (Expr md)) (aux : List (AuxType md)) :
    gateLetsDeclineFO names p memberCtors aux = gateLetsDecline names p memberCtors aux := by
  unfold gateLetsDeclineFO gateLetsDecline
  rw [membersHaveLetFO_eq, exprsHaveLetFO_eq, auxHasLetFO_eq, gateLetsPlacedFO_eq]

/-! ## G1's records -/

theorem indsTiedFO_eq : ∀ (is : List IndRecord) (ms : List (MemberShape md)),
    indsTiedFO is ms = (is.zip ms).all (fun (i, ms) => i.lvls == ms.cvT.levelParams.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | i :: is, m :: ms => by rw [indsTiedFO, indsTiedFO_eq is ms, List.zip_cons_cons, List.all_cons]

theorem ctorTysTiedFO_eq : ∀ (crs : List (CtorRecord md)) (cs : List (ConstantVal md × Nat)),
    ctorTysTiedFO crs cs = (crs.zip cs).all fun (cr, c) => cr.type == c.1.type
  | [], _ => rfl
  | _ :: _, [] => rfl
  | cr :: crs, c :: cs => by
    rw [ctorTysTiedFO, exprEqFO_eq, ctorTysTiedFO_eq crs cs, List.zip_cons_cons, List.all_cons]

theorem ctorsTiedFO_eq : ∀ (crss : List (List (CtorRecord md))) (ms : List (MemberShape md)),
    ctorsTiedFO crss ms = (crss.zip ms).all (fun (crs, ms) =>
      crs.length == ms.ctors.length &&
      (crs.zip ms.ctors).all fun (cr, c) => cr.type == c.1.type)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | crs :: crss, m :: ms => by
    rw [ctorsTiedFO, ctorsTiedFO_eq crss ms, List.zip_cons_cons, List.all_cons, ctorTysTiedFO_eq]

theorem ctorsFlatTiedFO_eq : ∀ (crs : List (CtorRecord md)) (cs : List (ConstantVal md × Nat × Nat)),
    ctorsFlatTiedFO crs cs = (crs.zip cs).all (fun (cr, cv, nPc, nF) =>
      cr.lvls == cv.levelParams.length && cr.params == nPc && cr.fields == nF)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | cr :: crs, (cv, nPc, nF) :: cs => by
    rw [ctorsFlatTiedFO, ctorsFlatTiedFO_eq crs cs, List.zip_cons_cons, List.all_cons]

theorem ruleNFieldsFO_eq : ∀ rules : List (RecRule md), ruleNFieldsFO rules = rules.map (·.nfields)
  | [] => rfl
  | r :: rest => by rw [ruleNFieldsFO, ruleNFieldsFO_eq rest, List.map_cons]

theorem recsTiedFO_eq : ∀ (rrs : List RecRecord)
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
    recsTiedFO rrs rs = (rrs.zip rs).all fun (rr, cv, mI, rP, rules) =>
      rr.lvls == cv.levelParams.length &&
      rr.params + rr.motives + rr.minors == rP &&
      rP + rr.indices == mI &&
      rr.ruleFields == rules.map (·.nfields)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | rr :: rrs, (cv, mI, rP, rules) :: rs => by
    rw [recsTiedFO, recsTiedFO_eq rrs rs, List.zip_cons_cons, List.all_cons, ruleNFieldsFO_eq]

theorem gateRecordsTiedFO_eq (r : BlockRecords md) (members : List (MemberShape md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    gateRecordsTiedFO r members cs rs = gateRecordsTied r members cs rs := by
  unfold gateRecordsTiedFO gateRecordsTied
  rw [indsTiedFO_eq, ctorsTiedFO_eq, ctorsFlatTiedFO_eq, recsTiedFO_eq]

/-! ## Reads off the block -/

theorem recTypesFO_eq : ∀ rs : List (RecShape md), recTypesFO rs = rs.map (·.cvR.type)
  | [] => rfl
  | r :: rest => by rw [recTypesFO, recTypesFO_eq rest, List.map_cons]

theorem auxCtorCountFO_eq : ∀ aux : List (AuxType md),
    auxCtorCountFO aux = (aux.map (·.ctorBodies.length)).sum
  | [] => rfl
  | a :: rest => by rw [auxCtorCountFO, auxCtorCountFO_eq rest, List.map_cons, List.sum_cons]

theorem piCountsFO_eq : ∀ es : List (Expr md), piCountsFO es = es.map piCount
  | [] => rfl
  | e :: rest => by rw [piCountsFO, piCountsFO_eq rest, List.map_cons]

theorem auxCtorFieldsFO_eq : ∀ aux : List (AuxType md), auxCtorFieldsFO aux = aux.map (·.ctorFields)
  | [] => rfl
  | a :: rest => by
    rw [auxCtorFieldsFO, auxCtorFieldsFO_eq rest, List.map_cons, piCountsFO_eq]
    rfl

theorem memberIdxFO_eq : ∀ ms : List (MemberShape md), memberIdxFO ms = ms.map (·.nIdx)
  | [] => rfl
  | m :: rest => by rw [memberIdxFO, memberIdxFO_eq rest, List.map_cons]

theorem headSortsFO_eq (sortsss : List (List (List Level))) :
    headSortsFO sortsss = (sortsss.head?.bind (·.head?)).getD [] := by
  rcases sortsss with _ | ⟨_ | ⟨s, _⟩, _⟩ <;> rfl

theorem auxKeysFO_eq (n0 : Key md) : ∀ (i n : Nat),
    auxKeysFO n0 i n = (List.range' i n).map (gateAuxKey n0)
  | _, 0 => rfl
  | i, n + 1 => by rw [auxKeysFO, auxKeysFO_eq n0 (i + 1) n, List.range'_succ, List.map_cons]

theorem auxKeysFreshFO_eq {trie : FinalTrie md} {env : Env md} (hag : EnvAgree trie 0 env) :
    ∀ keys : List (Key md), auxKeysFreshFO trie keys = keys.all fun key => (env.find? key).isNone
  | [] => rfl
  | key :: rest => by rw [auxKeysFreshFO, auxKeysFreshFO_eq hag rest, List.all_cons, hag]

theorem auxAxiomsFO_eq (lps : List LevelParam) (t0 : Expr md) (nP : Nat) :
    ∀ (aux : List (AuxType md)) (keys : List (Key md)),
      auxAxiomsFO lps t0 nP aux keys = (aux.zip keys).map (fun (a, key) =>
        .axiomInfo ⟨key, lps, rewrapParams t0 a.type nP⟩)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, key :: keys => by
    rw [auxAxiomsFO, auxAxiomsFO_eq lps t0 nP as keys, List.zip_cons_cons, List.map_cons]

theorem classCountFO_eq (rd : ClassRead md) : classCountFO rd.slots = rd.classes.length := by
  unfold ClassRead.classes
  induction rd.slots with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | motive _ => rw [classCountFO, ih]; simp only [List.filterMap_cons, List.length_cons]
    | minor _ _ _ => rw [classCountFO, ih]; simp only [List.filterMap_cons]

theorem minorIHsFO_eq (rd : ClassRead md) (c : Nat) : minorIHsFO c rd.slots = gateMinorIHs rd c := by
  unfold gateMinorIHs
  induction rd.slots with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | motive _ => rw [minorIHsFO, ih, List.filterMap_cons_none rfl]
    | minor cls _ ihs =>
      rw [minorIHsFO, List.filterMap_cons]
      by_cases h : (cls == c) = true
      · simp only [h, ↓reduceIte, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]

theorem minorIHssFO_eq (rd : ClassRead md) : ∀ (i n : Nat),
    minorIHssFO rd.slots i n = (List.range' i n).map (gateMinorIHs rd)
  | _, 0 => rfl
  | i, n + 1 => by
    rw [minorIHssFO, minorIHssFO_eq rd (i + 1) n, List.range'_succ, List.map_cons, minorIHsFO_eq]

/-! ## The verdicts -/

theorem gateExcept_silent {α : Type} (s : String) (x : Except Verdict α) :
    (gateExcept s x : SilentM md α) = match x with
      | .ok a => .ok a
      | .error _ => .error () := by
  cases x with
  | ok a => rfl
  | error v => cases v <;> rfl

theorem gateVerdict_bind {β : Type} (s : String) (v : Verdict) (f : Unit → SilentM md β) :
    (gateVerdict s v >>= f : SilentM md β) = match v with
      | .ok => f ()
      | .reject _ => .error ()
      | .decline _ => .error () := by
  cases v <;> rfl

/-! ## The core calls -/

theorem gateVerdict_ok (s : String) : (gateVerdict s .ok : SilentM md Unit) = .ok () := rfl

theorem gateWhnfPisFO_eq (natOps : Bool) (env : Env md) : ∀ (fuel d : Nat) (e : Expr md),
    gateWhnfPisFO natOps (mkTrieOfEnv env) fuel d e =
      gateWhnfPis (fastOpsSilentNat natOps fastCheckFuel false) env fuel d e
  | 0, _, _ => rfl
  | fuel + 1, d, e => by
    rw [gateWhnfPisFO, gateWhnfPis, fo_whnf natOps, silentM_bind_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e with
    | error u => cases u; rfl
    | ok t =>
      dsimp only
      cases t <;> try rfl
      dsimp only
      rw [gateWhnfPisFO_eq natOps env fuel, silentM_bind_eq]
      rcases gateWhnfPis (fastOpsSilentNat natOps fastCheckFuel false) env fuel _ _ with u | _
      · cases u; rfl
      · rfl

theorem auxIdxFO_eq (natOps : Bool) (env : Env md) (nP : Nat) (psr : List (Expr md)) :
    ∀ aux : List (AuxType md),
      auxIdxFO natOps (mkTrieOfEnv env) nP psr aux =
        aux.mapM fun a => gateWhnfPis (fastOpsSilentNat natOps fastCheckFuel false) env gateFuel nP
          (a.type.instantiateList psr)
  | [] => rfl
  | a :: rest => by
    rw [auxIdxFO, List.mapM_cons, gateWhnfPisFO_eq, silentM_bind_eq]
    rcases gateWhnfPis (fastOpsSilentNat natOps fastCheckFuel false) env gateFuel nP
      (a.type.instantiateList psr) with u | _
    · cases u; rfl
    dsimp only
    rw [auxIdxFO_eq natOps env nP psr rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem gatePositiveFO_eq (natOps : Bool) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : ∀ (fuel d : Nat) (e : Expr md),
    gatePositiveFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx fuel d e =
      gatePositive (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx fuel d e
  | 0, _, _ => rfl
  | fuel + 1, d, e => by
    rw [gatePositiveFO, gatePositive, fo_whnf natOps, silentM_bind_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e with
    | error u => cases u; rfl
    | ok t =>
      dsimp only
      cases hc : occConst classes t
      · rfl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases t
      case forallE dom body _ =>
        dsimp only
        cases occConst classes dom
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact gatePositiveFO_eq natOps env classes nLvls nP classIdx fuel _ _
        · rfl
      all_goals
        dsimp only
        rcases validIndApp classes nLvls nP classIdx d _ with _ | _ | _ <;> rfl

theorem gateFieldIHsFO_gen (natOps : Bool) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat)
    (F : List (Nat × Nat) → Expr md × Nat → SilentM md (List (Nat × Nat)))
    (hF : ∀ acc fv i, F acc (fv, i) =
      if occConst classes fv.fvarTypeD then
        match gatePositiveFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx gateFuel (nP + i)
            fv.fvarTypeD with
        | .error _ => .error ()
        | .ok (some c) => .ok (acc ++ [(i, c)])
        | .ok none => .ok acc
      else .ok acc) :
    ∀ (fvs : List (Expr md)) (i : Nat) (acc : List (Nat × Nat)),
      gateFieldIHsFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx i acc fvs =
        (fvs.zipIdx i).foldlM F acc
  | [], _, _ => rfl
  | fv :: rest, i, acc => by
    rw [gateFieldIHsFO, List.zipIdx_cons, List.foldlM_cons, hF]
    cases occConst classes fv.fvarTypeD
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact gateFieldIHsFO_gen natOps env classes nLvls nP classIdx F hF rest (i + 1) acc
    · simp only [↓reduceIte]
      rcases gatePositiveFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx gateFuel (nP + i)
        fv.fvarTypeD with u | _ | c
      · cases u; rfl
      · exact gateFieldIHsFO_gen natOps env classes nLvls nP classIdx F hF rest (i + 1) acc
      · exact gateFieldIHsFO_gen natOps env classes nLvls nP classIdx F hF rest (i + 1) _

theorem gateCtorIHsFO_eq (natOps : Bool) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) (ty : Expr md) :
    gateCtorIHsFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx ty =
      gateCtorIHs (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx ty := by
  unfold gateCtorIHsFO gateCtorIHs
  rcases openPisAtFvars (piCount ty) ty 0 with _ | ⟨fvs, _⟩
  · rfl
  dsimp only
  rw [gateFieldIHsFO_gen natOps env classes nLvls nP classIdx _ ?hF]
  intro acc fv i
  dsimp only
  rw [gatePositiveFO_eq]
  split
  · rw [silentM_bind_eq]
    rcases gatePositive (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx
      gateFuel (nP + i) fv.fvarTypeD with u | _ | _
    · cases u; rfl
    · rfl
    · rfl
  · rfl

theorem gateCtorsIHsFO_eq (natOps : Bool) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : ∀ tys : List (Expr md),
    gateCtorsIHsFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx tys =
      tys.mapM (gateCtorIHs (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx)
  | [] => rfl
  | ty :: rest => by
    rw [gateCtorsIHsFO, List.mapM_cons, gateCtorIHsFO_eq, silentM_bind_eq]
    rcases gateCtorIHs (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx ty
      with u | _
    · cases u; rfl
    dsimp only
    rw [gateCtorsIHsFO_eq natOps env classes nLvls nP classIdx rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem gateClassesIHsFO_eq (natOps : Bool) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : ∀ tyss : List (List (Expr md)),
    gateClassesIHsFO natOps (mkTrieOfEnv env) classes nLvls nP classIdx tyss =
      tyss.mapM fun tys =>
        tys.mapM (gateCtorIHs (fastOpsSilentNat natOps fastCheckFuel false) env classes nLvls nP classIdx)
  | [] => rfl
  | tys :: rest => by
    rw [gateClassesIHsFO, List.mapM_cons, gateCtorsIHsFO_eq, silentM_bind_eq]
    rcases tys.mapM _ with u | _
    · cases u; rfl
    dsimp only
    rw [gateClassesIHsFO_eq natOps env classes nLvls nP classIdx rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem overlayList_append (t : FinalTrie md) : ∀ (a b : List (ConstantInfo md)),
    t.overlayList (a ++ b) = (t.overlayList b).overlayList a
  | [], _ => rfl
  | ci :: a, b => by
    rw [List.cons_append, FinalTrie.overlayList, FinalTrie.overlayList, overlayList_append t a b]

theorem mkTrieOfEnv_overlay (env : Env md) (axs : List (ConstantInfo md)) :
    (mkTrieOfEnv env).overlayList axs = mkTrieOfEnv ⟨axs ++ env.consts⟩ :=
  (overlayList_append _ axs env.consts).symm

/-! ## G4's rewritten constructors -/

theorem ctorsRwFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) : ∀ cs : List (ConstantVal md × Nat),
    ctorsRwFO names trie nLvls nP aux auxKeys cs =
      cs.mapM fun c => gateExcept (m := SilentM md) "G4"
        (auxRewrite names (gateContainerViewFO trie names) nLvls nP aux auxKeys c.1.type)
  | [] => rfl
  | c :: rest => by
    rw [ctorsRwFO, List.mapM_cons, gateExcept_silent, silentM_bind_eq, auxRewriteFO_eq]
    rcases auxRewrite names (gateContainerViewFO trie names) nLvls nP aux auxKeys c.1.type
      with _ | _
    · rfl
    dsimp only
    rw [ctorsRwFO_eq names trie nLvls nP aux auxKeys rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem membersRwFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) : ∀ ms : List (MemberShape md),
    membersRwFO names trie nLvls nP aux auxKeys ms =
      ms.mapM fun ms => ms.ctors.mapM fun c => gateExcept (m := SilentM md) "G4"
        (auxRewrite names (gateContainerViewFO trie names) nLvls nP aux auxKeys c.1.type)
  | [] => rfl
  | m :: rest => by
    rw [membersRwFO, List.mapM_cons, ctorsRwFO_eq, silentM_bind_eq]
    rcases m.ctors.mapM _ with u | _
    · cases u; rfl
    dsimp only
    rw [membersRwFO_eq names trie nLvls nP aux auxKeys rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem bodiesRwFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) (t0 : Expr md) : ∀ bs : List (Expr md),
    bodiesRwFO names trie nLvls nP aux auxKeys t0 bs =
      bs.mapM fun b => do
        let body ← gateExcept (m := SilentM md) "G4"
          (rewriteNested names (gateContainerViewFO trie names) nLvls nP aux auxKeys 0 b)
        pure (rewrapParams t0 body nP)
  | [] => rfl
  | b :: rest => by
    rw [bodiesRwFO, List.mapM_cons, gateExcept_silent, silentM_bind_eq, rewriteNestedFO_eq]
    rcases rewriteNested names (gateContainerViewFO trie names) nLvls nP aux auxKeys 0 b with _ | _
    · rfl
    dsimp only
    rw [bodiesRwFO_eq names trie nLvls nP aux auxKeys t0 rest, silentM_bind_ok, silentM_pure_eq]
    dsimp only
    rw [silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

theorem auxsRwFO_eq (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) (t0 : Expr md) : ∀ as : List (AuxType md),
    auxsRwFO names trie nLvls nP aux auxKeys t0 as =
      as.mapM fun a => a.ctorBodies.mapM fun b => do
        let body ← gateExcept (m := SilentM md) "G4"
          (rewriteNested names (gateContainerViewFO trie names) nLvls nP aux auxKeys 0 b)
        pure (rewrapParams t0 body nP)
  | [] => rfl
  | a :: rest => by
    rw [auxsRwFO, List.mapM_cons, bodiesRwFO_eq, silentM_bind_eq]
    rcases a.ctorBodies.mapM _ with u | _
    · cases u; rfl
    dsimp only
    rw [auxsRwFO_eq names trie nLvls nP aux auxKeys t0 rest, silentM_bind_eq]
    rcases rest.mapM _ with u | _
    · cases u; rfl
    · rfl

/-! ## The pass gate -/

theorem gatePassFO_eq (recs? : Option (BlockRecords md)) (natOps : Bool)
    (block : List (ConstantInfo md)) (env₁ : Env md) (cvTas : List (ConstantVal md))
    (p : BlockParts md) (ctorsAs : List (List (ConstantVal md × Nat)))
    (sortsss : List (List (List Level))) (kinds : List (List (List NestFieldKind)))
    (nfs : List (List (Expr md))) (params : List (Expr md)) (rd : ClassRead md)
    (cls : List (TargetMajor md)) (tbl : Array (NestCtorNf md)) :
    gatePassFO recs? natOps (mkTrieOfEnv env₁) block p rd sortsss nfs =
      gatePass recs? (fastOpsSilentNat natOps fastCheckFuel false) block
        ⟨env₁, cvTas, p, ctorsAs, sortsss, kinds, nfs, params, rd, cls, tbl⟩ := by
  have hag := mkTrieOfEnv_agree env₁
  unfold gatePassFO gatePass
  simp only [memberNamesFO_eq, ctorTypesFO_eq, blockLpsFO_eq, blockSplitFO_eq, headTypeFO_eq,
    headSortsFO_eq, memberIdxFO_eq, recTypesFO_eq, auxCtorCountFO_eq, auxCtorFieldsFO_eq,
    classCountFO_eq, gateLetsDeclineFO_eq, gateRecordsTiedFO_eq, auxKeysFO_eq,
    auxKeysFreshFO_eq hag, auxClassesFO_eq, oneRecPerClassFO_eq, auxIdxFO_eq, membersRwFO_eq,
    auxsRwFO_eq, minorIHssFO_eq, mkTrieOfEnv_overlay, gateClassesIHsFO_eq,
    gateContainerViewFO_eq hag, auxAxiomsFO_eq, List.range_eq_range', BlockShape.numCtors]
  rcases p.members with _ | ⟨ms0, rest⟩
  · rfl
  simp only [List.head?_cons]
  rcases blockSplit block with _ | ⟨_, cs, rs⟩
  · rfl
  dsimp only
  rcases p.recs with _ | ⟨rc0, _⟩
  · rfl
  simp only [List.head?_cons, gateExcept_silent, silentM_bind_eq]
  rcases auxClasses p.memberNames p.nP _ _ _ _ with _ | aux
  · rfl
  dsimp only
  cases gateLetsDecline p.memberNames p _ aux
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte, silentM_pure_eq]
  cases oneRecPerClass p.memberNames p.nP _ aux _ _ <;> try rfl
  simp only [gateVerdict_ok]
  cases elimLevel p.large p.resSort _ _ _ _ _ <;> try rfl
  simp only [gateVerdict_ok]
  rcases openPisAtFvars p.nP ms0.cvT.type 0 with _ | ⟨ps, _⟩
  · rfl
  dsimp only
  rcases List.mapM _ aux with u | auxIdx
  · cases u; rfl
  dsimp only
  rcases recs? with _ | recs
  · rfl
  dsimp only
  cases gateRecordsTied recs (ms0 :: rest) cs rs
  case false => rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases recordPins _ recs.inds recs.ctors recs.recs <;> try rfl
  simp only [gateVerdict_ok]
  by_cases hk : ((List.range' 0 aux.length).map (gateAuxKey ms0.cvT.name)).all
      (fun key => (env₁.find? key).isNone) = true
  case neg =>
    simp only [hk, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rfl
  simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases List.mapM _ (ms0 :: rest) with u | memberRw
  · cases u; rfl
  dsimp only
  rcases List.mapM _ aux with u | auxRw
  · cases u; rfl
  dsimp only
  rcases List.mapM _ (memberRw ++ auxRw) with u | ihss
  · cases u; rfl
  dsimp only
  by_cases hi : (ihss == (List.range' 0 (p.memberNames.length + aux.length)).map (gateMinorIHs rd)) = true
  case neg =>
    simp only [hi, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rfl
  simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases memberFree p.memberNames nfs.flatten <;> rfl

end Ix.Kernel.BlockFast
