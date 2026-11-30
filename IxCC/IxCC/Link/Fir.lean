import IxCC.Link.FirSim

/-! # Linking a unit's `Fir` image into a program (`IxCC.Link.Fir`)

Design note: `plans/ONE-PIPELINE.md`, section 4.4 (decision D5(a)): the back half runs over the
program's `Fir` together with the unit's. `linkFir P U` is that program `Q`:

* the program's functions, unchanged, at `0 … P.size - 1`;
* the unit's function `u` at `P.size + u`, its calls moved by `P.size` and every source constant
  of its keys renamed by `cidMap pairs offset`: the unit's `Nat` and `Bool` constructors to the
  program's (`pairs`, from `known`), every other constant `c` to `c + offset`, above every
  constant of the program's constructor table and `known` (`offset`);
* `Q.exports = P.exports`, `Q.known = P.known`, `Q.ctors` the program's table followed by the
  unit's rows the program does not already have.

**Linking is invisible at `Fir`** (`FirLinked`, `linkFir_linked`): no function of the program
calls a function of the unit (the slow-path calls exist only in the native lowering), so the
program's functions run in `Q` as in `P`, and the unit's run in `Q` as in `U`, with values
renamed. Both are `Result.Refines` clock for clock (`IxCC.Link.FirSim`): a stuck source asks
nothing, so `Q` may answer where `P` is stuck on a call past its last function or a `Bool` it
does not pin. `Nat` literals are not renamed, and a `Bool` result of the unit is renamed to the
program's `Bool` (`linkFir` checks that the program pins it, with the same tag and arity).
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Fir
open IxCC.Key (CtorKey GKey ArgKey)
open IxCC.Sem (Result Forall2)
open IxCC.Link.FirSim

/-! ## The largest source constant a program's table mentions -/

def headMaxCId : Src.Head → Nat
  | .ctor c | .quotMk c | .quotLift c | .recr c | .cases c => c
  | .prim _ | .word .. => 0

mutual

def ctorKeyMaxCId : CtorKey → Nat
  | .src c => c
  | .clo g _ => gKeyMaxCId g
  | .arr => 0
  termination_by structural k => k

def gKeyMaxCId : GKey → Nat
  | .const c _ | .byName c _ | .recStar c _ => c
  | .wrapper h _ => headMaxCId h
  | .spec g args => max (gKeyMaxCId g) (argKeysMaxCId args)
  | .worker g _ | .lam g _ | .entry g _ => gKeyMaxCId g
  | .dispatch _ => 0
  termination_by structural k => k

def argKeyMaxCId : ArgKey → Nat
  | .glob g => gKeyMaxCId g
  | .con c args => max (ctorKeyMaxCId c) (argKeysMaxCId args)
  | .lit _ | .hole _ => 0
  termination_by structural k => k

def argKeysMaxCId : List ArgKey → Nat
  | [] => 0
  | a :: as => max (argKeyMaxCId a) (argKeysMaxCId as)
  termination_by structural ks => ks

end

def optKeyMaxCId : Option CtorKey → Nat
  | some k => ctorKeyMaxCId k
  | none => 0

/-- The offset above every constant of the program's table and `known`. -/
def linkOffset (P : Program) : Nat :=
  1 + max (P.ctors.foldl (fun m r => max m (ctorKeyMaxCId r.key)) 0)
    (max (max (optKeyMaxCId P.known.natZero) (optKeyMaxCId P.known.natSucc))
      (max (optKeyMaxCId P.known.boolFalse) (optKeyMaxCId P.known.boolTrue)))

/-! ## The pairs, and the checks -/

/-- A pinned constructor of the unit, sent to the program's. -/
def knownPair (u p : Option CtorKey) : List (Nat × Nat) :=
  match u, p with
  | some (.src a), some (.src b) => [(a, b)]
  | _, _ => []

def linkPairs (P U : Program) : List (Nat × Nat) :=
  knownPair U.known.natZero P.known.natZero ++ knownPair U.known.natSucc P.known.natSucc ++
    knownPair U.known.boolFalse P.known.boolFalse ++ knownPair U.known.boolTrue P.known.boolTrue

/-- A pinned key of the unit is the program's under `κ` (or the unit does not pin it). -/
def knownMaps (κ : CtorKey → CtorKey) (u p : Option CtorKey) : Bool :=
  match u with
  | none => true
  | some k => decide (p = some (κ k))

def knownOk (P U : Program) (κ : CtorKey → CtorKey) : Bool :=
  knownMaps κ U.known.natZero P.known.natZero && knownMaps κ U.known.natSucc P.known.natSucc &&
    knownMaps κ U.known.boolFalse P.known.boolFalse && knownMaps κ U.known.boolTrue P.known.boolTrue

def boolKey (K : Lam.Known) (b : Bool) : Option CtorKey :=
  if b then K.boolTrue else K.boolFalse

/-- The unit's `Bool` constructors have, in `Q`, the info of the program's (same tag and arity). -/
def boolOk (Q U : Program) (κ : CtorKey → CtorKey) : Bool :=
  [true, false].all fun b =>
    match boolKey U.known b with
    | none => true
    | some k =>
      match U.ctorInfo? k with
      | none => true
      | some ci => decide (Q.ctorInfo? (κ k) = some (ci.relabel κ))

/-- Every function of `P` is below `P.size`. -/
def funsBelow (P : Program) : Bool :=
  P.funs.toList.all fun p => decide (p.1 < P.size)

/-! ## Inserting the unit's functions -/

/-- Insert the unit's functions `0 … n - 1` at `base + g`. -/
def insertFuns (base : Nat) (U : Program) (rel : Fun → Fun) : Nat → Src.NatMap Fun → Src.NatMap Fun
  | 0, m => m
  | n + 1, m =>
    match U.fun? n with
    | some fd => (insertFuns base U rel n m).insert (base + n) (rel fd)
    | none => insertFuns base U rel n m

theorem insertFuns_below (base : Nat) (U : Program) (rel : Fun → Fun) :
    ∀ (n : Nat) (m : Src.NatMap Fun) (key : Nat), key < base →
      (insertFuns base U rel n m).get? key = m.get? key
  | 0, _, _, _ => rfl
  | n + 1, m, key, h => by
    simp only [insertFuns]
    cases U.fun? n with
    | some fd =>
      simp only
      rw [Src.NatMap.get?_insert_ne _ _ (by omega)]
      exact insertFuns_below base U rel n m key h
    | none => exact insertFuns_below base U rel n m key h

theorem insertFuns_unit (base : Nat) (U : Program) (rel : Fun → Fun) :
    ∀ (n : Nat) (m : Src.NatMap Fun) (g : Nat) (fd : Fun), g < n → U.fun? g = some fd →
      (insertFuns base U rel n m).get? (base + g) = some (rel fd)
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, m, g, fd, h, hg => by
    simp only [insertFuns]
    by_cases hgn : g = n
    · subst hgn
      rw [hg]
      exact Src.NatMap.get?_insert_self _ _ _
    · have hlt : g < n := by omega
      cases hu : U.fun? n with
      | some fd' =>
        simp only
        rw [Src.NatMap.get?_insert_ne _ _ (by omega)]
        exact insertFuns_unit base U rel n m g fd hlt hg
      | none => exact insertFuns_unit base U rel n m g fd hlt hg

/-! ## The link -/

/-- What `linkFir` returns: the linked program and its constant map. -/
structure Linked where
  prog : Program
  pairs : List (Nat × Nat)
  offset : Nat

/-- The constructor-key map of a link. -/
def Linked.key (r : Linked) : CtorKey → CtorKey := ctorKeyMapCId (cidMap r.pairs r.offset)

/-- The global-key map of a link. -/
def Linked.gkey (r : Linked) : GKey → GKey := gKeyMapCId (cidMap r.pairs r.offset)

/-- The linked program of `linkFir`, before its checks. -/
def linkProg (P U : Program) (pairs : List (Nat × Nat)) (offset : Nat) : Program :=
  let κ := ctorKeyMapCId (cidMap pairs offset)
  let γ := gKeyMapCId (cidMap pairs offset)
  let rows := (U.ctors.map fun r => { r with key := κ r.key }).filter fun r =>
    !(P.ctors.any fun r' => decide (r'.key = r.key))
  { funs := insertFuns P.size U (Fun.relabel κ γ (P.size + ·)) U.size P.funs
    size := P.size + U.size
    exports := P.exports
    ctors := P.ctors ++ rows
    known := P.known }

/-- The checks of `linkFir`, in order, with the first failure's reason. -/
def linkRefusal (P U : Program) (pairs : List (Nat × Nat)) (offset : Nat) : Option String :=
  let κ := ctorKeyMapCId (cidMap pairs offset)
  if !funsBelow P then some "link: a function of the program is past its size"
  else if !funsBelow U then some "link: a function of the unit is past its size"
  else if !decide (PairsOk pairs offset) then some "link: the pinned constructors do not map injectively"
  else if !knownOk P U κ then some "link: the unit pins a constructor the program does not"
  else if !boolOk (linkProg P U pairs offset) U κ then some "link: the unit's Bool differs from the program's"
  else none

/-- **Link the unit `U` into the program `P`** at `Fir` (see the module note). Refused when a
check fails: a function past either program's size, a constant map that is not injective, a pinned
constructor of the unit the program does not pin, or a `Bool` whose info differs. -/
def linkFir (P U : Program) : Except String Linked :=
  let pairs := linkPairs P U
  let offset := linkOffset P
  match linkRefusal P U pairs offset with
  | some e => .error e
  | none => .ok { prog := linkProg P U pairs offset, pairs, offset }

/-- **Linking is invisible at `Fir`.** `Q` is `P` with the unit `U` added at `P.size` under the
key map `κ`: the program's functions run in `Q` as in `P`, the unit's as in `U` (values renamed by
`κ`), clock for clock. -/
structure FirLinked (P U Q : Program) (κ : CtorKey → CtorKey) : Prop where
  size : Q.size = P.size + U.size
  exports : Q.exports = P.exports
  known : Q.known = P.known
  key_injective : ∀ a b, κ a = κ b → a = b
  main : ∀ (k : Nat) (f : FunId) (vs : List Val), Result.Refines Eq (run P k f vs) (run Q k f vs)
  unit : ∀ (k : Nat) (g : FunId) (vs : List Val),
    Result.Refines (fun v w => w = v.relabel κ) (run U k g vs)
      (run Q k (P.size + g) (vs.map (Val.relabel κ)))

/-! ## Proof -/

theorem lt_of_funsBelow {P : Program} (h : funsBelow P = true) {f : FunId} {fd : Fun}
    (hf : P.fun? f = some fd) : f < P.size := by
  have hmem := Src.NatMap.mem_toList hf
  unfold funsBelow at h
  have := List.all_eq_true.mp h (f, fd) hmem
  simpa using this

theorem forall2_eq_refl : ∀ vs : List Val, Forall2 Eq vs vs
  | [] => .nil
  | _ :: vs => .cons rfl (forall2_eq_refl vs)

theorem forall2_eq : ∀ {vs ws : List Val}, Forall2 Eq vs ws → vs = ws
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, forall2_eq hs]

theorem forall2_relabel (κ : CtorKey → CtorKey) :
    ∀ vs : List Val, Forall2 (fun v w => w = v.relabel κ) vs (vs.map (Val.relabel κ))
  | [] => .nil
  | _ :: vs => .cons rfl (forall2_relabel κ vs)

theorem eq_map_of_forall2 {κ : CtorKey → CtorKey} :
    ∀ {vs ws : List Val}, Forall2 (fun v w => w = v.relabel κ) vs ws → ws = vs.map (Val.relabel κ)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, eq_map_of_forall2 hs]; rfl

theorem Fun.relabel_id (fd : Fun) : fd.relabel id id id = fd := by
  cases fd
  simp only [Fun.relabel, Code.relabel_id, id]

theorem CtorInfo.relabel_id (c : CtorInfo) : c.relabel id = c := by
  cases c; rfl

theorem ctorInfo?_append (P : Program) (rows : List Lam.CtorInfo) {c : CtorKey} {ci : CtorInfo}
    (h : P.ctorInfo? c = some ci) (Q : Program) (hQ : Q.ctors = P.ctors ++ rows) :
    Q.ctorInfo? c = some ci := by
  unfold Program.ctorInfo? CtorInfo.ofKey at *
  rw [hQ, List.find?_append]
  cases hf : P.ctors.find? (·.key == c) with
  | none => rw [hf] at h; cases h
  | some r => rw [hf] at h; simpa using h

theorem natArgs_relabel (κ : CtorKey → CtorKey) :
    ∀ vs : List Val, natArgs (vs.map (Val.relabel κ)) = natArgs vs
  | [] => rfl
  | .lit (.nat n) :: vs => by
    simp only [List.map_cons, Val.relabel, natArgs, natArgs_relabel κ vs]
  | .lit (.str s) :: vs => by simp only [List.map_cons, Val.relabel, natArgs]
  | .ctor c fs :: vs => by simp only [List.map_cons, Val.relabel, natArgs]
  | .erased :: vs => by simp only [List.map_cons, Val.relabel, natArgs]

theorem boolVal_eq (P : Program) (b : Bool) :
    boolVal P b = match boolKey P.known b with
      | some c => (P.ctorInfo? c).map (.ctor · [])
      | none => none := rfl

/-- A `Bool` the program reads, `Q` reads the same way (`Q` extends the table, same `known`). -/
theorem boolVal_main {P Q : Program} (hknown : Q.known = P.known) {rows : List Lam.CtorInfo}
    (hrows : Q.ctors = P.ctors ++ rows) {b : Bool} {v : Val} (h : boolVal P b = some v) :
    boolVal Q b = some v := by
  rw [boolVal_eq] at h ⊢
  rw [hknown]
  cases hc : boolKey P.known b with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only at h ⊢
    cases hci : P.ctorInfo? c with
    | none => rw [hci] at h; cases h
    | some ci =>
      rw [hci] at h
      rw [ctorInfo?_append P rows hci Q hrows]
      exact h

theorem knownMaps_spec {κ : CtorKey → CtorKey} {u p : Option CtorKey}
    (h : knownMaps κ u p = true) {k : CtorKey} (hu : u = some k) : p = some (κ k) := by
  subst hu
  simpa [knownMaps] using h

theorem boolKey_maps {P U : Program} {κ : CtorKey → CtorKey} (hk : knownOk P U κ = true)
    {b : Bool} {kk : CtorKey} (hkk : boolKey U.known b = some kk) :
    boolKey P.known b = some (κ kk) := by
  simp only [knownOk, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨_, _⟩, hf⟩, ht⟩ := hk
  cases b
  · simp only [boolKey, Bool.false_eq_true, ↓reduceIte] at hkk ⊢
    exact knownMaps_spec hf hkk
  · simp only [boolKey, ↓reduceIte] at hkk ⊢
    exact knownMaps_spec ht hkk

/-- A `Bool` the unit reads, `Q` reads as the program's `Bool`, renamed. -/
theorem boolVal_unit {P U Q : Program} {κ : CtorKey → CtorKey} (hknown : Q.known = P.known)
    (hk : knownOk P U κ = true) (hb : boolOk Q U κ = true) {b : Bool} {v : Val}
    (h : boolVal U b = some v) : boolVal Q b = some (v.relabel κ) := by
  rw [boolVal_eq] at h ⊢
  rw [hknown]
  cases hkk : boolKey U.known b with
  | none => rw [hkk] at h; cases h
  | some kk =>
    rw [hkk] at h
    simp only at h
    cases hci : U.ctorInfo? kk with
    | none => rw [hci] at h; cases h
    | some ci =>
      rw [hci] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hbb := List.all_eq_true.mp hb b (by cases b <;> simp)
      rw [hkk] at hbb
      simp only [hci, decide_eq_true_eq] at hbb
      rw [boolKey_maps hk hkk]
      simp only [hbb, Option.map_some, Val.relabel, Val.relabelList]

/-- The program's functions: `κ = id`, `φ = id`, `R = Eq`. -/
theorem hyp_main {P Q : Program} (hP : funsBelow P = true)
    (hfuns : ∀ f, f < P.size → Q.fun? f = P.fun? f) (hknown : Q.known = P.known)
    (hctors : ∃ rows, Q.ctors = P.ctors ++ rows) :
    FirSim.Hyp P Q Eq id id id where
  inj := fun _ _ h => h
  funs := by
    intro f fd hf
    rw [Fun.relabel_id]
    show Q.fun? f = some fd
    rw [hfuns f (lt_of_funsBelow hP hf)]
    exact hf
  lit := fun _ => rfl
  erased := rfl
  ctor := by
    intro c fs fs' h
    rw [forall2_eq h, CtorInfo.relabel_id]
  asCtor := by
    intro v w key fs hvw hv
    subst hvw
    rw [hknown]
    exact ⟨fs, hv, forall2_eq_refl fs⟩
  prim := by
    intro op vs ws hvw
    have := forall2_eq hvw
    subst this
    obtain ⟨rows, hrows⟩ := hctors
    unfold primResult
    cases natArgs vs with
    | none => exact Result.Refines.refl (fun _ => rfl)
    | some ns =>
      simp only
      cases op.sem ns with
      | none => exact Result.Refines.refl (fun _ => rfl)
      | some r =>
        cases r with
        | nat n => exact .ok rfl
        | bool b =>
          simp only
          exact refines_ofOption fun v hv => ⟨v, boolVal_main hknown hrows hv, rfl⟩

/-- The value relation of the unit's functions respects the array primitives. -/
theorem modelRel_relabel {κ : CtorKey → CtorKey} (harr : ∀ k, κ k = .arr ↔ k = .arr) :
    Sem.ModelRel Fir.model Fir.model (fun v w => w = v.relabel κ) where
  nat := fun _ => rfl
  asNat := by
    intro v w n hvw hv
    subst hvw
    cases v with
    | lit l =>
      cases l with
      | nat m => exact hv
      | str s => cases hv
    | ctor c fs => cases hv
    | erased => cases hv
  arr := by
    intro xs ys h
    rw [eq_map_of_forall2 h]
    have hk : κ .arr = .arr := (harr .arr).mpr rfl
    simp only [Fir.model, Val.relabel, Val.relabelList_eq_map, List.length_map, CtorInfo.relabel,
      arrInfo, hk]
  asArr := by
    intro v w xs hvw hv
    subst hvw
    cases v with
    | ctor c fs =>
      simp only [Fir.model, Val.asArr] at hv ⊢
      by_cases hk : c.key = .arr
      · simp only [hk, ↓reduceIte, Option.some.injEq] at hv
        subst hv
        refine ⟨fs.map (Val.relabel κ), ?_, forall2_relabel κ fs⟩
        simp only [Val.relabel, CtorInfo.relabel_key, (harr _).mpr hk, ↓reduceIte,
          Val.relabelList_eq_map]
      · simp only [hk, ↓reduceIte] at hv; cases hv
    | lit l => cases hv
    | erased => cases hv
  list := by
    intro xs ys _
    rfl
  asList := by
    intro v w xs _ hv
    cases hv

/-- An array primitive, or any primitive read as one, on related arguments. -/
theorem arrResult_relabel {κ : CtorKey → CtorKey} (harr : ∀ k, κ k = .arr ↔ k = .arr)
    (op : Lam.Prim) (vs : List Val) :
    Result.Refines (fun v w => w = v.relabel κ) (arrResult op vs)
      (arrResult op (vs.map (Val.relabel κ))) := by
  by_cases ha : op.isArr = true
  · obtain ⟨a, rfl⟩ := Lam.Prim.isArr_eq_true ha
    exact Src.ArrOp.eval_refines (modelRel_relabel harr) a (forall2_relabel κ vs)
  · rw [arrResult_of_not_arr (by simpa using ha)]
    exact .stuck

/-- The unit's functions: `κ` the link's key map, `φ = (P.size + ·)`. -/
theorem hyp_unit {P U Q : Program} {κ : CtorKey → CtorKey} {γ : GKey → GKey}
    (hinj : ∀ a b, κ a = κ b → a = b) (harr : ∀ k, κ k = .arr ↔ k = .arr)
    (hU : funsBelow U = true)
    (hfuns : ∀ g fd, g < U.size → U.fun? g = some fd →
      Q.fun? (P.size + g) = some (fd.relabel κ γ (P.size + ·)))
    (hknown : Q.known = P.known) (hk : knownOk P U κ = true) (hb : boolOk Q U κ = true) :
    FirSim.Hyp U Q (fun v w => w = v.relabel κ) κ γ (P.size + ·) where
  inj := hinj
  funs := fun g fd hg => hfuns g fd (lt_of_funsBelow hU hg) hg
  lit := fun _ => rfl
  erased := rfl
  ctor := by
    intro c fs fs' h
    rw [eq_map_of_forall2 h]
    simp only [Val.relabel, Val.relabelList_eq_map]
  asCtor := by
    intro v w key fs hvw hv
    subst hvw
    simp only [knownOk, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨hz, hs⟩, _⟩, _⟩ := hk
    cases v with
    | ctor c fs0 =>
      simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨fs0.map (Val.relabel κ), ?_, forall2_relabel κ fs0⟩
      simp only [Val.relabel, Val.asCtor, CtorInfo.relabel_key, Val.relabelList_eq_map]
    | lit l =>
      cases l with
      | nat n =>
        cases n with
        | zero =>
          simp only [Val.asCtor] at hv
          cases hz' : U.known.natZero with
          | none => rw [hz'] at hv; cases hv
          | some z =>
            rw [hz'] at hv
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            refine ⟨[], ?_, .nil⟩
            simp only [Val.relabel, Val.asCtor, hknown, knownMaps_spec hz hz', Option.map_some]
        | succ m =>
          simp only [Val.asCtor] at hv
          cases hs' : U.known.natSucc with
          | none => rw [hs'] at hv; cases hv
          | some s =>
            rw [hs'] at hv
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            refine ⟨[.lit (.nat m)], ?_, .cons rfl .nil⟩
            simp only [Val.relabel, Val.asCtor, hknown, knownMaps_spec hs hs', Option.map_some]
      | str s => cases hv
    | erased => cases hv
  prim := by
    intro op vs ws hvw
    rw [eq_map_of_forall2 hvw]
    unfold primResult
    rw [natArgs_relabel]
    cases natArgs vs with
    | none => exact arrResult_relabel harr op vs
    | some ns =>
      simp only
      cases op.sem ns with
      | none => exact arrResult_relabel harr op vs
      | some r =>
        cases r with
        | nat n => exact .ok rfl
        | bool b =>
          simp only
          exact refines_ofOption fun v hv => ⟨_, boolVal_unit hknown hk hb hv, rfl⟩

theorem linkFir_parts {P U : Program} {r : Linked} (h : linkFir P U = .ok r) :
    funsBelow P = true ∧ funsBelow U = true ∧ PairsOk r.pairs r.offset ∧
      knownOk P U r.key = true ∧ boolOk r.prog U r.key = true ∧
      r.prog.funs = insertFuns P.size U (Fun.relabel r.key r.gkey (P.size + ·)) U.size P.funs ∧
      r.prog.size = P.size + U.size ∧ r.prog.exports = P.exports ∧ r.prog.known = P.known ∧
      ∃ rows, r.prog.ctors = P.ctors ++ rows := by
  unfold linkFir at h
  simp only at h
  split at h
  · cases h
  · next hnone =>
    simp only [Except.ok.injEq] at h
    subst h
    unfold linkRefusal at hnone
    simp only at hnone
    split at hnone
    · cases hnone
    · next hP =>
      split at hnone
      · cases hnone
      · next hU =>
        split at hnone
        · cases hnone
        · next hpairs =>
          split at hnone
          · cases hnone
          · next hknown =>
            split at hnone
            · cases hnone
            · next hbool =>
              refine ⟨by simpa using hP, by simpa using hU, by simpa using hpairs,
                by simpa [Linked.key] using hknown, by simpa [Linked.key] using hbool,
                rfl, rfl, rfl, rfl, _, rfl⟩

/-- **`linkFir` links invisibly at `Fir`.** -/
theorem linkFir_linked {P U : Program} {r : Linked} (h : linkFir P U = .ok r) :
    FirLinked P U r.prog r.key := by
  obtain ⟨hP, hU, hpairs, hknown, hbool, hfuns, hsize, hexp, hk, rows, hrows⟩ := linkFir_parts h
  have hinv : ∀ c, cidUnmap r.pairs r.offset (cidMap r.pairs r.offset c) = c :=
    cidUnmap_cidMap hpairs
  have hinj : ∀ a b, r.key a = r.key b → a = b := fun _ _ hab => ctorKeyMapCId_injective hinv hab
  have harr : ∀ k, r.key k = .arr ↔ k = .arr := fun k =>
    ⟨ctorKeyMapCId_eq_arr, fun h => by subst h; exact ctorKeyMapCId_arr _⟩
  have hmain : FirSim.Hyp P r.prog Eq id id id :=
    hyp_main hP (fun f hf => by
      show r.prog.funs.get? f = P.funs.get? f
      rw [hfuns]
      exact insertFuns_below _ _ _ _ _ _ hf) hk ⟨rows, hrows⟩
  have hunit : FirSim.Hyp U r.prog (fun v w => w = v.relabel r.key) r.key r.gkey (P.size + ·) :=
    hyp_unit hinj harr hU
      (fun g fd hg hfd => by
        show r.prog.funs.get? (P.size + g) = some _
        rw [hfuns]
        exact insertFuns_unit _ _ _ _ _ g fd hg hfd)
      hk hknown hbool
  exact {
    size := hsize
    exports := hexp
    known := hk
    key_injective := hinj
    main := fun k f vs => FirSim.run_refines hmain k f (forall2_eq_refl vs)
    unit := fun k g vs => FirSim.run_refines hunit k g (forall2_relabel r.key vs) }

end IxCC.Link
