import IxCC.Fir.Semantics

/-! # Renaming a `Fir` program's keys and functions (`IxCC.Link.Rename`)

A `Fir` program names its constructors by keys built from **dense, program-local** source
constant identities (`Src.CId`, `Key.lean`): the library unit's `Bool.true` and a program's are
different numbers. Linking the unit's `Fir` image into a program (`IxCC.Link.Fir`) therefore
renames every `CId` of the unit by an injective map, and moves its functions to an offset.

* `Key.CtorKey.mapCId f`, `Key.GKey.mapCId f`, `Key.ArgKey.mapCId f`: `f` applied to every `CId`
  inside a key; the reserved array key `arr` is fixed.
* `mapCId_leftInverse`: a left inverse of `f` gives one of the key map, so the key map is
  injective when `f` is (`CtorKey.mapCId_injective`).
* `Fir.CtorInfo.relabel`, `Fir.Val.relabel`, `Fir.Code.relabel κ φ`: a constructor-key map `κ`
  applied to constructor infos, values and code, and a function-id map `φ` applied to calls.
  Arguments carry no key, so they are unchanged.
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Key

/-! ## Keys -/

/-- `f` applied to the constant of a source head. -/
def headMapCId (f : Nat → Nat) : Src.Head → Src.Head
  | .ctor c => .ctor (f c)
  | .quotMk c => .quotMk (f c)
  | .quotLift c => .quotLift (f c)
  | .recr r => .recr (f r)
  | .cases c => .cases (f c)
  | .prim op => .prim op
  | .word w op => .word w op

theorem headMapCId_leftInverse {f g : Nat → Nat} (h : ∀ c, g (f c) = c) (x : Src.Head) :
    headMapCId g (headMapCId f x) = x := by
  cases x <;> simp [headMapCId, h]

mutual

/-- `f` applied to every source constant inside a constructor key. -/
def ctorKeyMapCId (f : Nat → Nat) : CtorKey → CtorKey
  | .src c => .src (f c)
  | .clo g n => .clo (gKeyMapCId f g) n
  | .arr => .arr
  termination_by structural k => k

/-- `f` applied to every source constant inside a global key. -/
def gKeyMapCId (f : Nat → Nat) : GKey → GKey
  | .const c p => .const (f c) p
  | .byName c p => .byName (f c) p
  | .recStar r p => .recStar (f r) p
  | .wrapper h p => .wrapper (headMapCId f h) p
  | .spec g args => .spec (gKeyMapCId f g) (argKeysMapCId f args)
  | .worker g keep => .worker (gKeyMapCId f g) keep
  | .lam g path => .lam (gKeyMapCId f g) path
  | .dispatch n => .dispatch n
  | .entry g n => .entry (gKeyMapCId f g) n
  termination_by structural k => k

/-- `f` applied to every source constant inside a specialisation argument. -/
def argKeyMapCId (f : Nat → Nat) : ArgKey → ArgKey
  | .glob g => .glob (gKeyMapCId f g)
  | .con c args => .con (ctorKeyMapCId f c) (argKeysMapCId f args)
  | .lit n => .lit n
  | .hole i => .hole i
  termination_by structural k => k

def argKeysMapCId (f : Nat → Nat) : List ArgKey → List ArgKey
  | [] => []
  | a :: as => argKeyMapCId f a :: argKeysMapCId f as
  termination_by structural ks => ks

end

mutual

theorem ctorKeyMapCId_leftInverse {f g : Nat → Nat} (h : ∀ c, g (f c) = c) :
    ∀ k : CtorKey, ctorKeyMapCId g (ctorKeyMapCId f k) = k
  | .src c => by simp only [ctorKeyMapCId, h]
  | .clo x n => by simp only [ctorKeyMapCId, gKeyMapCId_leftInverse h x]
  | .arr => by simp only [ctorKeyMapCId]
  termination_by structural k => k

theorem gKeyMapCId_leftInverse {f g : Nat → Nat} (h : ∀ c, g (f c) = c) :
    ∀ k : GKey, gKeyMapCId g (gKeyMapCId f k) = k
  | .const c p => by simp only [gKeyMapCId, h]
  | .byName c p => by simp only [gKeyMapCId, h]
  | .recStar r p => by simp only [gKeyMapCId, h]
  | .wrapper x p => by simp only [gKeyMapCId, headMapCId_leftInverse h]
  | .spec x args => by
    simp only [gKeyMapCId, gKeyMapCId_leftInverse h x, argKeysMapCId_leftInverse h args]
  | .worker x keep => by simp only [gKeyMapCId, gKeyMapCId_leftInverse h x]
  | .lam x path => by simp only [gKeyMapCId, gKeyMapCId_leftInverse h x]
  | .dispatch n => by simp only [gKeyMapCId]
  | .entry x n => by simp only [gKeyMapCId, gKeyMapCId_leftInverse h x]
  termination_by structural k => k

theorem argKeyMapCId_leftInverse {f g : Nat → Nat} (h : ∀ c, g (f c) = c) :
    ∀ k : ArgKey, argKeyMapCId g (argKeyMapCId f k) = k
  | .glob x => by simp only [argKeyMapCId, gKeyMapCId_leftInverse h x]
  | .con c args => by
    simp only [argKeyMapCId, ctorKeyMapCId_leftInverse h c, argKeysMapCId_leftInverse h args]
  | .lit n => by simp only [argKeyMapCId]
  | .hole i => by simp only [argKeyMapCId]
  termination_by structural k => k

theorem argKeysMapCId_leftInverse {f g : Nat → Nat} (h : ∀ c, g (f c) = c) :
    ∀ ks : List ArgKey, argKeysMapCId g (argKeysMapCId f ks) = ks
  | [] => by simp only [argKeysMapCId]
  | a :: as => by
    simp only [argKeysMapCId, argKeyMapCId_leftInverse h a, argKeysMapCId_leftInverse h as]
  termination_by structural ks => ks

end

/-- A constant map with a left inverse gives an injective constructor-key map. -/
theorem ctorKeyMapCId_injective {f g : Nat → Nat} (h : ∀ c, g (f c) = c) {a b : CtorKey}
    (hab : ctorKeyMapCId f a = ctorKeyMapCId f b) : a = b := by
  have := congrArg (ctorKeyMapCId g) hab
  rwa [ctorKeyMapCId_leftInverse h, ctorKeyMapCId_leftInverse h] at this

theorem ctorKeyMapCId_arr (f : Nat → Nat) : ctorKeyMapCId f .arr = .arr := by
  simp only [ctorKeyMapCId]

theorem ctorKeyMapCId_eq_arr {f : Nat → Nat} {k : CtorKey} (h : ctorKeyMapCId f k = .arr) :
    k = .arr := by
  cases k with
  | src c => simp only [ctorKeyMapCId] at h; cases h
  | clo x n => simp only [ctorKeyMapCId] at h; cases h
  | arr => rfl

/-! ## The constant map of a link

The unit's constants that the program also pins (`Nat.zero`, `Nat.succ`, `Bool.false`,
`Bool.true`) go to the program's; every other constant `c` goes to `c + offset`, above every
constant the program uses. `cidUnmap` is a left inverse whenever the pairs are injective and
every target is below the offset (`cidUnmap_cidMap`). -/

/-- The constant map: a pinned pair's target, else `c + offset`. -/
def cidMap (pairs : List (Nat × Nat)) (offset : Nat) (c : Nat) : Nat :=
  match pairs.lookup c with
  | some c' => c'
  | none => c + offset

/-- The inverse lookup: the source of a pinned target. -/
def lookupInv : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (a, b) :: rest, c => if b = c then some a else lookupInv rest c

/-- Its left inverse. -/
def cidUnmap (pairs : List (Nat × Nat)) (offset : Nat) (c : Nat) : Nat :=
  match lookupInv pairs c with
  | some a => a
  | none => c - offset

/-- The pairs a link may use: sources distinct, targets distinct, targets below the offset. -/
def PairsOk (pairs : List (Nat × Nat)) (offset : Nat) : Prop :=
  (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧ ∀ p, p ∈ pairs → p.2 < offset

instance (pairs : List (Nat × Nat)) (offset : Nat) : Decidable (PairsOk pairs offset) := by
  unfold PairsOk; infer_instance

theorem lookup_cons (x y a : Nat) (rest : List (Nat × Nat)) :
    ((x, y) :: rest).lookup a = if a = x then some y else rest.lookup a := by
  by_cases h : a = x
  · subst h
    simp [List.lookup]
  · simp [List.lookup, beq_false_of_ne h, h]

theorem mem_of_lookup : ∀ {pairs : List (Nat × Nat)} {a b : Nat},
    pairs.lookup a = some b → (a, b) ∈ pairs
  | [], _, _, h => by simp [List.lookup] at h
  | (x, y) :: rest, a, b, h => by
    rw [lookup_cons] at h
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [hax, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookupInv_of_lookup : ∀ {pairs : List (Nat × Nat)} {a b : Nat},
    (pairs.map Prod.fst).Nodup → (pairs.map Prod.snd).Nodup →
    pairs.lookup a = some b → lookupInv pairs b = some a
  | [], _, _, _, _, h => by simp [List.lookup] at h
  | (x, y) :: rest, a, b, hf, hs, h => by
    simp only [List.map_cons, List.nodup_cons] at hf hs
    rw [lookup_cons] at h
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp [lookupInv]
    · simp only [hax, ↓reduceIte] at h
      have hyb : y ≠ b := by
        intro hyb
        subst hyb
        exact hs.1 (List.mem_map.mpr ⟨(a, y), mem_of_lookup h, rfl⟩)
      simp only [lookupInv, hyb, ↓reduceIte]
      exact lookupInv_of_lookup hf.2 hs.2 h

theorem lookupInv_none_of_ge : ∀ {pairs : List (Nat × Nat)} {offset c : Nat},
    (∀ p, p ∈ pairs → p.2 < offset) → offset ≤ c → lookupInv pairs c = none
  | [], _, _, _, _ => rfl
  | (x, y) :: rest, offset, c, hlt, hc => by
    have hy : y < offset := hlt (x, y) (by simp)
    have hyc : y ≠ c := by omega
    simp only [lookupInv, hyc, ↓reduceIte]
    exact lookupInv_none_of_ge (fun p hp => hlt p (by simp [hp])) hc

theorem cidUnmap_cidMap {pairs : List (Nat × Nat)} {offset : Nat} (h : PairsOk pairs offset)
    (c : Nat) : cidUnmap pairs offset (cidMap pairs offset c) = c := by
  obtain ⟨hf, hs, hlt⟩ := h
  unfold cidMap
  cases hl : pairs.lookup c with
  | some b =>
    simp only [cidUnmap, lookupInv_of_lookup hf hs hl]
  | none =>
    simp only [cidUnmap, lookupInv_none_of_ge hlt (Nat.le_add_left offset c)]
    omega

end IxCC.Link

namespace IxCC.Fir

open IxCC.Key

/-! ## Constructor infos and values -/

/-- A constructor info under a key map (only the key changes). -/
def CtorInfo.relabel (κ : CtorKey → CtorKey) (c : CtorInfo) : CtorInfo :=
  { c with key := κ c.key }

@[simp] theorem CtorInfo.relabel_key (κ : CtorKey → CtorKey) (c : CtorInfo) :
    (c.relabel κ).key = κ c.key := rfl

@[simp] theorem CtorInfo.relabel_arity (κ : CtorKey → CtorKey) (c : CtorInfo) :
    (c.relabel κ).arity = c.arity := rfl

/-- A row of Lam's constructor table under a key map. -/
def lamCtorRelabel (κ : CtorKey → CtorKey) (c : Lam.CtorInfo) : Lam.CtorInfo :=
  { c with key := κ c.key }

mutual

/-- A value under a key map: every constructor info's key is mapped. -/
def Val.relabel (κ : CtorKey → CtorKey) : Val → Val
  | .lit l => .lit l
  | .ctor c fs => .ctor (c.relabel κ) (Val.relabelList κ fs)
  | .erased => .erased

def Val.relabelList (κ : CtorKey → CtorKey) : List Val → List Val
  | [] => []
  | v :: vs => Val.relabel κ v :: Val.relabelList κ vs

end

theorem Val.relabelList_eq_map (κ : CtorKey → CtorKey) :
    ∀ vs : List Val, Val.relabelList κ vs = vs.map (Val.relabel κ)
  | [] => by simp [Val.relabelList]
  | v :: vs => by simp [Val.relabelList, Val.relabelList_eq_map κ vs]

/-! ## Code -/

/-- A right-hand side under a key map `κ` and a function map `φ`. -/
def Rhs.relabel (κ : CtorKey → CtorKey) (φ : FunId → FunId) : Rhs → Rhs
  | .arg a => .arg a
  | .ctor c as => .ctor (c.relabel κ) as
  | .proj x c i => .proj x (κ c) i
  | .prim op as => .prim op as
  | .call f as => .call (φ f) as

mutual

/-- Code under a key map `κ` and a function map `φ`. -/
def Code.relabel (κ : CtorKey → CtorKey) (φ : FunId → FunId) : Code → Code
  | .bind x r k => .bind x (r.relabel κ φ) (Code.relabel κ φ k)
  | .jp j ps r b k => .jp j ps r (Code.relabel κ φ b) (Code.relabel κ φ k)
  | .jmp j as => .jmp j as
  | .case x alts d => .case x (Code.relabelAlts κ φ alts) (Code.relabelOpt κ φ d)
  | .ret a => .ret a
  | .tcall f as => .tcall (φ f) as
  | .trap => .trap

def Code.relabelAlts (κ : CtorKey → CtorKey) (φ : FunId → FunId) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk (κ key) (Code.relabel κ φ b) :: Code.relabelAlts κ φ rest

def Code.relabelOpt (κ : CtorKey → CtorKey) (φ : FunId → FunId) : Option Code → Option Code
  | none => none
  | some c => some (Code.relabel κ φ c)

end

mutual

theorem Code.relabel_id : ∀ c : Code, Code.relabel id id c = c
  | .bind x r k => by
    cases r <;> simp [Code.relabel, Rhs.relabel, CtorInfo.relabel, Code.relabel_id k]
  | .jp j ps r b k => by simp [Code.relabel, Code.relabel_id b, Code.relabel_id k]
  | .jmp j as => by simp [Code.relabel]
  | .case x alts d => by simp [Code.relabel, Code.relabelAlts_id alts, Code.relabelOpt_id d]
  | .ret a => by simp [Code.relabel]
  | .tcall f as => by simp [Code.relabel]
  | .trap => by simp [Code.relabel]

theorem Code.relabelAlts_id : ∀ alts : List Alt, Code.relabelAlts id id alts = alts
  | [] => by simp [Code.relabelAlts]
  | .mk key b :: rest => by
    simp [Code.relabelAlts, Code.relabel_id b, Code.relabelAlts_id rest]

theorem Code.relabelOpt_id : ∀ d : Option Code, Code.relabelOpt id id d = d
  | none => by simp [Code.relabelOpt]
  | some c => by simp [Code.relabelOpt, Code.relabel_id c]

end

/-- A function under a key map `κ`, a global-key map `γ` and a function map `φ`. -/
def Fun.relabel (κ : CtorKey → CtorKey) (γ : GKey → GKey) (φ : FunId → FunId) (fd : Fun) : Fun :=
  { fd with key := γ fd.key, body := fd.body.relabel κ φ }

@[simp] theorem Fun.relabel_params (κ : CtorKey → CtorKey) (γ : GKey → GKey) (φ : FunId → FunId)
    (fd : Fun) : (fd.relabel κ γ φ).params = fd.params := rfl

@[simp] theorem Fun.relabel_body (κ : CtorKey → CtorKey) (γ : GKey → GKey) (φ : FunId → FunId)
    (fd : Fun) : (fd.relabel κ γ φ).body = fd.body.relabel κ φ := rfl

end IxCC.Fir
