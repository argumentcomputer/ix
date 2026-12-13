import IxCC.Fir.Semantics
import IxCC.Src.Proof.NatMap
import Mathlib.Data.List.Forall2

/-! # Verified symbolic execution of straight-line FIR

A checker that a compiled FIR function computes a fixed word-level circuit, for every input.

The FIR body is executed symbolically into a hash-consed table of nodes (`SNode`): word inputs,
structure inputs, literals, primitives and constructors. Variables map to node ids; projections
and `case` on constructor nodes are resolved statically, known calls are inlined (bounded by a
call-depth budget), and primitives whose arguments are all literal nodes are folded. A reference
circuit built into the same table with the same operations (`symPrim`, `intern`) therefore lands
on the same node ids as the compiled code whenever both compute the same term, independently of
variable names, `let` order, inlining and constant folding.

`symCode_sound` is the simulation theorem: if symbolic execution returns node `r`, then the
clocked `Fir.eval` at any clock at least the call-depth budget returns the value `r` denotes
(`Den`). Denotation is defined on the table by the FIR semantics of each node, so a node id
denotes the same value for both the reference and the compiled code. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.FirSym

open IxCC IxCC.Fir
open IxCC.Sem (Result)

/-! ## Nodes and their denotation -/

/-- A node of the symbolic table. `inp j b` is input `j`, a `Nat` literal below `b`; `param j key ids`
is input `j`, a constructor value with key `key` whose fields are the nodes `ids`. -/
inductive SNode where
  | inp (j b : Nat)
  | param (j : Nat) (key : Key.CtorKey) (ids : List Nat)
  | lit (n : Nat)
  | prim (p : Lam.Prim) (ids : List Nat)
  | ctor (c : CtorInfo) (ids : List Nat)
  | erased
  deriving DecidableEq

abbrev Tab := List SNode

/-- Option-valued map over a list. -/
def omap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, omap f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

theorem omap_eq_some_iff {α β : Type} {f : α → Option β} :
    ∀ {as : List α} {bs : List β}, omap f as = some bs ↔ List.Forall₂ (fun a b => f a = some b) as bs
  | [], bs => by
    cases bs <;> simp [omap]
  | a :: as, bs => by
    rw [List.forall₂_cons_left_iff]
    simp only [omap]
    cases hf : f a with
    | none => simp
    | some b =>
      cases ho : omap f as with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨b', u', _, hu, _⟩
          rw [omap_eq_some_iff.mpr hu] at ho
          cases ho
      | some bs' =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨b, bs', rfl, omap_eq_some_iff.mp ho, rfl⟩
        · rintro ⟨b', u', hb, hu, rfl⟩
          rw [omap_eq_some_iff.mpr hu] at ho
          cases hb
          cases ho
          rfl

theorem omap_mono {α β : Type} {f g : α → Option β}
    (hfg : ∀ a b, f a = some b → g a = some b) {as : List α} {bs : List β}
    (h : omap f as = some bs) : omap g as = some bs := by
  rw [omap_eq_some_iff] at h ⊢
  exact h.imp (fun {a b} hab => hfg a b hab)

open Classical in
/-- The value of one node, given the values of the nodes it reads. -/
noncomputable def nodeVal (ins : List Val) (get : Nat → Option Val) : SNode → Option Val
  | .inp j b =>
    match ins[j]? with
    | some (.lit (.nat n)) => if n < b then some (.lit (.nat n)) else none
    | _ => none
  | .param j key ids =>
    match ins[j]?, omap get ids with
    | some (.ctor c fs), some vs => if c.key = key ∧ fs = vs then some (.ctor c fs) else none
    | _, _ => none
  | .lit n => some (.lit (.nat n))
  | .erased => some .erased
  | .prim p ids =>
    match omap get ids with
    | some vs =>
      match natArgs vs with
      | some ns =>
        match p.sem ns with
        | some (.nat n) => some (.lit (.nat n))
        | _ => none
      | none => none
    | none => none
  | .ctor c ids =>
    match omap get ids with
    | some vs => if vs.length = c.arity then some (.ctor c vs) else none
    | none => none

theorem nodeVal_mono {ins : List Val} {get get' : Nat → Option Val}
    (hg : ∀ i v, get i = some v → get' i = some v) {nd : SNode} {v : Val}
    (h : nodeVal ins get nd = some v) : nodeVal ins get' nd = some v := by
  cases nd with
  | inp j b => simpa [nodeVal] using h
  | lit n => simpa [nodeVal] using h
  | erased => simpa [nodeVal] using h
  | param j key ids =>
    simp only [nodeVal] at h ⊢
    split at h
    · next c fs vs hj hv => rw [hj, omap_mono hg hv]; exact h
    · cases h
  | prim p ids =>
    simp only [nodeVal] at h ⊢
    split at h
    · next vs hv => rw [omap_mono hg hv]; exact h
    · cases h
  | ctor c ids =>
    simp only [nodeVal] at h ⊢
    split at h
    · next vs hv => rw [omap_mono hg hv]; exact h
    · cases h

/-- Fuelled denotation of node `i` of table `T` on inputs `ins`. -/
noncomputable def Vf (T : Tab) (ins : List Val) : Nat → Nat → Option Val
  | 0, _ => none
  | f + 1, i =>
    match T[i]? with
    | some nd => nodeVal ins (Vf T ins f) nd
    | none => none

theorem Vf_mono {T T' : Tab} {ins : List Val}
    (hT : ∀ (i : Nat) (nd : SNode), T[i]? = some nd → T'[i]? = some nd) :
    ∀ {f f' : Nat}, f ≤ f' → ∀ {i : Nat} {v : Val}, Vf T ins f i = some v → Vf T' ins f' i = some v
  | 0, _, _, _, _, h => by simp [Vf] at h
  | f + 1, f' + 1, hle, i, v, h => by
    simp only [Vf] at h ⊢
    cases hi : T[i]? with
    | none => rw [hi] at h; cases h
    | some nd =>
      rw [hi] at h
      rw [hT i nd hi]
      exact nodeVal_mono (fun j w hj => Vf_mono hT (by omega) hj) h
  | _ + 1, 0, hle, _, _, _ => by omega

/-- Node `i` of `T` denotes `v` on inputs `ins`. -/
def Den (T : Tab) (ins : List Val) (i : Nat) (v : Val) : Prop := ∃ f, Vf T ins f i = some v

/-- `T'` extends `T`. -/
def Ext (T T' : Tab) : Prop := ∃ U, T' = T ++ U

theorem Ext.refl (T : Tab) : Ext T T := ⟨[], by simp⟩

theorem Ext.trans {T1 T2 T3 : Tab} (h12 : Ext T1 T2) (h23 : Ext T2 T3) : Ext T1 T3 := by
  obtain ⟨U, rfl⟩ := h12
  obtain ⟨W, rfl⟩ := h23
  exact ⟨U ++ W, by simp⟩

theorem Ext.get {T T' : Tab} (h : Ext T T') {i : Nat} {nd : SNode} (hi : T[i]? = some nd) :
    T'[i]? = some nd := by
  obtain ⟨U, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi

theorem Den.ext {T T' : Tab} {ins : List Val} (h : Ext T T') {i : Nat} {v : Val}
    (hd : Den T ins i v) : Den T' ins i v := by
  obtain ⟨f, hf⟩ := hd
  exact ⟨f, Vf_mono (fun _ _ hi => h.get hi) (Nat.le_refl f) hf⟩

theorem Den.func {T : Tab} {ins : List Val} {i : Nat} {v v' : Val}
    (h : Den T ins i v) (h' : Den T ins i v') : v = v' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have a := Vf_mono (fun _ _ hi => hi) (Nat.le_max_left f f') hf
  have b := Vf_mono (fun _ _ hi => hi) (Nat.le_max_right f f') hf'
  rw [a] at b
  exact Option.some.inj b

theorem forall₂_den_fuel {T : Tab} {ins : List Val} :
    ∀ {ids : List Nat} {vs : List Val}, List.Forall₂ (Den T ins) ids vs →
      ∃ F, omap (Vf T ins F) ids = some vs
  | [], [], .nil => ⟨0, rfl⟩
  | _ :: _, _ :: _, .cons ⟨f, hf⟩ rest => by
    obtain ⟨F, hF⟩ := forall₂_den_fuel rest
    refine ⟨max f F, ?_⟩
    simp only [omap]
    rw [Vf_mono (fun _ _ hi => hi) (Nat.le_max_left f F) hf,
      omap_mono (fun _ _ h => Vf_mono (fun _ _ hi => hi) (Nat.le_max_right f F) h) hF]

theorem forall₂_den_of_omap {T : Tab} {ins : List Val} {F : Nat} {ids : List Nat}
    {vs : List Val} (h : omap (Vf T ins F) ids = some vs) : List.Forall₂ (Den T ins) ids vs :=
  (omap_eq_some_iff.mp h).imp fun {_ _} hab => ⟨F, hab⟩

/-- Introduce a denotation from the node at `i`. -/
theorem den_of_node {T : Tab} {ins : List Val} {i : Nat} {nd : SNode} {v : Val}
    (hi : T[i]? = some nd) {F : Nat} (hv : nodeVal ins (Vf T ins F) nd = some v) :
    Den T ins i v :=
  ⟨F + 1, by simp only [Vf, hi]; exact hv⟩

/-- Eliminate a denotation through the node at `i`. -/
theorem den_node {T : Tab} {ins : List Val} {i : Nat} {nd : SNode} {v : Val}
    (hi : T[i]? = some nd) (hd : Den T ins i v) :
    ∃ F, nodeVal ins (Vf T ins F) nd = some v := by
  obtain ⟨f, hf⟩ := hd
  cases f with
  | zero => simp [Vf] at hf
  | succ F =>
    simp only [Vf, hi] at hf
    exact ⟨F, hf⟩

theorem den_lit {T : Tab} {ins : List Val} {i n : Nat} (hi : T[i]? = some (.lit n)) :
    Den T ins i (.lit (.nat n)) :=
  den_of_node (F := 0) hi (by simp [nodeVal])

theorem den_lit_inv {T : Tab} {ins : List Val} {i n : Nat} {v : Val}
    (hi : T[i]? = some (.lit n)) (hd : Den T ins i v) : v = .lit (.nat n) :=
  hd.func (den_lit hi)

theorem den_inp_inv {T : Tab} {ins : List Val} {i j b : Nat} {v : Val}
    (hi : T[i]? = some (.inp j b)) (hd : Den T ins i v) :
    ∃ n, v = .lit (.nat n) ∧ n < b := by
  obtain ⟨F, hF⟩ := den_node hi hd
  simp only [nodeVal] at hF
  split at hF
  · next n _ =>
    split at hF
    · next hn => exact ⟨n, (Option.some.inj hF).symm, hn⟩
    · cases hF
  · cases hF

theorem den_ctor {T : Tab} {ins : List Val} {i : Nat} {c : CtorInfo} {ids : List Nat}
    {vs : List Val} (hi : T[i]? = some (.ctor c ids)) (hargs : List.Forall₂ (Den T ins) ids vs)
    (hlen : vs.length = c.arity) : Den T ins i (.ctor c vs) := by
  obtain ⟨F, hF⟩ := forall₂_den_fuel hargs
  exact den_of_node (F := F) hi (by simp only [nodeVal, hF, hlen, ↓reduceIte])

theorem den_ctor_inv {T : Tab} {ins : List Val} {i : Nat} {c : CtorInfo} {ids : List Nat}
    {v : Val} (hi : T[i]? = some (.ctor c ids)) (hd : Den T ins i v) :
    ∃ vs, v = .ctor c vs ∧ List.Forall₂ (Den T ins) ids vs := by
  obtain ⟨F, hF⟩ := den_node hi hd
  simp only [nodeVal] at hF
  split at hF
  · next vs hv =>
    split at hF
    · exact ⟨vs, (Option.some.inj hF).symm, forall₂_den_of_omap hv⟩
    · cases hF
  · cases hF

theorem den_param_inv {T : Tab} {ins : List Val} {i j : Nat} {key : Key.CtorKey}
    {ids : List Nat} {v : Val} (hi : T[i]? = some (.param j key ids)) (hd : Den T ins i v) :
    ∃ c vs, v = .ctor c vs ∧ c.key = key ∧ List.Forall₂ (Den T ins) ids vs := by
  obtain ⟨F, hF⟩ := den_node hi hd
  simp only [nodeVal] at hF
  split at hF
  · next c fs vs _ hv =>
    split at hF
    · next hk =>
      obtain ⟨hk, rfl⟩ := hk
      exact ⟨c, fs, (Option.some.inj hF).symm, hk, forall₂_den_of_omap hv⟩
    · cases hF
  · cases hF

theorem den_param {T : Tab} {ins : List Val} {i j : Nat} {key : Key.CtorKey}
    {ids : List Nat} {c : CtorInfo} {vs : List Val} (hi : T[i]? = some (.param j key ids))
    (hj : ins[j]? = some (.ctor c vs)) (hk : c.key = key)
    (hargs : List.Forall₂ (Den T ins) ids vs) : Den T ins i (.ctor c vs) := by
  obtain ⟨F, hF⟩ := forall₂_den_fuel hargs
  exact den_of_node (F := F) hi (by
    simp [nodeVal, hj, hF, hk])

theorem den_inp {T : Tab} {ins : List Val} {i j b n : Nat} (hi : T[i]? = some (.inp j b))
    (hj : ins[j]? = some (.lit (.nat n))) (hn : n < b) : Den T ins i (.lit (.nat n)) :=
  den_of_node (F := 0) hi (by simp only [nodeVal, hj, hn, ↓reduceIte])

/-- Fir's literal arguments of a list of `Nat` literals. -/
theorem natArgs_lits : ∀ ns : List Nat, natArgs (ns.map fun n => .lit (.nat n)) = some ns
  | [] => rfl
  | n :: ns => by simp [natArgs, natArgs_lits ns]

theorem natArgs_some_inv : ∀ {vs : List Val} {ns : List Nat}, natArgs vs = some ns →
    vs = ns.map fun n => .lit (.nat n)
  | [], ns, h => by simp [natArgs] at h; subst h; rfl
  | .lit (.nat n) :: vs, ns, h => by
    simp only [natArgs, Option.map_eq_some_iff] at h
    obtain ⟨ns', h', rfl⟩ := h
    simp [natArgs_some_inv h']
  | .lit (.str _) :: _, _, h => by simp [natArgs] at h
  | .ctor _ _ :: _, _, h => by simp [natArgs] at h
  | .erased :: _, _, h => by simp [natArgs] at h

theorem den_prim {T : Tab} {ins : List Val} {i : Nat} {p : Lam.Prim} {ids : List Nat}
    {ns : List Nat} {n : Nat} (hi : T[i]? = some (.prim p ids))
    (hargs : List.Forall₂ (Den T ins) ids (ns.map fun n => .lit (.nat n)))
    (hsem : p.sem ns = some (.nat n)) : Den T ins i (.lit (.nat n)) := by
  obtain ⟨F, hF⟩ := forall₂_den_fuel hargs
  exact den_of_node (F := F) hi (by simp only [nodeVal, hF, natArgs_lits, hsem])

theorem den_prim_inv {T : Tab} {ins : List Val} {i : Nat} {p : Lam.Prim} {ids : List Nat}
    {v : Val} (hi : T[i]? = some (.prim p ids)) (hd : Den T ins i v) :
    ∃ ns n, v = .lit (.nat n) ∧ p.sem ns = some (.nat n) ∧
      List.Forall₂ (Den T ins) ids (ns.map fun n => .lit (.nat n)) := by
  obtain ⟨F, hF⟩ := den_node hi hd
  simp only [nodeVal] at hF
  split at hF
  · next vs hv =>
    split at hF
    · next ns hns =>
      split at hF
      · next n hs =>
        refine ⟨ns, n, (Option.some.inj hF).symm, hs, ?_⟩
        rw [← natArgs_some_inv hns]
        exact forall₂_den_of_omap hv
      · cases hF
    · cases hF
  · cases hF

/-! ## Interning -/

/-- Index of the first node equal to `nd`, counting from `k`. -/
def findNode : Tab → SNode → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, nd, k => if x = nd then some k else findNode xs nd (k + 1)

theorem findNode_spec : ∀ {T : Tab} {nd : SNode} {k j : Nat}, findNode T nd k = some j →
    k ≤ j ∧ T[j - k]? = some nd
  | [], _, _, _, h => by simp [findNode] at h
  | x :: xs, nd, k, j, h => by
    simp only [findNode] at h
    split at h
    · next hx =>
      cases h
      simp [hx]
    · obtain ⟨hle, hj⟩ := findNode_spec h
      refine ⟨by omega, ?_⟩
      have : j - k = (j - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
      exact hj

/-- The id of `nd` in `T`, appending it when absent. -/
def intern (T : Tab) (nd : SNode) : Nat × Tab :=
  match findNode T nd 0 with
  | some j => (j, T)
  | none => (T.length, T ++ [nd])

theorem intern_spec {T : Tab} {nd : SNode} :
    (intern T nd).2[(intern T nd).1]? = some nd ∧ Ext T (intern T nd).2 := by
  unfold intern
  cases h : findNode T nd 0 with
  | some j =>
    have := (findNode_spec h).2
    simp only [Nat.sub_zero] at this
    exact ⟨this, Ext.refl T⟩
  | none => exact ⟨by simp, ⟨[nd], rfl⟩⟩

/-! ## Static classes of nodes -/

/-- The word operations whose result is a word of the operation's width on words of that width
(`ofNat` on any `Nat`). -/
def wordOkOp : Src.WordOp → Bool
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor | .shiftLeft | .shiftRight
  | .complement | .neg | .ofNat | .toNat => true
  | _ => false

/-- The binary `Nat` primitives with a `Nat` result on every pair of literals. -/
def natOkOp : Lam.Prim → Bool
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLand | .natLor | .natXor
  | .natShl | .natShr => true
  | _ => false

/-- What is known statically of a node's value: a `Nat` literal below `b`, any `Nat` literal,
or nothing. -/
inductive Cls where
  | bnd (b : Nat)
  | nat
  | other
  deriving DecidableEq

/-- The literal of a literal node. -/
def litOf (T : Tab) (i : Nat) : Option Nat :=
  match T[i]? with
  | some (.lit n) => some n
  | _ => none

/-- The class of a primitive node: a word operation's result is below the size of its width,
`n % k` is below a literal `k > 0`, and `n &&& k` is at most a literal `k`. -/
def primCls (T : Tab) (p : Lam.Prim) (ids : List Nat) : Cls :=
  match p, ids with
  | .word w op, _ => if wordOkOp op then .bnd w.size else .other
  | .natMod, [_, m] =>
    match litOf T m with
    | some k => if 0 < k then .bnd k else .nat
    | none => .nat
  | .natLand, [_, m] =>
    match litOf T m with
    | some k => .bnd (k + 1)
    | none => .nat
  | p, _ => if natOkOp p then .nat else .other

def cls (T : Tab) (i : Nat) : Cls :=
  match T[i]? with
  | some (.inp _ b) => .bnd b
  | some (.lit n) => .bnd (n + 1)
  | some (.prim p ids) => primCls T p ids
  | _ => .other

theorem wordOkOp_arity {op : Src.WordOp} (hop : wordOkOp op = true) :
    op.arity = 1 ∨ op.arity = 2 := by
  cases op <;> first | decide | simp [wordOkOp] at hop

theorem evalW_lt {w : Src.Width} {op : Src.WordOp} (hop : wordOkOp op = true) (a b : Nat)
    (ha : op = .ofNat ∨ a < w.size) (hb : b < w.size) :
    (Src.WordOp.eval w op a b).val < w.size := by
  cases op <;> simp [wordOkOp] at hop
  case toNat =>
    rcases ha with h | h
    · cases h
    · exact h
  all_goals exact Src.WordOp.eval_word_lt w _ a b ha hb w _ rfl

theorem wordSem_lt {w : Src.Width} {op : Src.WordOp} (hop : wordOkOp op = true) {ns : List Nat}
    {n : Nat} (h : Lam.wordSem w op ns = some (.nat n)) : n < w.size := by
  match ns, h with
  | [a], h =>
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · next hc =>
        injection h with h
        injection h with h
        subst h
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact evalW_lt hop a 0 hc w.size_pos
      · cases h
  | [a, b], h =>
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · split at h
      · next hc =>
        injection h with h
        injection h with h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact evalW_lt hop a b (Or.inr hc.1) hc.2
      · cases h
  | [a, b, c], h =>
    simp only [Lam.wordSem] at h
    split at h
    · cases h
    · next hc =>
      simp at hc
      rcases wordOkOp_arity hop with h1 | h1 <;> omega
  | [], h => simp [Lam.wordSem] at h
  | _ :: _ :: _ :: _ :: _, h => simp [Lam.wordSem] at h

theorem litOf_den {T : Tab} {ins : List Val} {i n : Nat} (h : litOf T i = some n) :
    Den T ins i (.lit (.nat n)) := by
  unfold litOf at h
  split at h
  · next m hi => cases h; exact den_lit hi
  · cases h

theorem two_args {T : Tab} {ins : List Val} {a m : Nat} {ns : List Nat}
    (hargs : List.Forall₂ (Den T ins) [a, m] (ns.map fun n => .lit (.nat n))) :
    ∃ x y, ns = [x, y] ∧ Den T ins m (.lit (.nat y)) := by
  match ns, hargs with
  | [x, y], .cons _ (.cons hm .nil) => exact ⟨x, y, rfl, hm⟩

theorem primCls_lt {T : Tab} {ins : List Val} {p : Lam.Prim} {ids : List Nat} {ns : List Nat}
    {n b : Nat} (hb : primCls T p ids = .bnd b) (hsem : p.sem ns = some (.nat n))
    (hargs : List.Forall₂ (Den T ins) ids (ns.map fun n => .lit (.nat n))) : n < b := by
  unfold primCls at hb
  split at hb
  · next w op _ =>
    split at hb
    · next hop =>
      cases hb
      exact wordSem_lt hop hsem
    · cases hb
  · next a m =>
    split at hb
    · next k hk =>
      split at hb
      · next hpos =>
        cases hb
        obtain ⟨x, y, rfl, hm⟩ := two_args hargs
        have hy := hm.func (litOf_den hk)
        simp only [Val.lit.injEq, Lam.Lit.nat.injEq] at hy
        subst hy
        simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
        rw [← hsem]
        simp only [Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte]
        exact Nat.mod_lt _ hpos
      · cases hb
    · cases hb
  · next a m =>
    split at hb
    · next k hk =>
      cases hb
      obtain ⟨x, y, rfl, hm⟩ := two_args hargs
      have hy := hm.func (litOf_den hk)
      simp only [Val.lit.injEq, Lam.Lit.nat.injEq] at hy
      subst hy
      simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
      rw [← hsem]
      exact Nat.lt_succ_of_le Nat.and_le_right
    · cases hb
  · split at hb <;> cases hb

/-- A node of class `bnd b` denotes a `Nat` literal below `b`; one of class `nat` a `Nat`
literal. -/
theorem cls_den {T : Tab} {ins : List Val} {i : Nat} {v : Val} (hd : Den T ins i v) :
    (∀ b, cls T i = .bnd b → ∃ n, v = .lit (.nat n) ∧ n < b) ∧
    (cls T i = .nat → ∃ n, v = .lit (.nat n)) := by
  cases hi : T[i]? with
  | none => simp [cls, hi]
  | some nd =>
    cases nd with
    | inp j b =>
      obtain ⟨n, rfl, hn⟩ := den_inp_inv hi hd
      refine ⟨fun b' hb => ?_, fun _ => ⟨n, rfl⟩⟩
      simp only [cls, hi, Cls.bnd.injEq] at hb
      subst hb
      exact ⟨n, rfl, hn⟩
    | lit m =>
      rw [den_lit_inv hi hd]
      refine ⟨fun b hb => ?_, fun _ => ⟨m, rfl⟩⟩
      simp only [cls, hi, Cls.bnd.injEq] at hb
      exact ⟨m, rfl, by omega⟩
    | param j key ids => simp [cls, hi]
    | erased => simp [cls, hi]
    | ctor c ids => simp [cls, hi]
    | prim p ids =>
      obtain ⟨ns, n, rfl, hsem, hargs⟩ := den_prim_inv hi hd
      refine ⟨fun b hb => ⟨n, rfl, ?_⟩, fun _ => ⟨n, rfl⟩⟩
      simp only [cls, hi] at hb
      exact primCls_lt hb hsem hargs

/-! ## Symbolic primitives -/

/-- Node `i` is a literal below `B`. -/
def below (T : Tab) (B : Nat) (i : Nat) : Bool :=
  match cls T i with
  | .bnd b => decide (b ≤ B)
  | _ => false

/-- Static acceptance of a non-folded primitive: an accepted operation whose arguments have
the class it needs, so that it never sticks. -/
def primOk (T : Tab) (p : Lam.Prim) (ids : List Nat) : Bool :=
  match p with
  | .word w op =>
    wordOkOp op &&
      if op == .ofNat then ids.length == 1 && ids.all fun i => cls T i != .other
      else ids.length == op.arity && ids.all (below T w.size)
  | p => natOkOp p && ids.length == 2 && ids.all fun i => cls T i != .other

/-- A primitive on nodes: folded when every argument is a literal node, else a primitive node
of an accepted operation. -/
def symPrim (T : Tab) (p : Lam.Prim) (ids : List Nat) : Option (Nat × Tab) :=
  match omap (litOf T) ids with
  | some ns =>
    match p.sem ns with
    | some (.nat n) => some (intern T (.lit n))
    | _ => none
  | none => if primOk T p ids then some (intern T (.prim p ids)) else none

/-- Arguments that denote literals give `natArgs`. -/
theorem forall₂_den_lits {T : Tab} {ins : List Val} :
    ∀ {ids : List Nat} {vs : List Val},
      List.Forall₂ (Den T ins) ids vs → (∀ i ∈ ids, cls T i ≠ .other) →
      ∃ ns : List Nat, vs = ns.map fun n => .lit (.nat n)
  | [], [], .nil, _ => ⟨[], rfl⟩
  | i :: ids, v :: vs, .cons hd rest, hc => by
    obtain ⟨ns, rfl⟩ := forall₂_den_lits rest (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have hci := hc i List.mem_cons_self
    obtain ⟨hw, hn⟩ := cls_den hd
    cases hcl : cls T i with
    | bnd b => obtain ⟨n, rfl, _⟩ := hw b hcl; exact ⟨n :: ns, rfl⟩
    | nat => obtain ⟨n, rfl⟩ := hn hcl; exact ⟨n :: ns, rfl⟩
    | other => exact absurd hcl hci

/-- Arguments below `B` denote literals below `B`. -/
theorem forall₂_den_below {T : Tab} {ins : List Val} {B : Nat} :
    ∀ {ids : List Nat} {vs : List Val},
      List.Forall₂ (Den T ins) ids vs → (∀ i ∈ ids, below T B i = true) →
      ∃ ns : List Nat, vs = ns.map (fun n => .lit (.nat n)) ∧ ∀ a ∈ ns, a < B
  | [], [], .nil, _ => ⟨[], rfl, by simp⟩
  | i :: ids, v :: vs, .cons hd rest, hc => by
    obtain ⟨ns, rfl, hns⟩ :=
      forall₂_den_below rest (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have hbi := hc i List.mem_cons_self
    unfold below at hbi
    split at hbi
    · next b hb =>
      obtain ⟨n, rfl, hn⟩ := (cls_den hd).1 b hb
      simp only [decide_eq_true_eq] at hbi
      refine ⟨n :: ns, rfl, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hns a ha
    · cases hbi

theorem natOkOp_sem {p : Lam.Prim} (hp : natOkOp p = true) (a b : Nat) :
    ∃ n, p.sem [a, b] = some (.nat n) := by
  cases p <;> simp [natOkOp] at hp <;> exact ⟨_, rfl⟩

theorem wordSem_okW {w : Src.Width} {op : Src.WordOp} (hop : wordOkOp op = true)
    (hof : op ≠ .ofNat) (ns : List Nat) (hl : ns.length = op.arity) (hlt : ∀ a ∈ ns, a < w.size) :
    ∃ n, Lam.wordSem w op ns = some (.nat n) := by
  have hdec : op.isDecision = false := by
    cases op <;> simp_all [wordOkOp, Src.WordOp.isDecision]
  rcases wordOkOp_arity hop with h1 | h2
  · rw [h1] at hl
    match ns, hl with
    | [a], _ =>
      have ha := hlt a (by simp)
      refine ⟨(Src.WordOp.eval w op a 0).val, ?_⟩
      simp only [Lam.wordSem, h1, hdec, ha, bne_self_eq_false, Bool.false_or, Bool.or_true,
        decide_true, Bool.false_eq_true, ↓reduceIte]
  · rw [h2] at hl
    match ns, hl with
    | [a, b], _ =>
      have ha := hlt a (by simp)
      have hb := hlt b (by simp)
      refine ⟨(Src.WordOp.eval w op a b).val, ?_⟩
      simp only [Lam.wordSem, h2, hdec, ha, hb, bne_self_eq_false, Bool.false_or,
        decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

/-- Progress and denotation of an accepted non-folded primitive. -/
theorem primOk_sem {T : Tab} {ins : List Val} {p : Lam.Prim} {ids : List Nat} {vs : List Val}
    (hok : primOk T p ids = true) (hargs : List.Forall₂ (Den T ins) ids vs) :
    ∃ ns n, vs = ns.map (fun n => .lit (.nat n)) ∧ p.sem ns = some (.nat n) := by
  have hlen := hargs.length_eq
  unfold primOk at hok
  split at hok
  · next w op =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hop, hrest⟩ := hok
    by_cases hof : op = .ofNat
    · subst hof
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        bne_iff_ne, ne_eq] at hrest
      obtain ⟨hl, hall⟩ := hrest
      obtain ⟨ns, rfl⟩ := forall₂_den_lits hargs hall
      simp only [List.length_map] at hlen
      match ns, (by omega : ns.length = 1) with
      | [a], _ => exact ⟨[a], (Src.WordOp.eval w .ofNat a 0).val, rfl, rfl⟩
    · have hne : (op == .ofNat) = false := by simpa using hof
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hrest
      obtain ⟨hl, hall⟩ := hrest
      obtain ⟨ns, rfl, hlt⟩ := forall₂_den_below hargs hall
      simp only [List.length_map] at hlen
      obtain ⟨n, hn⟩ := wordSem_okW hop hof ns (by omega) hlt
      exact ⟨ns, n, rfl, hn⟩
  · next p hne =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hp, hl⟩, hall⟩ := hok
    obtain ⟨ns, rfl⟩ := forall₂_den_lits hargs hall
    simp only [List.length_map] at hlen
    match ns, (by omega : ns.length = 2) with
    | [a, b], _ =>
      obtain ⟨n, hn⟩ := natOkOp_sem hp a b
      exact ⟨[a, b], n, rfl, hn⟩

/-- Literal nodes denote their literals. -/
theorem litOf_vals {T : Tab} {ins : List Val} :
    ∀ {ids : List Nat} {ns : List Nat} {vs : List Val},
      List.Forall₂ (fun i n => litOf T i = some n) ids ns → List.Forall₂ (Den T ins) ids vs →
      vs = ns.map fun n => .lit (.nat n)
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [h2.func (litOf_den h1), litOf_vals t1 t2]
    rfl

/-- Denotation of a successful symbolic primitive: the primitive's meaning on the arguments'
literals. -/
theorem symPrim_sound {T T' : Tab} {ins : List Val} {p : Lam.Prim} {ids : List Nat}
    {r : Nat} {vs : List Val} (h : symPrim T p ids = some (r, T'))
    (hargs : List.Forall₂ (Den T ins) ids vs) :
    Ext T T' ∧ ∃ ns n, vs = ns.map (fun n => .lit (.nat n)) ∧ p.sem ns = some (.nat n) ∧
      Den T' ins r (.lit (.nat n)) := by
  unfold symPrim at h
  split at h
  · next ns hns =>
    split at h
    · next n hsem =>
      simp only [Option.some.injEq] at h
      obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .lit n)
      rw [h] at hget hext
      have hvs := litOf_vals (omap_eq_some_iff.mp hns) hargs
      exact ⟨hext, ns, n, hvs, hsem, den_lit hget⟩
    · cases h
  · split at h
    · next hok =>
      simp only [Option.some.injEq] at h
      obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .prim p ids)
      rw [h] at hget hext
      obtain ⟨ns, n, rfl, hsem⟩ := primOk_sem hok hargs
      exact ⟨hext, ns, n, rfl, hsem,
        den_prim hget (hargs.imp fun {_ _} h => h.ext hext) hsem⟩
    · cases h

/-! ## Symbolic execution of FIR code -/

/-- The node of an operand. -/
def argNode (σ : Src.NatMap Nat) (T : Tab) : Arg → Option (Nat × Tab)
  | .erased => some (intern T .erased)
  | .var x => (σ.get? x).map (·, T)
  | .lit (.nat n) => some (intern T (.lit n))
  | _ => none

/-- The nodes of a list of operands. -/
def argNodes (σ : Src.NatMap Nat) : Tab → List Arg → Option (List Nat × Tab)
  | T, [] => some ([], T)
  | T, a :: as =>
    match argNode σ T a with
    | some (i, T1) =>
      match argNodes σ T1 as with
      | some (is, T2) => some (i :: is, T2)
      | none => none
    | none => none

/-- Bind variables to node ids pairwise, as `Fir.bindAll` binds values. -/
def bindIds (σ : Src.NatMap Nat) : List Var → List Nat → Src.NatMap Nat
  | x :: xs, i :: is => bindIds (σ.insert x i) xs is
  | _, _ => σ

/-- The arm `Fir.evalAlts` selects for key `key`. -/
def pickAlt (key : Key.CtorKey) : List Alt → Option Code → Option Code
  | [], d => d
  | .mk key' body :: rest, d => if key' = key then some body else pickAlt key rest d

/-- The key of a constructor node. -/
def ctorKeyOf (T : Tab) (i : Nat) : Option Key.CtorKey :=
  match T[i]? with
  | some (.ctor c _) => some c.key
  | some (.param _ key _) => some key
  | _ => none

/-- The field nodes of a constructor node with key `key`. -/
def fieldsOf (T : Tab) (i : Nat) (key : Key.CtorKey) : Option (List Nat) :=
  match T[i]? with
  | some (.ctor c ids) => if c.key = key then some ids else none
  | some (.param _ key' ids) => if key' = key then some ids else none
  | _ => none

/-- The constructor key a `case` selects on the value of node `i`: a constructor node's key, or
`Nat.zero` / `Nat.succ` (`Val.asCtor`) on a literal node. -/
def caseKey (K : Lam.Known) (T : Tab) (i : Nat) : Option Key.CtorKey :=
  match ctorKeyOf T i with
  | some key => some key
  | none =>
    match T[i]? with
    | some (.lit 0) => K.natZero
    | some (.lit (_ + 1)) => K.natSucc
    | _ => none

/-- Field `fi` of a positive literal node read as `Nat.succ m`: the literal `m`. -/
def predProj (K : Lam.Known) (T : Tab) (j : Nat) (key : Key.CtorKey) (fi : Nat) :
    Option (Nat × Tab) :=
  match T[j]? with
  | some (.lit (m + 1)) => if K.natSucc = some key ∧ fi = 0 then some (intern T (.lit m)) else none
  | _ => none

/-- A primitive with a `Bool` result on literal arguments, folded to the boolean constructor. -/
def symBoolPrim (P : Program) (T : Tab) (p : Lam.Prim) (ids : List Nat) : Option (Nat × Tab) :=
  match omap (litOf T) ids with
  | some ns =>
    match p.sem ns with
    | some (.bool b) =>
      match boolVal P b with
      | some (.ctor c []) => if c.arity = 0 then some (intern T (.ctor c [])) else none
      | _ => none
    | _ => none
  | none => none

/-- Symbolic execution of `c` with call-depth budget `n` and step budget `s`: the node of the
result and the extended table. Join points, jumps and traps are rejected. -/
def symCode (P : Program) : Nat → Nat → Src.NatMap Nat → Code → Tab → Option (Nat × Tab)
  | _, 0, _, _, _ => none
  | n, s + 1, σ, c, T =>
    match c with
    | .bind x (.call f as) k =>
      match argNodes σ T as with
      | some (ids, T1) =>
        match n with
        | 0 => none
        | n' + 1 =>
          match P.fun? f with
          | some fd =>
            if ids.length = fd.params.length then
              match symCode P n' s (bindIds .leaf (fd.params.map (·.1)) ids) fd.body T1 with
              | some (r, T2) => symCode P (n' + 1) s (σ.insert x r) k T2
              | none => none
            else none
          | none => none
      | none => none
    | .bind x (.arg a) k =>
      match argNode σ T a with
      | some (i, T1) => symCode P n s (σ.insert x i) k T1
      | none => none
    | .bind x (.ctor ci as) k =>
      match argNodes σ T as with
      | some (ids, T1) =>
        if ids.length = ci.arity then
          match intern T1 (.ctor ci ids) with
          | (i, T2) => symCode P n s (σ.insert x i) k T2
        else none
      | none => none
    | .bind x (.proj y key fi) k =>
      match σ.get? y with
      | some j =>
        match fieldsOf T j key with
        | some ids =>
          match ids[fi]? with
          | some i => symCode P n s (σ.insert x i) k T
          | none => none
        | none =>
          match predProj P.known T j key fi with
          | some (i, T1) => symCode P n s (σ.insert x i) k T1
          | none => none
      | none => none
    | .bind x (.prim p as) k =>
      match argNodes σ T as with
      | some (ids, T1) =>
        match symPrim T1 p ids with
        | some (i, T2) => symCode P n s (σ.insert x i) k T2
        | none =>
          match symBoolPrim P T1 p ids with
          | some (i, T2) => symCode P n s (σ.insert x i) k T2
          | none => none
      | none => none
    | .ret a => argNode σ T a
    | .tcall f as =>
      match argNodes σ T as with
      | some (ids, T1) =>
        match n with
        | 0 => none
        | n' + 1 =>
          match P.fun? f with
          | some fd =>
            if ids.length = fd.params.length then
              symCode P n' s (bindIds .leaf (fd.params.map (·.1)) ids) fd.body T1
            else none
          | none => none
      | none => none
    | .case x alts d =>
      match σ.get? x with
      | some j =>
        match caseKey P.known T j with
        | some key =>
          match pickAlt key alts d with
          | some body => symCode P n s σ body T
          | none => none
        | none => none
      | none => none
    | _ => none

/-! ## Soundness -/

/-- Every variable of `σ` is bound in `ρ` to the value its node denotes. -/
def EnvRel (T : Tab) (ins : List Val) (σ : Src.NatMap Nat) (ρ : Env) : Prop :=
  ∀ x i, σ.get? x = some i → ∃ v, ρ.get? x = some v ∧ Den T ins i v

theorem EnvRel.ext {T T' : Tab} {ins : List Val} {σ : Src.NatMap Nat} {ρ : Env}
    (h : EnvRel T ins σ ρ) (hx : Ext T T') : EnvRel T' ins σ ρ := fun x i hi =>
  let ⟨v, hv, hd⟩ := h x i hi
  ⟨v, hv, hd.ext hx⟩

theorem EnvRel.insert {T : Tab} {ins : List Val} {σ : Src.NatMap Nat} {ρ : Env}
    (h : EnvRel T ins σ ρ) (x : Var) {i : Nat} {v : Val} (hd : Den T ins i v) :
    EnvRel T ins (σ.insert x i) (ρ.insert x v) := by
  intro y j hj
  rw [Src.NatMap.get?_insert] at hj ⊢
  by_cases hy : y = x
  · simp only [hy, ↓reduceIte, Option.some.injEq] at hj ⊢
    subst hj
    exact ⟨v, rfl, hd⟩
  · simp only [hy, ↓reduceIte] at hj ⊢
    exact h y j hj

theorem EnvRel.bindAll {T : Tab} {ins : List Val} :
    ∀ {σ : Src.NatMap Nat} {ρ : Env} {xs : List Var} {ids : List Nat} {vs : List Val},
      EnvRel T ins σ ρ → List.Forall₂ (Den T ins) ids vs →
      EnvRel T ins (bindIds σ xs ids) (Fir.bindAll ρ xs vs)
  | _, _, [], _, _, h, _ => by
    simp only [bindIds, Fir.bindAll]; exact h
  | _, _, _ :: _, [], [], h, .nil => by
    simp only [bindIds, Fir.bindAll]; exact h
  | _, _, x :: _, _ :: _, _ :: _, h, .cons hd rest => by
    simp only [bindIds, Fir.bindAll]
    exact EnvRel.bindAll (h.insert x hd) rest

theorem EnvRel.empty (T : Tab) (ins : List Val) : EnvRel T ins .leaf .leaf := by
  intro x i h
  simp [Src.NatMap.get?] at h

#guard argNode .leaf [] .erased == some (0, [.erased])
#guard (symPrim [.erased, .lit 2] .natMul [0, 1]).isNone

theorem argNode_sound {T T' : Tab} {ins : List Val} {σ : Src.NatMap Nat} {ρ : Env}
    (hrel : EnvRel T ins σ ρ) {a : Arg} {i : Nat} (h : argNode σ T a = some (i, T')) :
    Ext T T' ∧ ∃ v, a.eval ρ = some v ∧ Den T' ins i v := by
  cases a with
  | var x =>
    simp only [argNode, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨j, hj, hji, rfl⟩ := h
    subst hji
    obtain ⟨v, hv, hd⟩ := hrel x j hj
    exact ⟨Ext.refl T, v, hv, hd⟩
  | lit l =>
    cases l with
    | nat n =>
      simp only [argNode, Option.some.injEq] at h
      obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .lit n)
      rw [h] at hget hext
      exact ⟨hext, _, rfl, den_lit hget⟩
    | str _ => simp [argNode] at h
  | erased =>
    simp only [argNode, Option.some.injEq] at h
    obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .erased)
    rw [h] at hget hext
    exact ⟨hext, .erased, rfl, den_of_node (F := 0) hget rfl⟩

theorem argNodes_sound {ins : List Val} {σ : Src.NatMap Nat} {ρ : Env} :
    ∀ {T T' : Tab} {as : List Arg} {ids : List Nat}, EnvRel T ins σ ρ →
      argNodes σ T as = some (ids, T') →
      Ext T T' ∧ ∃ vs, evalArgs ρ as = some vs ∧ List.Forall₂ (Den T' ins) ids vs
  | T, T', [], ids, _, h => by
    simp only [argNodes, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, [], rfl, .nil⟩
  | T, T', a :: as, ids, hrel, h => by
    simp only [argNodes] at h
    split at h
    · next i T1 h1 =>
      split at h
      · next is T2 h2 =>
        cases h
        obtain ⟨hx1, v, hv, hd⟩ := argNode_sound hrel h1
        obtain ⟨hx2, vs, hvs, hds⟩ := argNodes_sound (hrel.ext hx1) h2
        refine ⟨hx1.trans hx2, v :: vs, ?_, .cons (hd.ext hx2) hds⟩
        simp only [evalArgs, hv, hvs]
      · cases h
    · cases h

theorem pickAlt_sound {P : Program} {k : Nat} {ρ : Env} {J : List JEntry} {key : Key.CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {body : Code}, pickAlt key alts d = some body →
      evalAlts P k ρ J key alts d = eval P k ρ J body
  | [], d, body, h => by
    simp only [pickAlt] at h
    subst h
    rw [evalAlts]
  | .mk key' b :: rest, d, body, h => by
    simp only [pickAlt] at h
    rw [evalAlts]
    split at h
    · next hk => cases h; simp [hk]
    · next hk => simp only [hk, ↓reduceIte]; exact pickAlt_sound h

theorem fieldsOf_sound {T : Tab} {ins : List Val} {j : Nat} {key : Key.CtorKey}
    {ids : List Nat} {v : Val} (h : fieldsOf T j key = some ids) (hd : Den T ins j v) :
    ∃ c vs, v = .ctor c vs ∧ c.key = key ∧ List.Forall₂ (Den T ins) ids vs := by
  unfold fieldsOf at h
  split at h
  · next c ids' hj =>
    split at h
    · next hk =>
      cases h
      obtain ⟨vs, rfl, hvs⟩ := den_ctor_inv hj hd
      exact ⟨c, vs, rfl, hk, hvs⟩
    · cases h
  · next j' key' ids' hj =>
    split at h
    · next hk =>
      cases h
      obtain ⟨c, vs, rfl, hck, hvs⟩ := den_param_inv hj hd
      exact ⟨c, vs, rfl, hck.trans hk, hvs⟩
    · cases h
  · cases h

theorem ctorKeyOf_sound {T : Tab} {ins : List Val} {j : Nat} {key : Key.CtorKey} {v : Val}
    (h : ctorKeyOf T j = some key) (hd : Den T ins j v) :
    ∃ c vs, v = .ctor c vs ∧ c.key = key := by
  unfold ctorKeyOf at h
  split at h
  · next c ids hj =>
    cases h
    obtain ⟨vs, rfl, _⟩ := den_ctor_inv hj hd
    exact ⟨c, vs, rfl, rfl⟩
  · next j' key' ids hj =>
    cases h
    obtain ⟨c, vs, rfl, hck, _⟩ := den_param_inv hj hd
    exact ⟨c, vs, rfl, hck⟩
  · cases h

theorem caseKey_sound {K : Lam.Known} {T : Tab} {ins : List Val} {j : Nat} {key : Key.CtorKey}
    {v : Val} (h : caseKey K T j = some key) (hd : Den T ins j v) :
    ∃ fs, v.asCtor K = some (key, fs) := by
  unfold caseKey at h
  split at h
  · next key' hk =>
    cases h
    obtain ⟨c, vs, rfl, hck⟩ := ctorKeyOf_sound hk hd
    exact ⟨vs, by simp [Val.asCtor, hck]⟩
  · split at h
    · next hj =>
      rw [den_lit_inv hj hd]
      exact ⟨[], by simp [Val.asCtor, h]⟩
    · next m hj =>
      rw [den_lit_inv hj hd]
      exact ⟨[.lit (.nat m)], by simp [Val.asCtor, h]⟩
    · cases h

theorem predProj_sound {K : Lam.Known} {T T' : Tab} {ins : List Val} {j : Nat}
    {key : Key.CtorKey} {fi i : Nat} {v : Val} (h : predProj K T j key fi = some (i, T'))
    (hd : Den T ins j v) :
    Ext T T' ∧ ∃ fs w, v.asCtor K = some (key, fs) ∧ fs[fi]? = some w ∧ Den T' ins i w := by
  unfold predProj at h
  split at h
  · next m hj =>
    split at h
    · next hc =>
      obtain ⟨hk, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .lit m)
      rw [h] at hget hext
      rw [den_lit_inv hj hd]
      exact ⟨hext, [.lit (.nat m)], .lit (.nat m), by simp [Val.asCtor, hk], rfl, den_lit hget⟩
    · cases h
  · cases h

theorem symBoolPrim_sound {P : Program} {T T' : Tab} {ins : List Val} {p : Lam.Prim}
    {ids : List Nat} {r : Nat} {vs : List Val} (h : symBoolPrim P T p ids = some (r, T'))
    (hargs : List.Forall₂ (Den T ins) ids vs) :
    Ext T T' ∧ ∃ v, primResult P p vs = .ok v ∧ Den T' ins r v := by
  unfold symBoolPrim at h
  split at h
  · next ns hns =>
    split at h
    · next b hsem =>
      split at h
      · next c hb =>
        split at h
        · next hc =>
          simp only [Option.some.injEq] at h
          obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .ctor c [])
          rw [h] at hget hext
          have hvs := litOf_vals (omap_eq_some_iff.mp hns) hargs
          refine ⟨hext, .ctor c [], ?_, den_ctor hget .nil (by simp [hc])⟩
          rw [hvs]
          simp only [primResult, natArgs_lits, hsem, hb, Sem.Result.ofOption]
        · cases h
      · cases h
    · cases h
  · cases h

theorem eval_bind_nocall {P : Program} {k : Nat} {ρ : Env} {J : List JEntry} {x : Var}
    {r : Rhs} {c' : Code} {v : Val} (hnc : ∀ f as, r ≠ .call f as)
    (hr : evalRhs P ρ r = .ok v) :
    eval P k ρ J (.bind x r c') = eval P k (ρ.insert x v) J c' := by
  rw [eval]
  · rw [hr]
  · intro f as h; exact hnc f as h

theorem evalCall_unfold {P : Program} {k : Nat} {f : FunId} {fd : Fun} {vs : List Val}
    (hf : P.fun? f = some fd) (hlen : vs.length = fd.params.length) :
    evalCall P (k + 1) f vs = eval P k (Fir.bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body := by
  rw [evalCall]
  simp only [hf, hlen, ↓reduceIte]

/-- **Simulation**: a successful symbolic execution with call-depth budget `n` predicts the
result of `Fir.eval` at every clock `k ≥ n`. -/
theorem symCode_sound (P : Program) (ins : List Val) :
    ∀ (s n : Nat) (σ : Src.NatMap Nat) (c : Code) (T T' : Tab) (r : Nat),
      symCode P n s σ c T = some (r, T') →
      ∀ (k : Nat) (ρ : Env) (J : List JEntry), n ≤ k → EnvRel T ins σ ρ →
        Ext T T' ∧ ∃ v, eval P k ρ J c = .ok v ∧ Den T' ins r v
  | 0, n, σ, c, T, T', r, h => by simp [symCode] at h
  | s + 1, n, σ, c, T, T', r, h => by
    intro k ρ J hnk hrel
    simp only [symCode] at h
    split at h
    · -- non-tail call
      next x f as k' =>
      split at h
      · next ids T1 hargs =>
        split at h
        · cases h
        · next n' =>
          split at h
          · next fd hfd =>
            split at h
            · next hlen =>
              split at h
              · next r2 T2 hbody =>
                obtain ⟨hx1, vs, hvs, hds⟩ := argNodes_sound hrel hargs
                obtain ⟨kk, rfl⟩ : ∃ kk, k = kk + 1 := ⟨k - 1, by omega⟩
                have hlen' : vs.length = fd.params.length := by
                  rw [← hds.length_eq, hlen]
                obtain ⟨hx2, w, hw, hdw⟩ := symCode_sound P ins s n' _ fd.body T1 T2 r2 hbody
                  kk _ [] (by omega) (EnvRel.bindAll (EnvRel.empty T1 ins) hds)
                obtain ⟨hx3, v, hv, hdv⟩ := symCode_sound P ins s (n' + 1) _ k' T2 T' r h
                  (kk + 1) (ρ.insert x w) J hnk ((hrel.ext (hx1.trans hx2)).insert x hdw)
                refine ⟨hx1.trans (hx2.trans hx3), v, ?_, hdv⟩
                rw [eval]
                simp only [hvs]
                rw [evalCall_unfold hfd hlen', hw]
                exact hv
              · cases h
            · cases h
          · cases h
      · cases h
    · -- bind arg
      next x a k' =>
      split at h
      · next i T1 ha =>
        obtain ⟨hx1, v, hv, hd⟩ := argNode_sound hrel ha
        obtain ⟨hx2, w, hw, hdw⟩ := symCode_sound P ins s n _ k' T1 T' r h k (ρ.insert x v) J hnk
          ((hrel.ext hx1).insert x hd)
        refine ⟨hx1.trans hx2, w, ?_, hdw⟩
        rw [eval_bind_nocall (v := v) (fun _ _ h => by cases h)
          (by simp only [evalRhs, hv, Sem.Result.ofOption])]
        exact hw
      · cases h
    · -- bind ctor
      next x ci as k' =>
      split at h
      · next ids T1 hargs =>
        split at h
        · next hlen =>
          obtain ⟨hget, hext⟩ := intern_spec (T := T1) (nd := .ctor ci ids)
          obtain ⟨hx1, vs, hvs, hds⟩ := argNodes_sound hrel hargs
          have hvl : vs.length = ci.arity := by rw [← hds.length_eq, hlen]
          have hd : Den (intern T1 (.ctor ci ids)).2 ins (intern T1 (.ctor ci ids)).1 (.ctor ci vs) :=
            den_ctor hget (hds.imp fun {_ _} h => h.ext hext) hvl
          obtain ⟨hx2, w, hw, hdw⟩ := symCode_sound P ins s n _ k' _ T' r h k
            (ρ.insert x (.ctor ci vs)) J hnk (((hrel.ext hx1).ext hext).insert x hd)
          refine ⟨hx1.trans (hext.trans hx2), w, ?_, hdw⟩
          rw [eval_bind_nocall (v := .ctor ci vs) (fun _ _ h => by cases h)
            (by simp only [evalRhs, hvs, hvl, ↓reduceIte])]
          exact hw
        · cases h
      · cases h
    · -- bind proj
      next x y key fi k' =>
      split at h
      · next j hj =>
        split at h
        · next ids hids =>
          split at h
          · next i hi =>
            obtain ⟨v, hv, hdv⟩ := hrel y j hj
            obtain ⟨c, vs, rfl, hck, hvs⟩ := fieldsOf_sound hids hdv
            obtain ⟨w, hw, hdw⟩ : ∃ w, vs[fi]? = some w ∧ Den T ins i w := by
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
              have hlt' : fi < vs.length := by rw [← hvs.length_eq]; exact hlt
              exact ⟨vs[fi], List.getElem?_eq_getElem hlt', hvs.get hlt hlt'⟩
            obtain ⟨hx2, u, hu, hdu⟩ := symCode_sound P ins s n _ k' T T' r h k
              (ρ.insert x w) J hnk (hrel.insert x hdw)
            refine ⟨hx2, u, ?_, hdu⟩
            rw [eval_bind_nocall (v := w) (fun _ _ h => by cases h)
              (by simp only [evalRhs, hv, Val.asCtor, hck, ↓reduceIte, hw,
                    Sem.Result.ofOption])]
            exact hu
          · cases h
        · split at h
          · next i T1 hpp =>
            obtain ⟨v, hv, hdv⟩ := hrel y j hj
            obtain ⟨hx1, fs, w, hac, hw, hdw⟩ := predProj_sound hpp hdv
            obtain ⟨hx2, u, hu, hdu⟩ := symCode_sound P ins s n _ k' T1 T' r h k
              (ρ.insert x w) J hnk ((hrel.ext hx1).insert x hdw)
            refine ⟨hx1.trans hx2, u, ?_, hdu⟩
            rw [eval_bind_nocall (v := w) (fun _ _ h => by cases h)
              (by simp only [evalRhs, hv, hac, ↓reduceIte, hw, Sem.Result.ofOption])]
            exact hu
          · cases h
      · cases h
    · -- bind prim
      next x p as k' =>
      split at h
      · next ids T1 hargs =>
        split at h
        · next i T2 hp =>
          obtain ⟨hx1, vs, hvs, hds⟩ := argNodes_sound hrel hargs
          obtain ⟨hx2, ns, m, rfl, hsem, hdm⟩ := symPrim_sound hp hds
          obtain ⟨hx3, w, hw, hdw⟩ := symCode_sound P ins s n _ k' T2 T' r h k
            (ρ.insert x (.lit (.nat m))) J hnk (((hrel.ext hx1).ext hx2).insert x hdm)
          refine ⟨hx1.trans (hx2.trans hx3), w, ?_, hdw⟩
          rw [eval_bind_nocall (v := .lit (.nat m)) (fun _ _ h => by cases h)
            (by simp only [evalRhs, hvs, primResult, natArgs_lits, hsem])]
          exact hw
        · split at h
          · next i T2 hp =>
            obtain ⟨hx1, vs, hvs, hds⟩ := argNodes_sound hrel hargs
            obtain ⟨hx2, m, hm, hdm⟩ := symBoolPrim_sound hp hds
            obtain ⟨hx3, w, hw, hdw⟩ := symCode_sound P ins s n _ k' T2 T' r h k
              (ρ.insert x m) J hnk (((hrel.ext hx1).ext hx2).insert x hdm)
            refine ⟨hx1.trans (hx2.trans hx3), w, ?_, hdw⟩
            rw [eval_bind_nocall (v := m) (fun _ _ h => by cases h)
              (by simp only [evalRhs, hvs, hm])]
            exact hw
          · cases h
      · cases h
    · -- ret
      next a =>
      obtain ⟨hx, v, hv, hd⟩ := argNode_sound hrel h
      refine ⟨hx, v, ?_, hd⟩
      rw [eval]
      simp [hv, Sem.Result.ofOption]
    · -- tail call
      next f as =>
      split at h
      · next ids T1 hargs =>
        split at h
        · cases h
        · next n' =>
          split at h
          · next fd hfd =>
            split at h
            · next hlen =>
              obtain ⟨hx1, vs, hvs, hds⟩ := argNodes_sound hrel hargs
              obtain ⟨kk, rfl⟩ : ∃ kk, k = kk + 1 := ⟨k - 1, by omega⟩
              have hlen' : vs.length = fd.params.length := by
                rw [← hds.length_eq, hlen]
              obtain ⟨hx2, w, hw, hdw⟩ := symCode_sound P ins s n' _ fd.body T1 T' r h
                kk _ [] (by omega) (EnvRel.bindAll (EnvRel.empty T1 ins) hds)
              refine ⟨hx1.trans hx2, w, ?_, hdw⟩
              rw [eval]
              simp only [hvs]
              rw [evalCall_unfold hfd hlen', hw]
            · cases h
          · cases h
      · cases h
    · -- case
      next x alts d =>
      split at h
      · next j hj =>
        split at h
        · next key hkey =>
          split at h
          · next body hbody =>
            obtain ⟨v, hv, hdv⟩ := hrel x j hj
            obtain ⟨fs, hac⟩ := caseKey_sound hkey hdv
            obtain ⟨hx, w, hw, hdw⟩ := symCode_sound P ins s n σ body T T' r h k ρ J hnk hrel
            refine ⟨hx, w, ?_, hdw⟩
            rw [eval]
            simp only [hv, hac]
            rw [pickAlt_sound hbody]
            exact hw
          · cases h
        · cases h
      · cases h
    · cases h

end IxCC.AiurBackend.FirSym
