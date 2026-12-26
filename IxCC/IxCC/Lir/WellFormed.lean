import IxCC.Lir.Graph
import Std.Data.HashMap

/-!
# Well-formed Lir

The decidable conditions the allocator and layout rely on. Validator
soundness does not need them, and neither does the semantics.

1. `main` and every called function exist, with matching arities: call
   arguments and results, tail-call arguments and results, `ret` values and
   edge arguments against block parameters.
2. The entry block has no parameters and no predecessors.
3. No critical edges: an edge whose source has several outgoing edges never
   enters a block with several incoming edges (counted with multiplicity).
4. Every block is reachable from the entry.
5. SSA: each register is defined once (function parameters, block
   parameters, statement and call results, `brOvf` results), and each
   definition dominates its uses. Within a block the order is: parameters,
   then each statement's uses before its definitions, then the terminator's
   operands, its definition, and the edge arguments (so edge arguments may
   read `brOvf`'s result).
6. Every displacement fits a signed 32-bit field.
7. No `Base.ctx` store reaches the context's `entrySp` or `stackLimit` cell
   (`ctx − 64`, `ctx − 56`), which the failure exit and the prologue read.
   Without an index the store's bytes `[disp, disp + w)` must miss
   `[−64, −48)`; with an index the displacement must be at least −48. (That
   an index does not wrap, and that stores through registers stay in the
   heap, are runtime invariants, not syntax.)

`Program.check` names the first violation. -/

namespace IxCC.Lir

def fitsI32 (d : Int) : Bool := decide (-2147483648 ≤ d ∧ d < 2147483648)

/-- A `Base.ctx` store of `bytes` bytes that may write `entrySp` or
`stackLimit` (condition 7). -/
def Addr.hitsProtectedCtx (m : Addr) (bytes : Nat) : Bool :=
  m.base == some .ctx && decide (m.disp < -48) &&
    (m.index.isSome || decide (-64 < m.disp + bytes))

/-- Position of a definition or use within its block (see the module note). -/
private def paramPos : Nat := 0
private def stmtUsePos (i : Nat) : Nat := 2 * i + 1
private def stmtDefPos (i : Nat) : Nat := 2 * i + 2
private def termUsePos (b : Block) : Nat := 2 * b.body.size + 1
private def termDefPos (b : Block) : Nat := 2 * b.body.size + 2
private def edgeUsePos (b : Block) : Nat := 2 * b.body.size + 3

namespace Func

private def site (fi : FunId) (f : Func) (b : Label) : String :=
  s!"function {fi}{if f.name.isEmpty then "" else s!" ({f.name})"} block {b}"

/-- Structure, arities and displacements (conditions 1–3 and 6). -/
def checkShape (p : Program) (fi : FunId) (f : Func) : Except String Unit := do
  let n := f.blocks.size
  if n == 0 then throw s!"function {fi} has no blocks"
  unless f.blocks[0]!.params.isEmpty do throw s!"{site fi f 0}: the entry block has parameters"
  let preds := f.predCounts
  for h : b in [:n] do
    let block := f.blocks[b]
    let edges := block.term.edges
    for e in edges do
      match f.blocks[e.target]? with
      | none => throw s!"{site fi f b}: edge to missing block {e.target}"
      | some target =>
          if e.target == 0 then throw s!"{site fi f b}: edge to the entry block"
          unless e.args.length == target.params.length do
            throw s!"{site fi f b}: edge to block {e.target} passes {e.args.length} arguments for {target.params.length} parameters"
          if edges.length ≥ 2 && preds[e.target]! ≥ 2 then
            throw s!"{site fi f b}: critical edge to block {e.target}"
    for h : i in [:block.body.size] do
      let stmt := block.body[i]
      for m in stmt.addrs do
        unless fitsI32 m.disp do throw s!"{site fi f b} statement {i}: displacement {m.disp} does not fit i32"
      if let .store w m _ := stmt then
        if m.hitsProtectedCtx w.bytes then
          throw s!"{site fi f b} statement {i}: store may reach the context's entrySp or stackLimit cell"
      if let .call rs g as := stmt then
        match p.funcs[g]? with
        | none => throw s!"{site fi f b} statement {i}: call to missing function {g}"
        | some callee =>
            unless as.length == callee.params.length do
              throw s!"{site fi f b} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
            unless rs.length == callee.results do
              throw s!"{site fi f b} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
    match block.term with
    | .ret as =>
        unless as.length == f.results do
          throw s!"{site fi f b}: returns {as.length} values of {f.results}"
    | .tail g as =>
        match p.funcs[g]? with
        | none => throw s!"{site fi f b}: tail call to missing function {g}"
        | some callee =>
            unless as.length == callee.params.length do
              throw s!"{site fi f b}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
            unless callee.results == f.results do
              throw s!"{site fi f b}: tail call to {g} returns {callee.results} values of {f.results}"
    | _ => pure ()

/-- The largest register a function defines (its parameters, block parameters,
statement and terminator definitions), plus one; `0` if it defines none. -/
def defBound (f : Func) : Nat :=
  let top (m : Nat) (xs : List VReg) : Nat := xs.foldl (fun m x => max m (x + 1)) m
  f.blocks.toList.foldl (init := top 0 f.params) fun m block =>
    let m := top m block.params
    let m := block.body.toList.foldl (fun m s => top m s.defs) m
    top m block.term.defs

/-- The definition sites of registers, by register: a dense array of
`Option (Label × position)` indexed by register (`VReg` is a `Nat`), sized by
`defBound`. Kernel-evaluable (no hash map): `RcReplay.runUnified` reaches `checkSsa`. -/
abbrev DefSites := Array (Option (Label × Nat))

def DefSites.get? (defs : DefSites) (x : VReg) : Option (Label × Nat) :=
  if h : x < defs.size then defs[x] else none

/-- Unique definitions dominating their uses (conditions 4 and 5). -/
def checkSsa (fi : FunId) (f : Func) : Except String Unit := do
  let n := f.blocks.size
  let order := f.rpo
  unless order.size == n do
    let reachable := f.rpoIndex
    let missing := (List.range n).filter fun b => (reachable[b]!).isNone
    throw s!"function {fi}: unreachable blocks {missing}"
  let mut defs : DefSites := Array.replicate f.defBound none
  let define (defs : DefSites) (x : VReg) (b pos : Nat) : Except String DefSites :=
    if (defs.get? x).isSome then throw s!"{site fi f b}: v{x} is defined twice"
    else pure (defs.set! x (some (b, pos)))
  for x in f.params do defs ← define defs x 0 paramPos
  for h : b in [:n] do
    let block := f.blocks[b]
    for x in block.params do defs ← define defs x b paramPos
    for h : i in [:block.body.size] do
      for x in block.body[i].defs do defs ← define defs x b (stmtDefPos i)
    for x in block.term.defs do defs ← define defs x b (termDefPos block)
  let doms := f.dominators
  let check (b pos : Nat) (x : VReg) : Except String Unit :=
    match defs.get? x with
    | none => throw s!"{site fi f b}: v{x} is used but never defined"
    | some (db, dpos) =>
        if (db == b && dpos < pos) || (db != b && dominates doms db b) then pure ()
        else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
  for h : b in [:n] do
    let block := f.blocks[b]
    for h : i in [:block.body.size] do
      for x in block.body[i].uses do check b (stmtUsePos i) x
    for x in block.term.uses do check b (termUsePos block) x
    for x in block.term.edgeUses do check b (edgeUsePos block) x

end Func

def Program.check (p : Program) : Except String Unit := do
  unless p.main < p.funcs.size do throw s!"main function {p.main} is missing"
  for h : fi in [:p.funcs.size] do
    p.funcs[fi].checkShape p fi
    p.funcs[fi].checkSsa fi

def Program.wellFormed (p : Program) : Bool := p.check.toBool

/-- Well-formed Lir (decidable). -/
def WellFormed (p : Program) : Prop := p.wellFormed = true

instance (p : Program) : Decidable (WellFormed p) := inferInstanceAs (Decidable (_ = true))

/-! ## `O(V + E + Stmts)` compiled fast path for `Func.checkSsa` and parallel `Program.check` -/

private theorem except_bind_unit_eq_ok_iff {a b : Except String Unit} :
    (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a with
  | error e => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

private theorem except_bind_pure_unit (a : Except String Unit) :
    (a >>= fun _ => (pure () : Except String Unit)) = a := by
  cases a with
  | error _ => rfl
  | ok u => cases u; rfl

private theorem list_forIn_unit_eq_ok_iff {α : Type} :
    ∀ (xs : List α) (body : α → Except String Unit),
      (forIn xs PUnit.unit (fun a _ => do body a; pure (.yield ())) : Except String Unit) = .ok () ↔
      ∀ a ∈ xs, body a = .ok ()
  | [], _ => by simp [pure, Except.pure]
  | x :: xs, body => by
    rw [List.forIn_cons]
    have hstep : ∀ (e : Except String Unit) (k : ForInStep Unit → Except String Unit),
        ((do e; pure (ForInStep.yield ())) >>= k) =
        match e with | .error msg => .error msg | .ok () => k (.yield ()) := by
      intro e k; cases e with | error _ => rfl | ok u => cases u; rfl
    rw [hstep]
    cases hx : body x with
    | error e =>
      constructor
      · intro h; cases h
      · intro hall; have h0 := hall x (List.mem_cons_self ..); rw [hx] at h0; cases h0
    | ok u =>
      cases u
      dsimp only
      rw [list_forIn_unit_eq_ok_iff xs body]
      constructor
      · intro hrest a ha
        rcases List.mem_cons.1 ha with rfl | hm
        · exact hx
        · exact hrest a hm
      · intro hall a ha
        exact hall a (List.mem_cons_of_mem x ha)

private theorem list_forIn'_unit_eq_ok_iff {α : Type} :
    ∀ (xs : List α) (body : (a : α) → a ∈ xs → Except String Unit),
      (forIn' xs PUnit.unit (fun a ha _ => do body a ha; pure (.yield ())) : Except String Unit) = .ok () ↔
      ∀ (a : α) (ha : a ∈ xs), body a ha = .ok ()
  | [], _ => by simp [pure, Except.pure]
  | x :: xs, body => by
    rw [List.forIn'_cons]
    have hstep : ∀ (e : Except String Unit) (k : ForInStep Unit → Except String Unit),
        ((do e; pure (ForInStep.yield ())) >>= k) =
        match e with | .error msg => .error msg | .ok () => k (.yield ()) := by
      intro e k; cases e with | error _ => rfl | ok u => cases u; rfl
    rw [hstep]
    cases hx : body x (List.mem_cons_self ..) with
    | error e =>
      constructor
      · intro h; cases h
      · intro hall; have h0 := hall x (List.mem_cons_self ..); rw [hx] at h0; cases h0
    | ok u =>
      cases u
      dsimp only
      rw [list_forIn'_unit_eq_ok_iff xs (fun a ha => body a (List.mem_cons_of_mem x ha))]
      constructor
      · intro hrest a ha
        cases ha with
        | head => exact hx
        | tail _ hm => exact hrest a hm
      · intro hall a ha
        exact hall a (List.mem_cons_of_mem x ha)

private theorem range_forIn'_unit_eq_ok_iff {n : Nat}
    (body : (i : Nat) → i ∈ [:n] → Except String Unit) :
    (forIn' [:n] PUnit.unit (fun j hj _ => do body j hj; pure (.yield ())) : Except String Unit) = .ok () ↔
    ∀ (j : Nat) (hj : j < n), body j ⟨Nat.zero_le j, hj, by dsimp; omega⟩ = .ok () := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range', list_forIn'_unit_eq_ok_iff]
  have hsz : [:n].size = n := by simp [Std.Legacy.Range.size]
  constructor
  · intro h j hj
    have hmem : j ∈ List.range' [:n].start [:n].size [:n].step := by
      rw [hsz]; exact List.mem_range'.2 ⟨j, hj, by dsimp; omega⟩
    exact h j hmem
  · intro h j hmem
    have hlt : j < n := by
      rw [hsz] at hmem
      obtain ⟨k, hk, heq⟩ := List.mem_range'.1 hmem
      dsimp only at heq
      omega
    exact h j hlt

namespace Func

/-- Compute `f.rpoIndex` from a precomputed `order := f.rpo` in `O(V)`. -/
private def rpoIndexOf (n : Nat) (order : Array Label) : Array (Option Nat) := Id.run do
  let mut index := Array.replicate n none
  for h : i in [:order.size] do
    let b := order[i]
    if b < index.size then index := index.set! b (some i)
  return index

private theorem rpoIndexOf_eq (f : Func) : rpoIndexOf f.blocks.size f.rpo = f.rpoIndex := rfl

/-- Interval containment `tin[d] ≤ tin[b] ∧ tout[b] ≤ tout[d]` on Euler-tour timestamps. -/
private def domInt (tin tout : Array Nat) (d b : Nat) : Bool :=
  decide (tin[d]?.getD 0 ≤ tin[b]?.getD 0 && tout[b]?.getD 0 ≤ tout[d]?.getD 0)

private theorem domInt_refl (tin tout : Array Nat) (x : Nat) : domInt tin tout x x = true := by
  simp [domInt]

private theorem domInt_trans (tin tout : Array Nat) {a b c : Nat}
    (h1 : domInt tin tout a b = true) (h2 : domInt tin tout b c = true) :
    domInt tin tout a c = true := by
  simp only [domInt, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h2.2 h1.2⟩

private def popClosed (tout : Array Nat) (t : Nat) : List Nat → List Nat
  | [] => []
  | x :: rest => if tout[x]?.getD 0 ≤ t then popClosed tout t rest else x :: rest

private def checkStackGo (parent tin tout inv : Array Nat) (n : Nat) :
    Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | rem + 1, t, stk =>
    let stk' := popClosed tout t stk
    let u := inv[t]?.getD n
    let tu := tin[u]?.getD n
    let ou := tout[u]?.getD 0
    if u < n && tu == t && t < ou then
      if t == 0 then
        if u == 0 && stk'.isEmpty then
          checkStackGo parent tin tout inv n rem (t + 1) [u]
        else false
      else
        match stk' with
        | [] => false
        | p :: _ =>
          let op := tout[p]?.getD 0
          if parent[u]?.getD n == p && ou ≤ op then
            checkStackGo parent tin tout inv n rem (t + 1) (u :: stk')
          else false
    else false

private def allRangeGo (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => p i && allRangeGo p rem (i + 1)

private theorem allRangeGo_sound (p : Nat → Bool) :
    ∀ (rem i : Nat), allRangeGo p rem i = true → ∀ j, i ≤ j → j < i + rem → p j = true
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, i, h, j, h1, h2 => by
    simp only [allRangeGo, Bool.and_eq_true] at h
    by_cases hj : j = i
    · subst hj; exact h.1
    · exact allRangeGo_sound p rem (i + 1) h.2 j (by omega) (by omega)

/-- `O(V + E)` validator for a candidate dominator tree `(parent, tin, tout, inv)`. -/
private def validateDomTree (f : Func) (rpoIdx : Array (Option Nat))
    (parent tin tout inv : Array Nat) : Bool :=
  let n := f.blocks.size
  n > 0 &&
  rpoIdx.size == n &&
  parent.size == n &&
  tin.size == n &&
  tout.size == n &&
  inv.size == n &&
  allRangeGo (fun b => (rpoIdx[b]?.join).isSome) n 0 &&
  allRangeGo (fun x =>
    let t := tin[x]?.getD n
    t < n && inv[t]?.getD n == x) n 0 &&
  checkStackGo parent tin tout inv n n 0 [] &&
  allRangeGo (fun p =>
    if h : p < f.blocks.size then
      f.blocks[p].term.succs.all fun s =>
        if s < n && s != 0 then
          let id := parent[s]?.getD n
          id < n && domInt tin tout id p
        else true
    else true) n 0

/-! ### Soundness of `validateDomTree` against `Func.dominators` -/

private def StkInv (tin tout : Array Nat) (n t : Nat) (stk : List Nat) : Prop :=
  (∀ d, d < n → tin[d]?.getD n < t → t < tout[d]?.getD 0 → d ∈ stk) ∧
  stk.Pairwise (fun a b => tin[b]?.getD 0 < tin[a]?.getD 0 ∧ tout[a]?.getD 0 ≤ tout[b]?.getD 0) ∧
  (∀ x, x ∈ stk → tin[x]?.getD 0 < t)

private theorem popClosed_inv (tin tout : Array Nat) (n t : Nat) (stk : List Nat)
    (h : StkInv tin tout n t stk) :
    StkInv tin tout n t (popClosed tout t stk) := by
  induction stk with
  | nil => exact h
  | cons x rest ih =>
    simp only [popClosed]
    split
    · rename_i hle
      obtain ⟨hA, hB, hC⟩ := h
      apply ih
      refine ⟨?_, (List.pairwise_cons.1 hB).2, fun y hy => hC y (List.mem_cons_of_mem x hy)⟩
      intro d hd htin htout
      have hmem := hA d hd htin htout
      rcases List.mem_cons.1 hmem with rfl | hrest
      · omega
      · exact hrest
    · exact h

private theorem checkStackGo_sound (parent tin tout inv : Array Nat) (n : Nat) (hnPos : 0 < n)
    (hbij : ∀ x, x < n → tin[x]?.getD n < n ∧ inv[tin[x]?.getD n]?.getD n = x) :
    ∀ (rem t : Nat) (stk : List Nat),
      t + rem = n →
      StkInv tin tout n t stk →
      checkStackGo parent tin tout inv n rem t stk = true →
      (t = 0 → inv[0]?.getD n = 0 ∧ tin[0]?.getD 0 = 0) ∧
      (∀ u, u < n → t ≤ tin[u]?.getD n → tin[u]?.getD n ≠ 0 →
        ∀ d, d < n → d ≠ u → domInt tin tout d u = true →
          domInt tin tout d (parent[u]?.getD n) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro t stk htr _ _
    refine ⟨fun ht0 => by omega, fun u hu hle => by
      have := (hbij u hu).1
      omega⟩
  | succ rem ih =>
    intro t stk htr hinv hchk
    have hlt : t < n := by omega
    have hinv' := popClosed_inv tin tout n t stk hinv
    simp only [checkStackGo] at hchk
    generalize hstk' : popClosed tout t stk = stk' at hinv' hchk
    generalize huDef : inv[t]?.getD n = u at hchk
    generalize htuDef : tin[u]?.getD n = tu at hchk
    generalize houDef : tout[u]?.getD 0 = ou at hchk
    by_cases hcond : (u < n && (tu == t) && t < ou) = true
    · simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨huLt, htuEq⟩, htouGt⟩ := hcond
      have htin0u : tin[u]?.getD 0 = t := by
        cases hget : tin[u]? with
        | none => rw [hget] at htuDef; simp at htuDef; omega
        | some v => rw [hget] at htuDef; simp at htuDef ⊢; omega
      have htin_inj : ∀ d, d < n → tin[d]?.getD 0 = t → d = u := by
        intro d hd htd0
        have hbd := hbij d hd
        have htdn : tin[d]?.getD n = t := by
          cases hget : tin[d]? with
          | none => rw [hget] at hbd; simp at hbd
          | some v => rw [hget] at htd0; simp at htd0 ⊢; exact htd0
        rw [← huDef, ← htdn]
        exact hbd.2.symm
      by_cases ht0 : t = 0
      · subst ht0
        simp only [beq_self_eq_true, ↓reduceIte] at hchk
        by_cases hz : (u == 0 && stk'.isEmpty) = true
        · simp only [hz, ↓reduceIte] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hz
          obtain ⟨hu0, _⟩ := hz
          have hinvNext : StkInv tin tout n 1 [u] := by
            refine ⟨?_, List.pairwise_singleton _ _, fun x hx => ?_⟩
            · intro d hd htin htout
              have hd0 : tin[d]?.getD n = 0 := by omega
              have hdu : d = u := by rw [← huDef, ← hd0]; exact (hbij d hd).2.symm
              simp [hdu]
            · rcases List.mem_singleton.1 hx with rfl
              omega
          obtain ⟨_, hrest⟩ := ih 1 [u] (by omega) hinvNext hchk
          refine ⟨fun _ => ?_, ?_⟩
          · subst hu0
            exact ⟨huDef, htin0u⟩
          · intro w hw _ htwNe d hd hdw hdom
            exact hrest w hw (by omega) htwNe d hd hdw hdom
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hchk
      · have ht0b : (t == 0) = false := beq_false_of_ne ht0
        simp only [ht0b, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hstk'Eq : stk' with
        | nil => rw [hstk'Eq] at hchk; cases hchk
        | cons p ps =>
          rw [hstk'Eq] at hchk hinv'
          simp only at hchk
          by_cases hpcond : ((parent[u]?.getD n == p) && decide (ou ≤ tout[p]?.getD 0)) = true
          · simp only [hpcond, ↓reduceIte] at hchk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpcond
            obtain ⟨hparEq, houLeOp⟩ := hpcond
            obtain ⟨hA, hB, hC⟩ := hinv'
            have hinvNext : StkInv tin tout n (t + 1) (u :: p :: ps) := by
              refine ⟨?_, ?_, ?_⟩
              · intro d hd htinD htoutD
                by_cases hdt : tin[d]?.getD n = t
                · have hdu : d = u := by rw [← huDef, ← hdt]; exact (hbij d hd).2.symm
                  simp [hdu]
                · exact List.mem_cons_of_mem u (hA d hd (by omega) (by omega))
              · rw [List.pairwise_cons]
                refine ⟨fun x hx => ⟨?_, ?_⟩, hB⟩
                · have hxt := hC x hx
                  omega
                · rcases List.mem_cons.1 hx with rfl | hps
                  · omega
                  · have hpx := (List.pairwise_cons.1 hB).1 x hps
                    omega
              · intro x hx
                rcases List.mem_cons.1 hx with rfl | hmem
                · omega
                · exact Nat.lt_succ_of_lt (hC x hmem)
            obtain ⟨_, hrest⟩ := ih (t + 1) (u :: p :: ps) (by omega) hinvNext hchk
            refine ⟨fun h0 => absurd h0 ht0, ?_⟩
            intro w hw htwGe htwNe d hd hdw hdom
            by_cases htwt : tin[w]?.getD n = t
            · have hwu : w = u := by rw [← huDef, ← htwt]; exact (hbij w hw).2.symm
              subst hwu
              rw [hparEq]
              simp only [domInt, decide_eq_true_eq, Bool.and_eq_true] at hdom
              have hdTinLt : tin[d]?.getD n < t := by
                have hdn := (hbij d hd).1
                have hd0 : tin[d]?.getD 0 = tin[d]?.getD n := by
                  cases hg : tin[d]? with
                  | none => rw [hg] at hdn; simp at hdn
                  | some v => simp
                have hne : tin[d]?.getD 0 ≠ t := fun heq => hdw (htin_inj d hd heq)
                omega
              have hdToutGt : t < tout[d]?.getD 0 := by omega
              have hdMem : d ∈ p :: ps := hA d hd hdTinLt hdToutGt
              rcases List.mem_cons.1 hdMem with rfl | hdps
              · exact domInt_refl tin tout d
              · have hpd := (List.pairwise_cons.1 hB).1 d hdps
                simp only [domInt, decide_eq_true_eq, Bool.and_eq_true]
                exact ⟨Nat.le_of_lt hpd.1, hpd.2⟩
            · exact hrest w hw (by omega) htwNe d hd hdw hdom
          · simp only [hpcond, Bool.false_eq_true, ↓reduceIte] at hchk
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk

private theorem mem_preds_imp (f : Func) {s p : Nat} (hs : s < f.blocks.size)
    (hp : p ∈ f.preds[s]!) : ∃ hpLt : p < f.blocks.size, s ∈ f.blocks[p].term.succs := by
  let PredsInv (arr : Array (List Label)) : Prop :=
    arr.size = f.blocks.size ∧
    ∀ (t : Nat) (ht : t < arr.size), ∀ q ∈ arr[t],
      ∃ hq : q < f.blocks.size, t ∈ f.blocks[q].term.succs
  have hinner : ∀ (b : Nat) (hb : b < f.blocks.size) (ss : List Label) (arr : Array (List Label)),
      PredsInv arr → (∀ t ∈ ss, t ∈ f.blocks[b].term.succs) →
      PredsInv (forIn (m := Id) ss arr fun s r =>
        if s < r.size then ForInStep.yield (r.modify s (b :: ·)) else ForInStep.yield r) := by
    intro b hb ss
    induction ss with
    | nil => intro arr hP _; exact hP
    | cons x xs ih =>
      intro arr ⟨hsz, hall⟩ hsub
      rw [List.forIn_cons]
      split
      · rename_i hx
        apply ih _ _ (fun t ht => hsub t (List.mem_cons_of_mem x ht))
        have hsz' : (arr.modify x (b :: ·)).size = f.blocks.size := by rw [Array.size_modify, hsz]
        refine ⟨hsz', fun t ht q hq => ?_⟩
        by_cases hxt : x = t
        · subst hxt
          rw [Array.getElem_modify_self] at hq
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact ⟨hb, hsub _ (List.mem_cons_self ..)⟩
          · exact hall x (by omega) q hq'
        · rw [Array.getElem_modify_of_ne hxt] at hq
          exact hall t (by omega) q hq
      · exact ih arr ⟨hsz, hall⟩ (fun t ht => hsub t (List.mem_cons_of_mem x ht))
  have houterList : ∀ (bs : List Nat) (arr : Array (List Label))
      (hbs : ∀ b ∈ bs, b < f.blocks.size),
      PredsInv arr →
      PredsInv (forIn' (m := Id) bs arr fun b hb r =>
        ForInStep.yield (forIn (m := Id) (f.blocks[b]'(hbs b hb)).term.succs r fun s r =>
          if s < r.size then ForInStep.yield (r.modify s (b :: ·)) else ForInStep.yield r)) := by
    intro bs
    induction bs with
    | nil => intro arr _ hP; exact hP
    | cons b bs ih =>
      intro arr hbs hP
      rw [List.forIn'_cons]
      have hb : b < f.blocks.size := hbs b (List.mem_cons_self ..)
      have hP' := hinner b hb f.blocks[b].term.succs arr hP (fun _ h => h)
      exact ih _ (fun x hx => hbs x (List.mem_cons_of_mem b hx)) hP'
  have hinit : PredsInv (Array.replicate f.blocks.size ([] : List Label)) :=
    ⟨Array.size_replicate, fun t ht q hq => by rw [Array.getElem_replicate] at hq; cases hq⟩
  have hrangeMem : ∀ b ∈ List.range' [:f.blocks.size].start [:f.blocks.size].size [:f.blocks.size].step,
      b < f.blocks.size := by
    intro b hb
    rw [List.mem_range'] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    simp [Std.Legacy.Range.size] at hk ⊢
    exact hk
  have hloop : PredsInv (forIn' (m := Id) [:f.blocks.size] (Array.replicate f.blocks.size ([] : List Label))
      fun b h r =>
        ForInStep.yield (forIn (m := Id) (f.blocks[b]'h.2.1).term.succs r fun s r =>
          if s < r.size then ForInStep.yield (r.modify s (b :: ·)) else ForInStep.yield r)) := by
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    exact houterList _ _ hrangeMem hinit
  obtain ⟨hsz, hall⟩ := hloop
  unfold preds at hp
  dsimp only [Id.run, pure, bind] at hp
  let raw := forIn' (m := Id) [:f.blocks.size] (Array.replicate f.blocks.size ([] : List Label))
      fun b h r =>
        ForInStep.yield (forIn (m := Id) (f.blocks[b]'h.2.1).term.succs r fun s r =>
          if s < r.size then ForInStep.yield (r.modify s (b :: ·)) else ForInStep.yield r)
  have hszRaw : raw.size = f.blocks.size := hsz
  have hszRev : (Array.mk (raw.toList.map List.reverse)).size = f.blocks.size := by
    simp [hszRaw]
  change p ∈ (Array.mk (raw.toList.map List.reverse))[s]! at hp
  rw [getElem!_pos _ s (by omega)] at hp
  change p ∈ (raw.toList.map List.reverse)[s]'(by simp [hszRaw]; exact hs) at hp
  rw [List.getElem_map, Array.getElem_toList, List.mem_reverse] at hp
  exact hall s (by omega) p hp

private theorem testBit_two_pow_sub_one {n d : Nat} (hd : d < n) :
    (2 ^ n - 1).testBit d = true := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : 2 ^ d < 2 ^ n := Nat.pow_lt_pow_right (by omega) hd
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : (2 ^ n - 1) / 2 ^ d = 2 ^ (n - d) - 1 := by
    have hsplit : 2 ^ n = 2 ^ d * 2 ^ (n - d) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hd)]
    have hpos' : 0 < 2 ^ (n - d) := Nat.two_pow_pos (n - d)
    have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
    have hrew : 2 ^ n - 1 = 2 ^ d * (2 ^ (n - d) - 1) + (2 ^ d - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hsplit]
      omega
    rw [hrew, Nat.mul_add_div hposd, Nat.div_eq_of_lt (by omega)]
    omega
  rw [hdiv]
  have heven : 2 ∣ 2 ^ (n - d) := by
    have : 2 ^ (n - d) = 2 * 2 ^ (n - d - 1) := by
      conv => lhs; rw [show n - d = (n - d - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    exact ⟨2 ^ (n - d - 1), this⟩
  obtain ⟨k, hk⟩ := heven
  have hkpos : 0 < k := by
    have : 0 < 2 ^ (n - d) := Nat.two_pow_pos _
    omega
  rw [hk, show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
  simp

private theorem validateDomTree_sound (f : Func) (parent tin tout inv : Array Nat)
    (hval : validateDomTree f (rpoIndexOf f.blocks.size f.rpo) parent tin tout inv = true) :
    ∀ b < f.blocks.size, ∀ d < f.blocks.size,
      domInt tin tout d b = true → dominates f.dominators d b = true := by
  let n := f.blocks.size
  simp only [validateDomTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hrpoSz⟩, hparSz⟩, htinSz⟩, htoutSz⟩, hinvSz⟩, hreachAll⟩, hbijAll⟩, hstk⟩,
    hedgeAll⟩ := hval
  have hreach : ∀ b < n, ((f.rpoIndex[b]?.join).isSome) = true := by
    intro b hb
    have h := allRangeGo_sound (fun b => ((rpoIndexOf n f.rpo)[b]?.join).isSome) n 0 hreachAll b
      (Nat.zero_le b) (by omega)
    dsimp only [n] at h
    rw [rpoIndexOf_eq] at h
    exact h
  have hbij : ∀ x < n, tin[x]?.getD n < n ∧ inv[tin[x]?.getD n]?.getD n = x := by
    intro x hx
    have h := allRangeGo_sound (fun x =>
      let t := tin[x]?.getD n; decide (t < n) && (inv[t]?.getD n == x)) n 0 hbijAll x
      (Nat.zero_le x) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  have hstkInit : StkInv tin tout n 0 [] :=
    ⟨fun _ _ h => by omega, List.Pairwise.nil, fun _ h => by cases h⟩
  obtain ⟨hzero, hpar⟩ :=
    checkStackGo_sound parent tin tout inv n hnPos hbij n 0 [] (by omega) hstkInit hstk
  obtain ⟨hinv0, htin0⟩ := hzero rfl
  have hdomZero : ∀ d < n, domInt tin tout d 0 = true → d = 0 := by
    intro d hd hdom
    simp only [domInt, decide_eq_true_eq, Bool.and_eq_true] at hdom
    have hdn := (hbij d hd).1
    have hd0 : tin[d]?.getD n = 0 := by
      cases hg : tin[d]? with
      | none => rw [hg] at hdn; simp at hdn
      | some v => rw [hg] at hdom; simp only [Option.getD_some, htin0] at hdom ⊢; omega
    have hinvd := (hbij d hd).2
    rw [hd0, hinv0] at hinvd
    exact hinvd.symm
  have hdomParent : ∀ b < n, b ≠ 0 → ∀ d < n, d ≠ b → domInt tin tout d b = true →
      domInt tin tout d (parent[b]?.getD n) = true := by
    intro b hb hbNe d hd hdb hdom
    have htbNe : tin[b]?.getD n ≠ 0 := by
      intro ht0
      have hb0 := (hbij b hb).2
      rw [ht0, hinv0] at hb0
      exact hbNe hb0.symm
    exact hpar b hb (Nat.zero_le _) htbNe d hd hdb hdom
  have hedge : ∀ p (hp : p < n), ∀ s ∈ f.blocks[p].term.succs, s < n → s ≠ 0 →
      parent[s]?.getD n < n ∧ domInt tin tout (parent[s]?.getD n) p = true := by
    intro p hp s hs hsn hsNe
    have hpAll := allRangeGo_sound _ n 0 hedgeAll p (Nat.zero_le p) (by omega)
    have hp' : p < f.blocks.size := hp
    simp only [hp', ↓reduceDIte, List.all_eq_true] at hpAll
    have hps := hpAll s hs
    have hsn' : s < f.blocks.size := hsn
    simp only [hsn', hsNe, bne_iff_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hps
    exact hps
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
  unfold dominates dominators
  dsimp only
  rw [hne0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let reachable : Array Bool := ⟨f.rpoIndex.toList.map Option.isSome⟩
  have hszR : f.rpoIndex.size = n := by rw [← rpoIndexOf_eq]; exact hrpoSz
  have hreachSz : reachable.size = n := by simp [reachable, hszR]
  have hreachTrue : ∀ b < n, reachable[b]! = true := by
    intro b hb
    have hbR : b < reachable.size := by omega
    rw [getElem!_pos reachable b hbR]
    have hrb := hreach b hb
    have hget : f.rpoIndex[b]? = some (f.rpoIndex[b]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    rw [hget] at hrb
    simp only [Option.join_some] at hrb
    change (f.rpoIndex.toList.map Option.isSome)[b]'(by simp [hszR]; exact hb) = true
    rw [List.getElem_map, Array.getElem_toList]
    exact hrb
  let Inv (doms : Array Nat) : Prop :=
    doms.size = n ∧ ∀ b < n, ∀ d < n, domInt tin tout d b = true → (doms[b]!).testBit d = true
  let full := 2 ^ n - 1
  let init : Array Nat := ⟨(List.range n).map fun b =>
    if b == 0 then 1 else if reachable[b]! then full else 0⟩
  have hInit : Inv init := by
    refine ⟨by simp [init], fun b hb d hd hdom => ?_⟩
    have hbI : b < init.size := by simp [init]; exact hb
    rw [getElem!_pos init b hbI]
    change (((List.range n).map fun b =>
      if b == 0 then 1 else if reachable[b]! then full else 0)[b]'(by simp; exact hb)).testBit d = true
    rw [List.getElem_map, List.getElem_range]
    by_cases hb0 : b = 0
    · subst hb0
      have hd0 := hdomZero d hd hdom
      subst hd0
      simp
    · have hb0b : (b == 0) = false := beq_false_of_ne hb0
      simp only [hb0b, Bool.false_eq_true, ↓reduceIte, hreachTrue b hb]
      exact testBit_two_pow_sub_one hd
  let pass (doms : Array Nat) : Array Nat :=
    f.rpo.toList.foldl (init := doms) fun doms b =>
      if b != 0 then
        let meet := f.preds[b]!.foldl (init := full) fun acc p =>
          if reachable[p]! then acc &&& doms[p]! else acc
        doms.set! b (meet ||| (1 <<< b))
      else doms
  have hPass : ∀ doms, Inv doms → Inv (pass doms) := by
    intro doms hdoms
    suffices ∀ (bs : List Label) (cur : Array Nat), Inv cur →
        Inv (bs.foldl (init := cur) fun doms b =>
          if b != 0 then
            let meet := f.preds[b]!.foldl (init := full) fun acc p =>
              if reachable[p]! then acc &&& doms[p]! else acc
            doms.set! b (meet ||| (1 <<< b))
          else doms) from
      this f.rpo.toList doms hdoms
    intro bs
    induction bs with
    | nil => intro cur h; exact h
    | cons b bs ih =>
      intro cur hcur
      apply ih
      by_cases hb0 : b = 0
      · subst hb0; simpa using hcur
      · have hb0b : (b != 0) = true := bne_iff_ne.2 hb0
        simp only [hb0b, ↓reduceIte]
        obtain ⟨hcurSz, hcurInv⟩ := hcur
        simp only [Array.set!_eq_setIfInBounds]
        refine ⟨by rw [Array.size_setIfInBounds, hcurSz], fun b' hb' d hd hdom => ?_⟩
        by_cases hbb' : b = b'
        · subst hbb'
          have hbCur : b < cur.size := hcurSz.symm ▸ hb'
          rw [getElem!_pos _ b (by rw [Array.size_setIfInBounds]; exact hbCur)]
          rw [Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds]; exact hbCur)]
          rw [Nat.testBit_or]
          by_cases hdb : d = b
          · subst hdb
            simp [Nat.testBit_shiftLeft]
          · suffices hmeet : (f.preds[b]!.foldl (init := full) fun acc p =>
                if reachable[p]! then acc &&& cur[p]! else acc).testBit d = true by
              simp [hmeet]
            have hfold : ∀ (ps : List Label) (acc : Nat),
                (∀ p ∈ ps, p ∈ f.preds[b]!) → acc.testBit d = true →
                (ps.foldl (init := acc) fun acc p =>
                  if reachable[p]! then acc &&& cur[p]! else acc).testBit d = true := by
              intro ps
              induction ps with
              | nil => intro acc _ ha; exact ha
              | cons p ps ihp =>
                intro acc hsub ha
                apply ihp _ (fun q hq => hsub q (List.mem_cons_of_mem p hq))
                dsimp only
                split
                · rw [Nat.testBit_and, ha, Bool.true_and]
                  have hpMem := hsub p (List.mem_cons_self ..)
                  obtain ⟨hpLt, hbSucc⟩ := mem_preds_imp f hb' hpMem
                  have hdp := hdomParent b hb' hb0 d hd hdb hdom
                  obtain ⟨_, hpp⟩ := hedge p hpLt b hbSucc hb' hb0
                  exact hcurInv p hpLt d hd (domInt_trans tin tout hdp hpp)
                · exact ha
            exact hfold f.preds[b]! full (fun _ h => h) (testBit_two_pow_sub_one hd)
        · have hb'Cur : b' < cur.size := hcurSz.symm ▸ hb'
          rw [getElem!_pos _ b' (by rw [Array.size_setIfInBounds]; exact hb'Cur)]
          rw [Array.getElem_setIfInBounds_ne (by omega) hbb']
          rw [← getElem!_pos cur b' hb'Cur]
          exact hcurInv b' hb' d hd hdom
  have hFix : ∀ (fuel : Nat) (cur : Array Nat), Inv cur →
      Inv (dominators.fix pass fuel cur) := by
    intro fuel
    induction fuel with
    | zero => intro cur h; exact h
    | succ fuel ih =>
      intro cur hcur
      unfold dominators.fix
      dsimp only
      split
      · exact hcur
      · exact ih _ (hPass cur hcur)
  obtain ⟨hresSz, hresInv⟩ := hFix (n * n + 2) init hInit
  intro b hb d hd hdom
  have hget : (dominators.fix pass (n * n + 2) init)[b]? =
      some ((dominators.fix pass (n * n + 2) init)[b]!) := by
    rw [Array.getElem?_eq_getElem (by omega), getElem!_pos _ b (by omega)]
  rw [hget]
  simpa using hresInv b hb d hd hdom

/-! ### Cooper-Harvey-Kennedy + iterative Euler-tour producer (`computeDomTree`) -/

private def chkIntersect (rpoPos idom : Array Nat) (n : Nat) : Nat → Nat → Nat → Nat
  | 0, b1, _ => b1
  | fuel + 1, b1, b2 =>
    if b1 == b2 then b1
    else
      let r1 := rpoPos[b1]?.getD n
      let r2 := rpoPos[b2]?.getD n
      if r1 > r2 then
        let p1 := idom[b1]?.getD 0
        if p1 == b1 then b1 else chkIntersect rpoPos idom n fuel p1 b2
      else
        let p2 := idom[b2]?.getD 0
        if p2 == b2 then b2 else chkIntersect rpoPos idom n fuel b1 p2

private def chkFixGo (order rpoPos : Array Nat) (preds : Array (Array Label)) (n : Nat) :
    Nat → Array Nat → Array Nat
  | 0, idom => idom
  | fuel + 1, idom => Id.run do
    let mut idom := idom
    let mut changed := false
    for h : idx in [:order.size] do
      let b := order[idx]
      if b != 0 && b < n then
        let mut newIdom := n
        for p in preds[b]! do
          if idom[p]?.getD n < n then
            if newIdom == n then
              newIdom := p
            else
              newIdom := chkIntersect rpoPos idom n (2 * n) p newIdom
        if newIdom < n && newIdom != idom[b]?.getD n then
          idom := idom.set! b newIdom
          changed := true
    if changed then chkFixGo order rpoPos preds n fuel idom else idom

private def eulerTourGo (children : Array (Array Nat)) (n : Nat) :
    Nat → List (Bool × Nat) → Nat → Array Nat → Array Nat → Array Nat →
    Array Nat × Array Nat × Array Nat
  | 0, _, _, tin, tout, inv => (tin, tout, inv)
  | _, [], _, tin, tout, inv => (tin, tout, inv)
  | fuel + 1, (true, u) :: rest, timer, tin, tout, inv =>
    let tin := tin.set! u timer
    let inv := inv.set! timer u
    let cs := children[u]?.getD #[]
    let rest := (false, u) :: rest
    let rest := cs.foldr (init := rest) fun c acc => (true, c) :: acc
    eulerTourGo children n fuel rest (timer + 1) tin tout inv
  | fuel + 1, (false, u) :: rest, timer, tin, tout, inv =>
    let tout := tout.set! u timer
    eulerTourGo children n fuel rest timer tin tout inv

private def computeDomTree (f : Func) (order : Array Label) (rpoIdx : Array (Option Nat)) :
    Array Nat × Array Nat × Array Nat × Array Nat := Id.run do
  let n := f.blocks.size
  if n == 0 then return (#[], #[], #[], #[])
  let mut rpoPos := Array.replicate n n
  for h : b in [:n] do
    if let some pos := rpoIdx[b]?.join then
      rpoPos := rpoPos.set! b pos
  let mut preds : Array (Array Label) := Array.replicate n #[]
  for h : b in [:n] do
    for s in f.blocks[b].term.succs do
      if s < n then preds := preds.modify s (·.push b)
  let initIdom := (Array.replicate n n).set! 0 0
  let idom := chkFixGo order rpoPos preds n (n + 1) initIdom
  let mut children : Array (Array Nat) := Array.replicate n #[]
  for h : b in [1:n] do
    let p := idom[b]?.getD n
    if p < n && p != b then
      children := children.modify p (·.push b)
  let (tin, tout, inv) := eulerTourGo children n (2 * n + 2) [(true, 0)] 0
    (Array.replicate n n) (Array.replicate n 0) (Array.replicate n n)
  return (idom, tin, tout, inv)

/-- Fast-path check of all uses in `f` against `domInt tin tout`. -/
private def checkUsesDomInt (f : Func) (defs : DefSites) (tin tout : Array Nat) : Bool :=
  let n := f.blocks.size
  let ok (b pos : Nat) (x : VReg) : Bool :=
    match defs.get? x with
    | none => false
    | some (db, dpos) =>
      (db == b && dpos < pos) || (db != b && db < n && domInt tin tout db b)
  allRangeGo (fun b =>
    if hb : b < f.blocks.size then
      let block := f.blocks[b]
      allRangeGo (fun i =>
        if hi : i < block.body.size then
          block.body[i].uses.all (ok b (stmtUsePos i))
        else true) block.body.size 0 &&
      block.term.uses.all (ok b (termUsePos block)) &&
      block.term.edgeUses.all (ok b (edgeUsePos block))
    else true) n 0

/-- `O(V + E + Stmts)` compiled fast path for `Func.checkSsa`. -/
def checkSsaFast (fi : FunId) (f : Func) : Except String Unit := do
  let n := f.blocks.size
  let order := f.rpo
  let reachable := rpoIndexOf n order
  unless order.size == n do
    let missing := (List.range n).filter fun b => (reachable[b]!).isNone
    throw s!"function {fi}: unreachable blocks {missing}"
  let mut defs : DefSites := Array.replicate f.defBound none
  let define (defs : DefSites) (x : VReg) (b pos : Nat) : Except String DefSites :=
    if (defs.get? x).isSome then throw s!"{site fi f b}: v{x} is defined twice"
    else pure (defs.set! x (some (b, pos)))
  for x in f.params do defs ← define defs x 0 paramPos
  for h : b in [:n] do
    let block := f.blocks[b]
    for x in block.params do defs ← define defs x b paramPos
    for h : i in [:block.body.size] do
      for x in block.body[i].defs do defs ← define defs x b (stmtDefPos i)
    for x in block.term.defs do defs ← define defs x b (termDefPos block)
  let (parent, tin, tout, inv) := computeDomTree f order reachable
  if validateDomTree f reachable parent tin tout inv && checkUsesDomInt f defs tin tout then
    pure ()
  else
    let doms := f.dominators
    let check (b pos : Nat) (x : VReg) : Except String Unit :=
      match defs.get? x with
      | none => throw s!"{site fi f b}: v{x} is used but never defined"
      | some (db, dpos) =>
          if (db == b && dpos < pos) || (db != b && dominates doms db b) then pure ()
          else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
    for h : b in [:n] do
      let block := f.blocks[b]
      for h : i in [:block.body.size] do
        for x in block.body[i].uses do check b (stmtUsePos i) x
      for x in block.term.uses do check b (termUsePos block) x
      for x in block.term.edgeUses do check b (edgeUsePos block) x

private theorem checkUsesDomInt_sound (fi : FunId) (f : Func) (defs : DefSites)
    (tin tout : Array Nat)
    (hdom : ∀ b < f.blocks.size, ∀ d < f.blocks.size,
      domInt tin tout d b = true → dominates f.dominators d b = true)
    (hok : checkUsesDomInt f defs tin tout = true) :
    (let doms := f.dominators
     let check (b pos : Nat) (x : VReg) : Except String Unit :=
       match defs.get? x with
       | none => throw s!"{site fi f b}: v{x} is used but never defined"
       | some (db, dpos) =>
           if (db == b && dpos < pos) || (db != b && dominates doms db b) then pure ()
           else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
     (do
       for h : b in [:f.blocks.size] do
         let block := f.blocks[b]
         for h : i in [:block.body.size] do
           for x in block.body[i].uses do check b (stmtUsePos i) x
         for x in block.term.uses do check b (termUsePos block) x
         for x in block.term.edgeUses do check b (edgeUsePos block) x : Except String Unit)) = .ok () := by
  dsimp only
  rw [except_bind_pure_unit]
  let ok (b pos : Nat) (x : VReg) : Bool :=
    match defs.get? x with
    | none => false
    | some (db, dpos) =>
      (db == b && decide (dpos < pos)) || (db != b && decide (db < f.blocks.size) && domInt tin tout db b)
  let check (b pos : Nat) (x : VReg) : Except String Unit :=
    match defs.get? x with
    | none => throw s!"{site fi f b}: v{x} is used but never defined"
    | some (db, dpos) =>
        if (db == b && dpos < pos) || (db != b && dominates f.dominators db b) then pure ()
        else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
  have hokOne : ∀ b < f.blocks.size, ∀ pos x, ok b pos x = true → check b pos x = .ok () := by
    intro b hb pos x hx
    simp only [ok] at hx
    simp only [check]
    cases hg : defs.get? x with
    | none => rw [hg] at hx; cases hx
    | some pair =>
      rcases pair with ⟨db, dpos⟩
      rw [hg] at hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
      have hcond : ((db == b && decide (dpos < pos)) || (db != b && dominates f.dominators db b)) = true := by
        rcases hx with hsame | ⟨⟨hne, hdbLt⟩, hdomInt⟩
        · simp [hsame]
        · simp [hne, hdom b hb db hdbLt hdomInt]
      simp [hcond, pure, Except.pure]
  have hbind3 : ∀ (a b c : Except String Unit) (k : Except String (ForInStep Unit)),
      (a >>= fun _ => b >>= fun _ => c >>= fun _ => k) =
      ((a >>= fun _ => b >>= fun _ => c) >>= fun _ => k) := by
    intro a b c k; cases a <;> cases b <;> cases c <;> rfl
  have hrew :
      (forIn' [:f.blocks.size] PUnit.unit fun (b : Nat) h _ => do
        forIn' [:f.blocks[b].body.size] PUnit.unit fun (i : Nat) hi _ => do
          forIn f.blocks[b].body[i].uses PUnit.unit fun x _ => do
            check b (stmtUsePos i) x; pure (.yield ())
          pure (.yield ())
        forIn f.blocks[b].term.uses PUnit.unit fun x _ => do
          check b (termUsePos f.blocks[b]) x; pure (.yield ())
        forIn f.blocks[b].term.edgeUses PUnit.unit fun x _ => do
          check b (edgeUsePos f.blocks[b]) x; pure (.yield ())
        pure (.yield ())) =
      (forIn' [:f.blocks.size] PUnit.unit fun (b : Nat) h _ => do
        (do
          forIn' [:f.blocks[b].body.size] PUnit.unit fun (i : Nat) hi _ => do
            forIn f.blocks[b].body[i].uses PUnit.unit fun x _ => do
              check b (stmtUsePos i) x; pure (.yield ())
            pure (.yield ())
          forIn f.blocks[b].term.uses PUnit.unit fun x _ => do
            check b (termUsePos f.blocks[b]) x; pure (.yield ())
          forIn f.blocks[b].term.edgeUses PUnit.unit fun x _ => do
            check b (edgeUsePos f.blocks[b]) x; pure (.yield ()))
        pure (.yield ())) := by
    congr 1; funext b h _; exact hbind3 _ _ _ _
  rw [hrew, range_forIn'_unit_eq_ok_iff]
  intro b hb
  have hbOk := allRangeGo_sound _ f.blocks.size 0 hok b (Nat.zero_le b) (by omega)
  simp only [hb, ↓reduceDIte, Bool.and_eq_true] at hbOk
  obtain ⟨⟨hstmts, hterm⟩, hedge⟩ := hbOk
  rw [except_bind_unit_eq_ok_iff, except_bind_unit_eq_ok_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [range_forIn'_unit_eq_ok_iff]
    intro i hi
    have hiOk := allRangeGo_sound _ f.blocks[b].body.size 0 hstmts i (Nat.zero_le i) (by omega)
    simp only [hi, ↓reduceDIte, List.all_eq_true] at hiOk
    rw [list_forIn_unit_eq_ok_iff]
    intro x hx
    exact hokOne b hb (stmtUsePos i) x (hiOk x hx)
  · rw [list_forIn_unit_eq_ok_iff]
    intro x hx
    exact hokOne b hb (termUsePos f.blocks[b]) x ((List.all_eq_true.1 hterm) x hx)
  · rw [list_forIn_unit_eq_ok_iff]
    intro x hx
    exact hokOne b hb (edgeUsePos f.blocks[b]) x ((List.all_eq_true.1 hedge) x hx)

theorem checkSsa_eq_fast_apply (fi : FunId) (f : Func) :
    f.checkSsa fi = f.checkSsaFast fi := by
  unfold checkSsa checkSsaFast
  dsimp only
  by_cases hord : (f.rpo.size == f.blocks.size) = true
  · simp only [hord, ↓reduceIte]
    have hcont : ∀ (defs : DefSites),
        (let doms := f.dominators
         let check (b pos : Nat) (x : VReg) : Except String Unit :=
           match defs.get? x with
           | none => throw s!"{site fi f b}: v{x} is used but never defined"
           | some (db, dpos) =>
               if (db == b && dpos < pos) || (db != b && dominates doms db b) then pure ()
               else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
         (do
           for h : b in [:f.blocks.size] do
             let block := f.blocks[b]
             for h : i in [:block.body.size] do
               for x in block.body[i].uses do check b (stmtUsePos i) x
             for x in block.term.uses do check b (termUsePos block) x
             for x in block.term.edgeUses do check b (edgeUsePos block) x : Except String Unit)) =
        (let (parent, tin, tout, inv) := computeDomTree f f.rpo (rpoIndexOf f.blocks.size f.rpo)
         if validateDomTree f (rpoIndexOf f.blocks.size f.rpo) parent tin tout inv &&
            checkUsesDomInt f defs tin tout then
           pure ()
         else
           let doms := f.dominators
           let check (b pos : Nat) (x : VReg) : Except String Unit :=
             match defs.get? x with
             | none => throw s!"{site fi f b}: v{x} is used but never defined"
             | some (db, dpos) =>
                 if (db == b && dpos < pos) || (db != b && dominates doms db b) then pure ()
                 else throw s!"{site fi f b}: the definition of v{x} (block {db}) does not dominate its use"
           (do
             for h : b in [:f.blocks.size] do
               let block := f.blocks[b]
               for h : i in [:block.body.size] do
                 for x in block.body[i].uses do check b (stmtUsePos i) x
               for x in block.term.uses do check b (termUsePos block) x
               for x in block.term.edgeUses do check b (edgeUsePos block) x : Except String Unit)) := by
      intro defs
      dsimp only
      split
      · rename_i hboth
        simp only [Bool.and_eq_true] at hboth
        exact checkUsesDomInt_sound fi f defs _ _ (validateDomTree_sound f _ _ _ _ hboth.1) hboth.2
      · rfl
    congr 1
    funext defs1
    congr 1
    funext defs
    exact hcont defs
  · have hord' : (f.rpo.size == f.blocks.size) = false := Bool.eq_false_iff.2 hord
    simp only [hord', Bool.false_eq_true, ↓reduceIte, rpoIndexOf_eq,
      throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

@[csimp] theorem funcCheckSsa_eq_fast : @checkSsa = @checkSsaFast := by
  funext fi f
  exact checkSsa_eq_fast_apply fi f

end Func

/-! ## Parallel compiled fast path for `Program.check` and `Program.check_push_eq` -/

private def checkRangeGo (p : Program) : Nat → Nat → Except String Unit
  | 0, _ => pure ()
  | rem + 1, fi =>
    if h : fi < p.funcs.size then do
      p.funcs[fi].checkShape p fi
      p.funcs[fi].checkSsa fi
      checkRangeGo p rem (fi + 1)
    else pure ()

private theorem checkRangeGo_append (p : Program) :
    ∀ (d1 d2 lo : Nat),
      (do checkRangeGo p d1 lo; checkRangeGo p d2 (lo + d1)) = checkRangeGo p (d1 + d2) lo := by
  intro d1
  induction d1 with
  | zero =>
    intro d2 lo
    simp [checkRangeGo, bind, Except.bind, pure, Except.pure]
  | succ d1 ih =>
    intro d2 lo
    have hadd : d1 + 1 + d2 = (d1 + d2) + 1 := by omega
    rw [hadd]
    have hunf1 : checkRangeGo p (d1 + 1) lo =
        if h : lo < p.funcs.size then do
          p.funcs[lo].checkShape p lo
          p.funcs[lo].checkSsa lo
          checkRangeGo p d1 (lo + 1)
        else pure () := rfl
    have hunf2 : checkRangeGo p (d1 + d2 + 1) lo =
        if h : lo < p.funcs.size then do
          p.funcs[lo].checkShape p lo
          p.funcs[lo].checkSsa lo
          checkRangeGo p (d1 + d2) (lo + 1)
        else pure () := rfl
    rw [hunf1, hunf2]
    by_cases hlt : lo < p.funcs.size
    · simp only [hlt, ↓reduceDIte]
      have hassoc : ∀ (a b c d : Except String Unit),
          (((a >>= fun _ => b >>= fun _ => c) >>= fun _ => d)) =
          (a >>= fun _ => b >>= fun _ => (c >>= fun _ => d)) := by
        intro a b c d; cases a <;> cases b <;> cases c <;> rfl
      rw [hassoc]
      have hih := ih d2 (lo + 1)
      rw [show lo + 1 + d1 = lo + (d1 + 1) by omega] at hih
      rw [hih]
    · simp only [hlt, ↓reduceDIte]
      have hge : ∀ (k i : Nat), p.funcs.size ≤ i → checkRangeGo p k i = pure () := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
          intro i hi
          have hnot : ¬ i < p.funcs.size := by omega
          simp [checkRangeGo, hnot]
      rw [hge d2 (lo + (d1 + 1)) (by omega)]
      rfl

private theorem checkRangeGo_eq_forIn'_range' (p : Program) :
    ∀ (rem lo : Nat) (hbound : lo + rem ≤ p.funcs.size),
      (forIn' (List.range' lo rem 1) PUnit.unit (fun fi h _ => do
        (p.funcs[fi]'(by
          rw [List.mem_range'] at h
          obtain ⟨k, hk, rfl⟩ := h
          omega)).checkShape p fi
        (p.funcs[fi]'(by
          rw [List.mem_range'] at h
          obtain ⟨k, hk, rfl⟩ := h
          omega)).checkSsa fi
        pure (.yield ())) : Except String Unit) = checkRangeGo p rem lo := by
  intro rem
  induction rem with
  | zero => intro lo _; rfl
  | succ rem ih =>
    intro lo hbound
    simp only [List.range', List.forIn'_cons, checkRangeGo]
    have hlt : lo < p.funcs.size := by omega
    simp only [hlt, ↓reduceDIte]
    cases hs : p.funcs[lo].checkShape p lo with
    | error e => simp [bind, Except.bind]
    | ok u =>
      cases u
      cases hssa : p.funcs[lo].checkSsa lo with
      | error e => simp [bind, Except.bind]
      | ok u' =>
        cases u'
        simp only [bind, Except.bind, pure, Except.pure]
        exact ih (lo + 1) (by omega)

private theorem checkRangeGo_eq_forIn' (p : Program) :
    (forIn' [:p.funcs.size] PUnit.unit (fun fi h _ => do
      (p.funcs[fi]'h.2.1).checkShape p fi
      (p.funcs[fi]'h.2.1).checkSsa fi
      pure (.yield ())) : Except String Unit) = checkRangeGo p p.funcs.size 0 := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hsz : [:p.funcs.size].size = p.funcs.size := by simp [Std.Legacy.Range.size]
  have hst : [:p.funcs.size].start = 0 := rfl
  have hsp : [:p.funcs.size].step = 1 := rfl
  simpa [hsz, hst, hsp] using checkRangeGo_eq_forIn'_range' p p.funcs.size 0 (by omega)

private def checkChunkRangesGo (funcs : Array Func) (minBlocks maxFuncs : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, start, cur, _, _, acc =>
    (if start < cur then (start, cur) :: acc else acc).reverse
  | rem + 1, start, cur, blkSum, fnCnt, acc =>
    let b := (funcs[cur]?.map (·.blocks.size)).getD 0
    let cur' := cur + 1
    let blkSum' := blkSum + b
    let fnCnt' := fnCnt + 1
    if blkSum' ≥ minBlocks || fnCnt' ≥ maxFuncs then
      checkChunkRangesGo funcs minBlocks maxFuncs rem cur' cur' 0 0 ((start, cur') :: acc)
    else
      checkChunkRangesGo funcs minBlocks maxFuncs rem start cur' blkSum' fnCnt' acc

private def isCheckSpan : List (Nat × Nat) → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | (a, b) :: rest, lo, hi => lo = a ∧ a ≤ b ∧ isCheckSpan rest b hi

private theorem isCheckSpan_le : ∀ {spans : List (Nat × Nat)} {lo hi : Nat},
    isCheckSpan spans lo hi → lo ≤ hi
  | [], _, _, h => by cases h; exact Nat.le_refl _
  | (_, _) :: _, _, _, ⟨rfl, hab, hrest⟩ => Nat.le_trans hab (isCheckSpan_le hrest)

private theorem isCheckSpan_append {xs ys : List (Nat × Nat)} {a b c : Nat}
    (hx : isCheckSpan xs a b) (hy : isCheckSpan ys b c) :
    isCheckSpan (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil => cases hx; exact hy
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases hx with ⟨rfl, hlr, hrest⟩
    exact ⟨rfl, hlr, ih hrest⟩

private theorem checkChunkRangesGo_partition (funcs : Array Func) (minBlocks maxFuncs : Nat) :
    ∀ (rem start cur blkSum fnCnt : Nat) (acc : List (Nat × Nat)),
      start ≤ cur → isCheckSpan acc.reverse 0 start →
      isCheckSpan (checkChunkRangesGo funcs minBlocks maxFuncs rem start cur blkSum fnCnt acc)
        0 (cur + rem) := by
  intro rem
  induction rem with
  | zero =>
    intro start cur blkSum fnCnt acc hle hacc
    simp only [checkChunkRangesGo, Nat.add_zero]
    split
    · rename_i hlt
      rw [List.reverse_cons]
      exact isCheckSpan_append hacc ⟨rfl, Nat.le_of_lt hlt, rfl⟩
    · rename_i hge
      have heq : start = cur := by omega
      subst heq
      exact hacc
  | succ rem ih =>
    intro start cur blkSum fnCnt acc hle hacc
    simp only [checkChunkRangesGo]
    split
    · have hacc' : isCheckSpan (((start, cur + 1) :: acc).reverse) 0 (cur + 1) := by
        rw [List.reverse_cons]
        exact isCheckSpan_append hacc ⟨rfl, by omega, rfl⟩
      have h := ih (cur + 1) (cur + 1) 0 0 ((start, cur + 1) :: acc) (Nat.le_refl _) hacc'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · have h := ih start (cur + 1)
        (blkSum + (funcs[cur]?.map (·.blocks.size)).getD 0) (fnCnt + 1) acc (by omega) hacc
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private def joinCheckTasks : List (Task (Except String Unit)) → Except String Unit
  | [] => pure ()
  | t :: rest => do t.get; joinCheckTasks rest

private theorem joinCheckTasks_eq (p : Program) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat),
      isCheckSpan spans lo hi →
      joinCheckTasks (spans.map fun (a, b) =>
        Task.spawn fun _ => checkRangeGo p (b - a) a) = checkRangeGo p (hi - lo) lo := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi hpart
    cases hpart
    simp [joinCheckTasks, checkRangeGo]
  | cons s rest ih =>
    intro lo hi hpart
    rcases s with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isCheckSpan_le hrest
    simp only [List.map_cons, joinCheckTasks]
    have hget : (Task.spawn fun _ => checkRangeGo p (b - lo) lo).get = checkRangeGo p (b - lo) lo := rfl
    rw [hget, ih b hi hrest]
    have h := checkRangeGo_append p (b - lo) (hi - b) lo
    rw [show lo + (b - lo) = b by omega, show (b - lo) + (hi - b) = hi - lo by omega] at h
    exact h

/-- Parallel compiled fast path for `Program.check`: partitions functions into block-weighted
contiguous chunks, checks each chunk concurrently via `Task.spawn`, and reports the exact first
error in function-index order. -/
def Program.checkFast (p : Program) : Except String Unit := do
  unless p.main < p.funcs.size do throw s!"main function {p.main} is missing"
  if p.funcs.size < 2 then
    checkRangeGo p p.funcs.size 0
  else
    let spans := checkChunkRangesGo p.funcs 64 16 p.funcs.size 0 0 0 0 []
    let tasks := spans.map fun (a, b) => Task.spawn fun _ => checkRangeGo p (b - a) a
    joinCheckTasks tasks

theorem Program.check_eq_fast_apply (p : Program) : p.check = p.checkFast := by
  unfold Program.check Program.checkFast
  dsimp only
  by_cases hm : p.main < p.funcs.size
  · simp only [hm, ↓reduceIte]
    rw [except_bind_pure_unit, checkRangeGo_eq_forIn']
    split
    · rfl
    · have hpart := checkChunkRangesGo_partition p.funcs 64 16 p.funcs.size 0 0 0 0 []
        (Nat.le_refl 0) rfl
      simp only [Nat.zero_add] at hpart
      have hjoin := joinCheckTasks_eq p
        (checkChunkRangesGo p.funcs 64 16 p.funcs.size 0 0 0 0 []) 0 p.funcs.size hpart
      simpa using hjoin.symm
  · simp only [hm, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

@[csimp] theorem programCheck_eq_fast : @Program.check = @Program.checkFast := by
  funext p
  exact Program.check_eq_fast_apply p

/-! ## Incremental check lemma for appending a function (`Program.check_push_eq`) -/

private theorem except_bind_ok_mono {α β : Type} {a1 a2 : Except String α}
    {k1 k2 : α → Except String β} {r : β}
    (ha : ∀ x, a1 = .ok x → a2 = .ok x)
    (hk : ∀ x, a1 = .ok x → k1 x = .ok r → k2 x = .ok r)
    (h : (a1 >>= k1) = .ok r) : (a2 >>= k2) = .ok r := by
  cases hx : a1 with
  | error e => rw [hx] at h; cases h
  | ok x =>
    rw [hx] at h
    rw [ha x hx]
    exact hk x hx h

private theorem list_forIn'_unit_ok_mono {α : Type} :
    ∀ (xs : List α) (f g : (a : α) → a ∈ xs → Except String (ForInStep PUnit)),
      (∀ a ha s, f a ha = .ok s → g a ha = .ok s) →
      (forIn' xs PUnit.unit (fun a ha _ => f a ha) : Except String PUnit) = .ok () →
      (forIn' xs PUnit.unit (fun a ha _ => g a ha) : Except String PUnit) = .ok ()
  | [], _, _, _, _ => rfl
  | x :: xs, f, g, hmono, h => by
    rw [List.forIn'_cons] at h ⊢
    cases hx : f x (List.mem_cons_self ..) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok s =>
      rw [hmono x (List.mem_cons_self ..) s hx]
      rw [hx] at h
      cases s with
      | done u => exact h
      | yield u =>
        cases u
        exact list_forIn'_unit_ok_mono xs _ _ (fun a ha => hmono a (List.mem_cons_of_mem x ha)) h

private theorem range_forIn'_unit_ok_mono {n : Nat}
    (f g : (i : Nat) → i ∈ [:n] → Except String (ForInStep PUnit))
    (hmono : ∀ i hi s, f i hi = .ok s → g i hi = .ok s)
    (h : (forIn' [:n] PUnit.unit (fun i hi _ => f i hi) : Except String PUnit) = .ok ()) :
    (forIn' [:n] PUnit.unit (fun i hi _ => g i hi) : Except String PUnit) = .ok () := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at h ⊢
  exact list_forIn'_unit_ok_mono _ _ _ (fun i hi s hs => hmono i _ s hs) h

private theorem checkShape_of_extends {p q : Program}
    (hext : ∀ (g : Nat) callee, p.funcs[g]? = some callee → q.funcs[g]? = some callee)
    {fi : FunId} {f : Func} (hok : f.checkShape p fi = .ok ()) :
    f.checkShape q fi = .ok () := by
  unfold Func.checkShape at hok ⊢
  dsimp only at hok ⊢
  by_cases hn0 : (f.blocks.size == 0) = true
  · simp [hn0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
  · have hn0' : (f.blocks.size == 0) = false := Bool.eq_false_iff.2 hn0
    simp only [hn0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hpe : f.blocks[0]!.params.isEmpty = true
    · simp only [hpe, ↓reduceIte] at hok ⊢
      rw [except_bind_pure_unit] at hok ⊢
      refine range_forIn'_unit_ok_mono _ _ (fun b hb s hstep => ?_) hok
      refine except_bind_ok_mono (fun _ h => h) (fun _ _ hstep => ?_) hstep
      refine except_bind_ok_mono (fun x hx => ?_) (fun _ _ hterm => ?_) hstep
      · cases x
        refine range_forIn'_unit_ok_mono _ _ (fun i hi s' hsi => ?_) hx
        refine except_bind_ok_mono (fun _ h => h) (fun _ _ hrest => ?_) hsi
        cases hst : f.blocks[b].body[i] with
        | store w m v =>
          simp only [hst] at hrest ⊢
          exact hrest
        | call rs g as =>
          simp only [hst] at hrest ⊢
          cases hpg : p.funcs[g]? with
          | none =>
            rw [hpg] at hrest
            simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
          | some callee =>
            rw [hpg] at hrest
            rw [hext g callee hpg]
            exact hrest
        | _ =>
          simp only [hst] at hrest ⊢
          exact hrest
      · cases ht : f.blocks[b].term with
        | tail g as =>
          simp only [ht] at hterm ⊢
          cases hpg : p.funcs[g]? with
          | none =>
            rw [hpg] at hterm
            simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hterm
          | some callee =>
            rw [hpg] at hterm
            rw [hext g callee hpg]
            exact hterm
        | _ =>
          simp only [ht] at hterm ⊢
          exact hterm
    · simp [hpe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok

private theorem checkRangeGo_eq_ok_iff (p : Program) :
    ∀ (rem lo : Nat), lo + rem ≤ p.funcs.size →
      (checkRangeGo p rem lo = .ok () ↔
        ∀ fi, lo ≤ fi → fi < lo + rem →
          ∃ hfi : fi < p.funcs.size,
            p.funcs[fi].checkShape p fi = .ok () ∧ p.funcs[fi].checkSsa fi = .ok ()) := by
  intro rem
  induction rem with
  | zero =>
    intro lo _
    exact ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | succ rem ih =>
    intro lo hle
    have hlo : lo < p.funcs.size := by omega
    simp only [checkRangeGo, hlo, ↓reduceDIte, except_bind_unit_eq_ok_iff]
    rw [ih (lo + 1) (by omega)]
    constructor
    · intro ⟨hs, hssa, hrest⟩ fi h1 h2
      by_cases hfi : fi = lo
      · subst hfi; exact ⟨hlo, hs, hssa⟩
      · exact hrest fi (by omega) (by omega)
    · intro hall
      obtain ⟨_, hs, hssa⟩ := hall lo (Nat.le_refl _) (by omega)
      exact ⟨hs, hssa, fun fi h1 h2 => hall fi (by omega) (by omega)⟩

/-- When `p` already passed `Program.check`, pushing a new function `w` onto `p.funcs` only needs
to check `w` itself: every existing function's `checkShape` and `checkSsa` still succeed. -/
theorem Program.check_push_eq (p : Program) (w : Func) (hp : p.check = .ok ()) :
    ({ p with funcs := p.funcs.push w } : Program).check =
      (let q : Program := { p with funcs := p.funcs.push w }
       do w.checkShape q p.funcs.size; w.checkSsa p.funcs.size) := by
  let q : Program := { p with funcs := p.funcs.push w }
  have hqSz : q.funcs.size = p.funcs.size + 1 := Array.size_push w
  unfold Program.check at hp
  dsimp only at hp
  by_cases hm : p.main < p.funcs.size
  · simp only [hm, ↓reduceIte] at hp
    rw [except_bind_pure_unit, checkRangeGo_eq_forIn'] at hp
    have hall := (checkRangeGo_eq_ok_iff p p.funcs.size 0 (by omega)).1 hp
    have hext : ∀ (g : Nat) callee, p.funcs[g]? = some callee → q.funcs[g]? = some callee := by
      intro g callee hg
      have hlt : g < p.funcs.size := (Array.getElem?_eq_some_iff.1 hg).1
      simpa [q, Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt] using hg
    have hqPrefix : checkRangeGo q p.funcs.size 0 = .ok () := by
      rw [checkRangeGo_eq_ok_iff q p.funcs.size 0 (by omega)]
      intro fi _ hfi
      have hfiP : fi < p.funcs.size := by omega
      have hfiQ : fi < q.funcs.size := by omega
      obtain ⟨_, hs, hssa⟩ := hall fi (Nat.zero_le fi) (by omega)
      have hget : q.funcs[fi]'hfiQ = p.funcs[fi]'hfiP := by
        simp [q, Array.getElem_push_lt hfiP]
      exact ⟨hfiQ, by rw [hget]; exact checkShape_of_extends hext hs, by rw [hget]; exact hssa⟩
    change q.check = _
    unfold Program.check
    dsimp only
    have hmq : q.main < q.funcs.size := by show p.main < q.funcs.size; rw [hqSz]; exact Nat.lt_succ_of_lt hm
    simp only [hmq, ↓reduceIte]
    rw [except_bind_pure_unit, checkRangeGo_eq_forIn' q]
    have hqSplit := checkRangeGo_append q p.funcs.size 1 0
    simp only [Nat.zero_add] at hqSplit
    rw [hqSz, ← hqSplit, hqPrefix]
    simp only [bind, Except.bind, checkRangeGo, hqSz, Nat.lt_succ_self, ↓reduceDIte]
    have hlast : q.funcs[p.funcs.size]'(by omega) = w := by
      simp [q, Array.getElem_push_eq]
    rw [hlast]
    cases w.checkShape q p.funcs.size with
    | error _ => rfl
    | ok u =>
      cases u
      cases w.checkSsa p.funcs.size with
      | error _ => rfl
      | ok u' => cases u'; rfl
  · simp [hm, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp

end IxCC.Lir
