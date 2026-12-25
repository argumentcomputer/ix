import Ix.Cert.MultiStarkSource.RowsModel
import Ix.Cert.MultiStarkSource.Mmcs
import Ix.Cert.MultiStarkSource.Obs.Gadgets
import Cryptix.CertiFRI.P3.Hashers
import Ix.Cert.MultiStarkRefinement.FieldBridge

set_option autoImplicit false

/-! # The Merkle leaf hash `StarkHash::b3_rows`

`StarkHash::b3_rows(rows)` hashes the elements of a list of rows (`Lists::List<Lists::List<U64>>`),
in order, as the concatenation of their little-endian bytes (`Keyed.flatBytes`), in BLAKE3's
`derive_key` material mode under the context key of `derive_key("multi-stark/v6/merkle/leaf")`.

* `rows_pop_spec`: `Pcs::rows_pop(cur, rows)` takes the next element of `cur ++ rows.flatten`;
* `rows_chunks_spec`: `StarkHash::b3_rows_chunks` pushes the chunk chaining values of
  `Keyed.hashBlocksK` on the bytes of the elements left, one block of eight elements a step;
* `b3_rows_spec`: the result is CertiFRI's `Blake3Domain.merkleLeaf.hash` of those bytes.

The rows must be nonempty: the gadget detects the end of the input as `cur` and `rows` both
empty. -/

namespace MultiStarkSource.Aggregate.Rows

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open _root_.Blake3.Pure (CV compress blockWords)
open IxVM.Refinement.Ingress (vecV wv bv u64v u64b u64v_zero load_cell cell_extend
  loadValue_extend loadValue_snoc)
open MultiStarkSource.Aggregate.Field (Pure Pure.congr pure_var pure_literal pure_index pure_let
  pure_binary)
open MultiStarkSource.Aggregate.Mmcs (PureArgs pureArgs_cons pureArgs_nil pure_array pure_fromBytes)

/-- The instance name of `Lists::Node<U64>`. -/
abbrev elemNode : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>»

/-- The instance name of `Lists::Node<Lists::List<U64>>`. -/
abbrev rowNode : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>»

/-- **A list of words** (`Lists::List<U64>`) holding `xs` in `h`. -/
inductive ElemList (h : Heap F) : List UInt64 → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct elemNode "Nil" [])) :
      ElemList h [] (.ptr (.enum elemNode) addr)
  | cons {addr : Nat} {x : UInt64} {xs : List UInt64} {p : SourceValue F}
      (cell : h[addr]? = some (.construct elemNode "Cons" [u64v x, p])) (rest : ElemList h xs p) :
      ElemList h (x :: xs) (.ptr (.enum elemNode) addr)

/-- **A list of rows** (`Lists::List<Lists::List<U64>>`) holding `rs` in `h`. -/
inductive RowList (h : Heap F) : List (List UInt64) → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct rowNode "Nil" [])) :
      RowList h [] (.ptr (.enum rowNode) addr)
  | cons {addr : Nat} {r : List UInt64} {rs : List (List UInt64)} {q p : SourceValue F}
      (cell : h[addr]? = some (.construct rowNode "Cons" [q, p])) (row : ElemList h r q)
      (rest : RowList h rs p) : RowList h (r :: rs) (.ptr (.enum rowNode) addr)

theorem ElemList.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {xs : List UInt64} {p : SourceValue F}, ElemList h xs p → ElemList h' xs p
  | _, _, .nil cell => .nil (cell_extend ext cell)
  | _, _, .cons cell rest => .cons (cell_extend ext cell) (rest.mono ext)

theorem RowList.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {rs : List (List UInt64)} {p : SourceValue F}, RowList h rs p → RowList h' rs p
  | _, _, .nil cell => .nil (cell_extend ext cell)
  | _, _, .cons cell row rest => .cons (cell_extend ext cell) (row.mono ext) (rest.mono ext)

theorem ElemList.inv {h : Heap F} {xs : List UInt64} {p v : SourceValue F} (hs : ElemList h xs p)
    (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct elemNode "Nil" []) ∨
    (∃ x xs' q, xs = x :: xs' ∧ v = .construct elemNode "Cons" [u64v x, q] ∧ ElemList h xs' q) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell rest =>
    rw [load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, rfl, rfl, rest⟩

theorem RowList.inv {h : Heap F} {rs : List (List UInt64)} {p v : SourceValue F}
    (hs : RowList h rs p) (hl : loadValue h p = .ok v) :
    (rs = [] ∧ v = .construct rowNode "Nil" []) ∨
    (∃ r rs' q p', rs = r :: rs' ∧ v = .construct rowNode "Cons" [q, p'] ∧ ElemList h r q ∧
      RowList h rs' p') := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell row rest =>
    rw [load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, row, rest⟩

/-- A cursor into the elements of a list of nonempty rows: the rest of the current row and the
rows after it, holding the elements `xs`. -/
def Cursor (h : Heap F) (xs : List UInt64) (cp rp : SourceValue F) : Prop :=
  ∃ cur rs, ElemList h cur cp ∧ RowList h rs rp ∧ (∀ r ∈ rs, r ≠ []) ∧ xs = cur ++ rs.flatten

theorem Cursor.mono {h h' : Heap F} (ext : Heap.Extends h h') {xs : List UInt64}
    {cp rp : SourceValue F} (c : Cursor h xs cp rp) : Cursor h' xs cp rp := by
  obtain ⟨cur, rs, hc, hr, hne, rfl⟩ := c
  exact ⟨cur, rs, hc.mono ext, hr.mono ext, hne, rfl⟩

/-! ## `Goldilocks::gl_lt_p`

`Pcs::rows_pop` asserts `Goldilocks::gl_lt_p(x) = 1` of every element it pops. On the bytes of a
word, `gl_lt_p` computes `Ix.Cert.MultiStarkRefinement.glLtPModel`, which is `1` exactly on the
words below the Goldilocks order (`glLtPModel_eq_one_iff`): every popped element is canonical. -/

theorem pure_badd {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.binary .add e₁ e₂) (.field (a + b)) :=
  pure_binary p₁ p₂ rfl

theorem pure_bsub {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.binary .sub e₁ e₂) (.field (a - b)) :=
  pure_binary p₁ p₂ rfl

theorem pure_bmul {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.binary .mul e₁ e₂) (.field (a * b)) :=
  pure_binary p₁ p₂ rfl

theorem u8_toField_spec {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "UInt8::to_field" [.field a] h r h') : r = .field a ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.UInt8.to_field.lookup
    (by simp [MultiStarkSource.Aggregate.UInt8.to_field, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.UInt8.to_field] at body
  exact pure_var (by rfl) body

theorem isZero_spec {a : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Fields::is_zero" [.field a] h r h') :
    r = .field (if a = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  exact Keyed.fields_isZero_k' ob

/-- A call of a one-argument field function `nm` whose contract is `f`. -/
theorem pure_call1 {nm : String} {f : F → F}
    (spec : ∀ {a : F} {r : SourceValue F} {h h' : Heap F},
      EvalFn W nm [.field a] h r h' → r = .field (f a) ∧ h' = h)
    {locals : Environment F Nat} {e : Generic.Expr F} {a : F} (p : Pure locals e (.field a)) :
    Pure locals (.call nm (some []) [e]) (.field (f a)) := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p d1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

/-- `UInt8::to_field(x[i])` of a local word `x`. -/
local macro "tf%" : term => `(pure_call1 (f := id) u8_toField_spec
  (pure_index (pure_var (by rfl)) (by rfl)))

/-- **`Goldilocks::gl_lt_p(x)`** on the bytes of a word is `glLtPModel` of them, and leaves the
heap. -/
theorem gl_lt_p_spec {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_lt_p" [u64v w] h r h') :
    r = .field (Ix.Cert.MultiStarkRefinement.glLtPModel (fun i => u64b w i)) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_lt_p.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_lt_p, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_lt_p] at body
  exact (Pure.congr
    (pure_let
      (pure_call1 isZero_spec
        (pure_bsub (pure_badd (pure_badd (pure_badd tf% tf%) tf%) tf%) (pure_literal 1020)))
      (pure_let
        (pure_call1 isZero_spec (pure_badd (pure_badd (pure_badd tf% tf%) tf%) tf%))
        (pure_bsub (pure_literal 1)
          (pure_bmul (pure_var (by rfl)) (pure_bsub (pure_literal 1) (pure_var (by rfl)))))))
    (w := .field (Ix.Cert.MultiStarkRefinement.glLtPModel (fun i => u64b w i))) rfl) body

/-- The little-endian value of the bytes of a word is the word. -/
theorem leBytes8Nat_u64b (w : UInt64) :
    Ix.Cert.MultiStarkRefinement.leBytes8Nat (fun i => u64b w i) = w.toNat := by
  have hw : w.toNat < 18446744073709551616 := w.toNat_lt
  simp [Ix.Cert.MultiStarkRefinement.leBytes8Nat, IxVM.Refinement.Ingress.u64b]
  omega

/-- A word on whose bytes `gl_lt_p` is `1` is below the Goldilocks order. -/
theorem canonical_of_gl_lt_p {w : UInt64}
    (h : Ix.Cert.MultiStarkRefinement.glLtPModel (fun i => u64b w i) = 1) :
    w.toNat < Cryptix.CertiFRI.P3.Goldilocks.order := by
  have := (Ix.Cert.MultiStarkRefinement.glLtPModel_eq_one_iff _).mp h
  rwa [leBytes8Nat_u64b] at this

/-! ## `Pcs::rows_pop` -/

/-- **`Pcs::rows_pop(cur, rows)`** on lists holding `cur` and `rs` takes the first element of
`cur ++ rs.flatten` with the flag `1`, and lists holding the elements after it; on no element,
the word `0`, two empty lists and the flag `0`. The heap is extended. An element it takes is
below the Goldilocks order (the assertion `gl_lt_p(x) = 1`). -/
theorem rows_pop_obs : ∀ (n : Nat) {cur : List UInt64} {rs : List (List UInt64)}
    {cp rp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    rs.length ≤ n → ElemList h cur cp → RowList h rs rp →
    ObsFn W "Pcs::rows_pop" [cp, rp] h r h' cs →
    Heap.Extends h h' ∧
      ((cur ++ rs.flatten = [] ∧ ∃ cp' rp', r = .tuple [u64v 0, cp', rp', .field 0] ∧
          ElemList h' [] cp' ∧ RowList h' [] rp') ∨
       (∃ x cur' rs' cp' rp', cur ++ rs.flatten = x :: (cur' ++ rs'.flatten) ∧
          x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order ∧ (∀ q ∈ rs', q ∈ rs) ∧
          r = .tuple [u64v x, cp', rp', .field 1] ∧
          ElemList h' cur' cp' ∧ RowList h' rs' rp'))
  | n, cur, rs, cp, rp, r, h, h', cs, hn, hc, hr, ev => by
    have ext := ev.heap_extends
    rcases Obs.«Pcs::rows_pop».obs ev with
      ⟨x, rest, v, m, cs1, ld, evl, hv, hres, hh, -⟩ |
      ⟨ldc, ldr, hres, hh, -⟩ |
      ⟨q, qs, cs1, ldc, ldr, ev1, -⟩
    · rcases hc.inv ld with ⟨-, he⟩ | ⟨y, ys, tl, rfl, he, htl⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hv', -⟩ := gl_lt_p_spec evl.erase
        have hcan := canonical_of_gl_lt_p (Value.field.inj (hv'.symm.trans hv))
        exact ⟨ext, .inr ⟨y, ys, rs, _, _, by simp, hcan, fun _ hq => hq, hres, htl.mono ext,
          hr.mono ext⟩⟩
    · rcases hc.inv ldc with ⟨rfl, -⟩ | ⟨y, ys, tl, rfl, he, -⟩
      · rcases hr.inv ldr with ⟨rfl, -⟩ | ⟨q, qs, a, b, rfl, he, -⟩
        · refine ⟨ext, .inl ⟨rfl, cp, rp, by rw [hres, u64v_zero], hc.mono ext, hr.mono ext⟩⟩
        · simp at he
      · simp at he
    · rcases hc.inv ldc with ⟨rfl, -⟩ | ⟨y, ys, tl, rfl, he, -⟩
      · rcases hr.inv ldr with ⟨rfl, he⟩ | ⟨row, rows, a, b, rfl, he, hrow, hrows⟩
        · simp at he
        · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
          obtain ⟨rfl, rfl⟩ := he
          match n, hn with
          | n + 1, hn =>
            obtain ⟨ext1, hres⟩ := rows_pop_obs n (by simp at hn; omega) hrow hrows ev1
            refine ⟨ext1, ?_⟩
            rcases hres with ⟨he, rest⟩ | ⟨x, cur', rs', cp', rp', he, hcan, hsub, rfl, hc', hr'⟩
            · exact .inl ⟨by simpa using he, rest⟩
            · refine .inr ⟨x, cur', rs', cp', rp', by simpa using he, hcan,
                fun q hq => List.mem_cons_of_mem _ (hsub q hq), rfl, hc', hr'⟩
      · simp at he

/-- **One pop of a cursor**: `Pcs::rows_pop` on a cursor holding `d` returns the first element
(the word `0` when there is none), a cursor holding the rest, and the flag of whether there was
an element. The element is below the Goldilocks order. -/
theorem pop_step {d : List UInt64} {cp rp r : SourceValue F} {h h' : Heap F}
    (hc : Cursor h d cp rp) (ev : EvalFn W "Pcs::rows_pop" [cp, rp] h r h') :
    ∃ cp' rp', r = .tuple [u64v (d.headD 0), cp', rp', .field (if d = [] then 0 else 1)] ∧
      Cursor h' d.tail cp' rp' ∧
      (∀ y, d.head? = some y → y.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) := by
  obtain ⟨cur, rs, hcur, hrs, hne, rfl⟩ := hc
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨-, hres⟩ := rows_pop_obs rs.length (le_refl _) hcur hrs ob
  rcases hres with ⟨he, cp', rp', rfl, hc', hr'⟩ |
    ⟨x, cur', rs', cp', rp', he, hcan, hsub, rfl, hc', hr'⟩
  · refine ⟨cp', rp', ?_, ⟨[], [], hc', hr', by simp, by simp [he]⟩, by simp [he]⟩
    rw [he]
    rfl
  · refine ⟨cp', rp', ?_,
      ⟨cur', rs', hc', hr', fun q hq => hne q (hsub q hq), by simp [he]⟩, ?_⟩
    · rw [he]
      simp
    · intro y hy
      rw [he, List.head?_cons, Option.some.injEq] at hy
      exact hy ▸ hcan

/-- The bindings of `let (a, b, c, d) = …`. -/
theorem let4_inv {m : Heap F} {a b c d : String} {va vb vc vd : SourceValue F}
    {bs : Environment F Nat}
    (h : W.matchPattern [] m (.tuple [.bind a, .bind b, .bind c, .bind d])
      (.tuple [va, vb, vc, vd]) =
      .ok (some bs)) :
    bs = [(a, va), (b, vb), (c, vc), (d, vd)] := by
  obtain ⟨b1, r1, m1, l1, rfl⟩ := matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv h)
  obtain rfl := matchPattern_bind_inv m1
  obtain ⟨b2, r2, m2, l2, rfl⟩ := matchListWith_cons_cons_inv l1
  obtain rfl := matchPattern_bind_inv m2
  obtain ⟨b3, r3, m3, l3, rfl⟩ := matchListWith_cons_cons_inv l2
  obtain rfl := matchPattern_bind_inv m3
  obtain ⟨b4, r4, m4, l4, rfl⟩ := matchListWith_cons_cons_inv l3
  obtain rfl := matchPattern_bind_inv m4
  obtain ⟨-, rfl⟩ := matchListWith_nil_inv l4
  rfl

/-- **A `let` of a pop** in `b3_rows_chunks`: the bindings it makes and the cursor after it. -/
theorem pop_let {locals : Environment F Nat} {cn rn ln cn' rn' gn : String} {d : List UInt64}
    {cp rp r : SourceValue F} {rest : Generic.Expr F} {m m' : Heap F}
    (hcn : locals.find? (·.1 == cn) = some (cn, cp))
    (hrn : locals.find? (·.1 == rn) = some (rn, rp))
    (hc : Cursor m d cp rp)
    (ev : EvalExpr W [] locals
      (.letValue (.tuple [.bind ln, .bind cn', .bind rn', .bind gn])
        (.call "Pcs::rows_pop" (some []) [.var cn, .var rn]) rest) m r m') :
    ∃ cp' rp' m'', Cursor m'' d.tail cp' rp' ∧ Heap.Extends m m'' ∧
      (∀ y, d.head? = some y → y.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) ∧
      EvalExpr W [] ([(ln, u64v (d.headD 0)), (cn', cp'), (rn', rp'),
        (gn, .field (if d = [] then 0 else 1))] ++ locals) rest m'' r m' := by
  obtain ⟨v, m1, bs, dc, mt, dr⟩ := ev.letValue_inv
  obtain ⟨vs, m2, args, cpop⟩ := dc.call_inv
  obtain ⟨a1, vs1, m3, rfl, da1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := pure_var hcn da1
  obtain ⟨a2, vs2, m4, rfl, da2, args2⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := pure_var hrn da2
  obtain ⟨rfl, rfl⟩ := args2.nil_inv
  rw [instanceName_plain_some] at cpop
  have ext := cpop.heap_extends
  obtain ⟨cp', rp', rfl, hc', hcan⟩ := pop_step hc cpop
  obtain rfl := let4_inv mt
  exact ⟨cp', rp', m1, hc', ext, hcan, dr⟩

/-! ## The block -/

/-- The eight elements a block reads: those of `d`, then zeros. -/
def pad8 (d : List UInt64) : List UInt64 :=
  [(d.drop 0).headD 0, (d.drop 1).headD 0, (d.drop 2).headD 0, (d.drop 3).headD 0,
    (d.drop 4).headD 0, (d.drop 5).headD 0, (d.drop 6).headD 0, (d.drop 7).headD 0]

theorem pad8_eq (d : List UInt64) :
    pad8 d = d.take 8 ++ List.replicate (8 - min 8 d.length) 0 := by
  match d with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | [_, _, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    simp [pad8]

theorem flatBytes_replicate_zero (k : Nat) :
    Keyed.flatBytes (List.replicate k 0) = List.replicate (8 * k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Keyed.flatBytes_cons, ih, Keyed.u64Bytes_zero,
      show 8 * (k + 1) = 8 + 8 * k by ring, List.replicate_add]

/-- The block of a step: the words of the bytes of the first eight elements. -/
theorem block_pad8 (d : List UInt64) :
    blockWords (Keyed.flatBytes (pad8 d)) = blockWords (Keyed.flatBytes (d.take 8)) := by
  rw [pad8_eq, Keyed.flatBytes_append, flatBytes_replicate_zero, Keyed.blockWords_pad]

/-- The block value of eight elements, word by word. -/
theorem block_value (y0 y1 y2 y3 y4 y5 y6 y7 : UInt64) :
    (vecV (blockWords (Keyed.flatBytes [y0, y1, y2, y3, y4, y5, y6, y7])) : SourceValue F) =
      .tuple [IxVM.Refinement.Ingress.w4 (u64b y0 0) (u64b y0 1) (u64b y0 2) (u64b y0 3),
        IxVM.Refinement.Ingress.w4 (u64b y0 4) (u64b y0 5) (u64b y0 6) (u64b y0 7),
        IxVM.Refinement.Ingress.w4 (u64b y1 0) (u64b y1 1) (u64b y1 2) (u64b y1 3),
        IxVM.Refinement.Ingress.w4 (u64b y1 4) (u64b y1 5) (u64b y1 6) (u64b y1 7),
        IxVM.Refinement.Ingress.w4 (u64b y2 0) (u64b y2 1) (u64b y2 2) (u64b y2 3),
        IxVM.Refinement.Ingress.w4 (u64b y2 4) (u64b y2 5) (u64b y2 6) (u64b y2 7),
        IxVM.Refinement.Ingress.w4 (u64b y3 0) (u64b y3 1) (u64b y3 2) (u64b y3 3),
        IxVM.Refinement.Ingress.w4 (u64b y3 4) (u64b y3 5) (u64b y3 6) (u64b y3 7),
        IxVM.Refinement.Ingress.w4 (u64b y4 0) (u64b y4 1) (u64b y4 2) (u64b y4 3),
        IxVM.Refinement.Ingress.w4 (u64b y4 4) (u64b y4 5) (u64b y4 6) (u64b y4 7),
        IxVM.Refinement.Ingress.w4 (u64b y5 0) (u64b y5 1) (u64b y5 2) (u64b y5 3),
        IxVM.Refinement.Ingress.w4 (u64b y5 4) (u64b y5 5) (u64b y5 6) (u64b y5 7),
        IxVM.Refinement.Ingress.w4 (u64b y6 0) (u64b y6 1) (u64b y6 2) (u64b y6 3),
        IxVM.Refinement.Ingress.w4 (u64b y6 4) (u64b y6 5) (u64b y6 6) (u64b y6 7),
        IxVM.Refinement.Ingress.w4 (u64b y7 0) (u64b y7 1) (u64b y7 2) (u64b y7 3),
        IxVM.Refinement.Ingress.w4 (u64b y7 4) (u64b y7 5) (u64b y7 6) (u64b y7 7)] := by
  rw [← IxVM.Refinement.Ingress.words4_eq _ (by simp [Keyed.flatBytes, Keyed.u64Bytes])]
  rfl

/-- The number of elements a step reads, as the sum of its flags. -/
theorem count8 (d : List UInt64) :
    ((if d.drop 0 = [] then 0 else 1) + (if d.drop 1 = [] then 0 else 1) +
      (if d.drop 2 = [] then 0 else 1) + (if d.drop 3 = [] then 0 else 1) +
      (if d.drop 4 = [] then 0 else 1) + (if d.drop 5 = [] then 0 else 1) +
      (if d.drop 6 = [] then 0 else 1) + (if d.drop 7 = [] then 0 else 1) : F) =
      ((min 8 d.length : Nat) : F) := by
  simp only [List.drop_eq_nil_iff]
  rcases Nat.lt_or_ge d.length 8 with hl | hl
  · interval_cases h : d.length <;> simp <;> norm_num
  · rw [Nat.min_eq_left hl]
    simp only [show ¬ d.length ≤ 0 by omega, show ¬ d.length ≤ 1 by omega,
      show ¬ d.length ≤ 2 by omega, show ¬ d.length ≤ 3 by omega, show ¬ d.length ≤ 4 by omega,
      show ¬ d.length ≤ 5 by omega, show ¬ d.length ≤ 6 by omega, show ¬ d.length ≤ 7 by omega,
      ite_false]
    norm_num

/-! ## The end test -/

theorem elemNode_name :
    constructorName [] (.named "Lists::Node" [.array .field 8]) = elemNode := by
  decide +kernel

theorem rowNode_name :
    constructorName [] (.named "Lists::Node" [.ptr (.named "Lists::Node" [.array .field 8])]) =
      rowNode := by
  decide +kernel

/-- The value `empty` of `b3_rows_chunks`: whether the cursor after the block holds nothing. -/
theorem empty_eval {locals : Environment F Nat} {d : List UInt64} {cp rp v : SourceValue F}
    {m m' : Heap F}
    (hcn : locals.find? (·.1 == "c8") = some ("c8", cp))
    (hrn : locals.find? (·.1 == "r8") = some ("r8", rp)) (hc : Cursor m d cp rp)
    (ev : EvalExpr W [] locals
      (.matchValue (.load (.var "c8"))
        [(.construct (.named "Lists::Node" [.array .field 8]) "Nil" [],
          .matchValue (.load (.var "r8"))
            [(.construct (.named "Lists::Node" [.ptr (.named "Lists::Node" [.array .field 8])])
                "Nil" [], .literal 1),
              (.wildcard, .literal 0)]),
          (.wildcard, .literal 0)]) m v m') :
    v = .field (if d = [] then 1 else 0) ∧ m' = m := by
  obtain ⟨cur, rs, hcur, hrs, hne, rfl⟩ := hc
  obtain ⟨ve, me, bse, be, de, sele, dbe⟩ := ev.matchValue_inv
  obtain ⟨pe, dpe, lde⟩ := de.load_inv
  obtain ⟨rfl, rfl⟩ := pure_var hcn dpe
  rcases hcur.inv lde with ⟨rfl, rfl⟩ | ⟨x, xs, q, rfl, rfl, -⟩
  · rcases selectArm_cons_inv sele with ⟨mt0, rfl⟩ | ⟨nm, -⟩
    swap
    · exact absurd (by rw [elemNode_name]) (matchPattern_construct_none (by trivial) nm [] rfl)
    obtain ⟨vs0, -, -, ml0⟩ := matchPattern_construct_inv mt0
    obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml0
    obtain ⟨vr, mr, bsr, br, dr, selr, dbr⟩ := dbe.matchValue_inv
    obtain ⟨pr, dpr, ldr⟩ := dr.load_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by simpa using hrn) dpr
    rcases hrs.inv ldr with ⟨rfl, rfl⟩ | ⟨row, rows, a, b, rfl, rfl, -, -⟩
    · rcases selectArm_cons_inv selr with ⟨mt1, rfl⟩ | ⟨nm, -⟩
      swap
      · exact absurd (by rw [rowNode_name]) (matchPattern_construct_none (by trivial) nm [] rfl)
      obtain ⟨vs1, -, -, ml1⟩ := matchPattern_construct_inv mt1
      obtain ⟨-, rfl⟩ := matchListWith_nil_inv ml1
      obtain ⟨rfl, rfl⟩ := dbr.literal_inv
      simp
    · rcases selectArm_cons_inv selr with ⟨mt, -⟩ | ⟨-, sel2⟩
      · obtain ⟨vs, hv, -, -⟩ := matchPattern_construct_inv mt
        simp at hv
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
      obtain ⟨rfl, rfl⟩ := dbr.literal_inv
      have hrow : row ≠ [] := hne row (by simp)
      simp [hrow]
  · rcases selectArm_cons_inv sele with ⟨mt, -⟩ | ⟨-, sel2⟩
    · obtain ⟨vs, hv, -, -⟩ := matchPattern_construct_inv mt
      simp at hv
    obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
    obtain ⟨rfl, rfl⟩ := dbe.literal_inv
    simp

/-! ## Expression helpers -/


/-- **`[UInt32::ZERO; 16]`** is sixteen zero words. -/
theorem zero_block_eval {locals : Environment F Nat} {before after : Heap F} {r : SourceValue F}
    (h : EvalExpr W [] locals (.repeat (.global "UInt32::ZERO" (some (.array .field 4))) 16)
      before r after) :
    r = vecV (Vector.replicate 16 (0 : UInt32)) ∧ after = before := by
  obtain ⟨inp, dg, rfl⟩ := h.repeat_inv
  obtain ⟨pat, body, hc, he, db⟩ := dg.global_inv
  rw [Keyed.zero_word_const] at hc
  cases hc
  rw [IxVM.Refinement.Ingress.zero_word_expr] at he
  cases he
  obtain ⟨w, dw, rfl⟩ := db.repeat_inv
  obtain ⟨rfl, rfl⟩ := dw.global_literal_inv Mmcs.byte0_const
  exact ⟨rfl, rfl⟩

/-- The context key of `derive_key("multi-stark/v6/merkle/leaf")`. -/
abbrev leafKey : CV := Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.keyWords

open Aiur.Library.Blake3 (wordOfBytes) in
theorem merkleLeafKey_words :
    Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.v6MerkleLeafKey =
      #v[wordOfBytes 25 40 4 119, wordOfBytes 79 208 29 90, wordOfBytes 184 11 141 47,
        wordOfBytes 50 120 210 57, wordOfBytes 246 48 42 85, wordOfBytes 153 152 108 84,
        wordOfBytes 239 168 16 133, wordOfBytes 102 205 236 131] := by
  decide +kernel

open Aiur.Library.Blake3 (wordOfBytes) in
/-- **`StarkHash::v6_merkle_leaf_cv()`** is the context key of
`derive_key("multi-stark/v6/merkle/leaf")`, CertiFRI's `Blake3Domain.merkleLeaf.keyWords`. -/
theorem merkle_leaf_cv_spec {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "StarkHash::v6_merkle_leaf_cv" [] h r h' cs) :
    r = vecV leafKey ∧ h' = h := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, m1, cs1, m2, cs2, m3, cs3, m4, cs4, m5, cs5, m6, cs6,
    m7, cs7, m8, cs8, rfl, e1, e2, e3, e4, e5, e6, e7, e8, rfl, -⟩ :=
    Obs.«StarkHash::v6_merkle_leaf_cv».obs ev
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e1
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e2
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e3
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e4
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e5
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e6
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e7
  obtain ⟨rfl, rfl⟩ := Keyed.u32_fromBytes_k e8
  refine ⟨?_, rfl⟩
  show _ = vecV (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.v6MerkleLeafKey)
  rw [merkleLeafKey_words]
  have e : (vecV #v[wordOfBytes 25 40 4 119, wordOfBytes 79 208 29 90, wordOfBytes 184 11 141 47,
      wordOfBytes 50 120 210 57, wordOfBytes 246 48 42 85, wordOfBytes 153 152 108 84,
      wordOfBytes 239 168 16 133, wordOfBytes 102 205 236 131] : SourceValue F) =
      .tuple [wv (wordOfBytes 25 40 4 119), wv (wordOfBytes 79 208 29 90),
        wv (wordOfBytes 184 11 141 47), wv (wordOfBytes 50 120 210 57),
        wv (wordOfBytes 246 48 42 85), wv (wordOfBytes 153 152 108 84),
        wv (wordOfBytes 239 168 16 133), wv (wordOfBytes 102 205 236 131)] := rfl
  rw [e]
  simp only [IxVM.Refinement.Ingress.wv_wordOfBytes, IxVM.Refinement.Ingress.w4_lit]
  simp

/-- `pop_let` on the cursor after `k` elements. -/
theorem pop_let_drop {locals : Environment F Nat} {cn rn ln cn' rn' gn : String}
    (d : List UInt64) (k : Nat) {cp rp r : SourceValue F} {rest : Generic.Expr F} {m m' : Heap F}
    (hcn : locals.find? (·.1 == cn) = some (cn, cp))
    (hrn : locals.find? (·.1 == rn) = some (rn, rp))
    (hc : Cursor m (d.drop k) cp rp)
    (ev : EvalExpr W [] locals
      (.letValue (.tuple [.bind ln, .bind cn', .bind rn', .bind gn])
        (.call "Pcs::rows_pop" (some []) [.var cn, .var rn]) rest) m r m') :
    ∃ cp' rp' m'', Cursor m'' (d.drop (k + 1)) cp' rp' ∧ Heap.Extends m m'' ∧
      (∀ y, (d.drop k).head? = some y → y.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) ∧
      EvalExpr W [] ([(ln, u64v ((d.drop k).headD 0)), (cn', cp'), (rn', rp'),
        (gn, .field (if d.drop k = [] then 0 else 1))] ++ locals) rest m'' r m' := by
  obtain ⟨cp', rp', m'', hc', ext, hcan, dr⟩ := pop_let hcn hrn hc ev
  rw [List.tail_drop] at hc'
  exact ⟨cp', rp', m'', hc', ext, hcan, dr⟩

/-- A byte of a local word. -/
local macro "ix%" : term => `(pure_index (pure_var (by first | rfl | simp)) (by rfl))

/-- A block word of four bytes of a local word. -/
local macro "e4%" : term => `(pure_fromBytes (pure_array <| pureArgs_cons ix% <|
  pureArgs_cons ix% <| pureArgs_cons ix% <| pureArgs_cons ix% <| pureArgs_nil _))

/-- A local looked up by evaluation. -/
local macro "lk%" : term => `(pure_var (by first | rfl | simp))

/-! ## `StarkHash::b3_rows_chunks` -/

/-- The specification of `b3_rows_chunks` on the elements `xs` left. Its elements are below the
Goldilocks order, as `Pcs::rows_pop` asserts. -/
def RCSpec (xs : List UInt64) : Prop :=
  ∀ {n : Nat} {c : UInt64} {cv : CV} {layer : List CV} {cp rp ccp cvp lp r : SourceValue F}
    {h h' : Heap F},
    n ≤ 15 → (xs = [] → n = 0) → Cursor h xs cp rp → loadValue h ccp = .ok (u64v c) →
    loadValue h cvp = .ok (vecV cv) → IxVM.Refinement.Ingress.Stack h layer.reverse lp →
    EvalFn W "StarkHash::b3_rows_chunks" [cp, rp, .field (n : F), ccp, cvp, lp] h r h' →
    IxVM.Refinement.Ingress.Stack h'
      (Keyed.hashBlocksK leafKey (Keyed.flatBytes xs) n c cv layer).reverse r ∧
      ∀ x ∈ xs, x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order

theorem kflags75 : Keyed.kFlags true true true = 75 := by decide

/-- The flags `b3_rows_chunks` computes, `64 + start + 2 * end + 8 * root` with
`end = empty + at15 - empty * at15` and `root = empty * (chunk_count = 0)`, are the block flags
`kFlags start (empty ∨ at15) (empty ∧ chunk_count = 0)`. -/
theorem flags_arith {s e a z : Prop} {is : Decidable s} {ie : Decidable e} {ia : Decidable a}
    {iz : Decidable z} {is' : Decidable s} {ie' : Decidable e} {ia' : Decidable a}
    {iz' : Decidable z} :
    ((64 : F) + @ite F s is 1 0 +
        2 * (@ite F e ie 1 0 + @ite F a ia 1 0 - @ite F e ie 1 0 * @ite F a ia 1 0) +
        8 * (@ite F e ie 1 0 * @ite F z iz 1 0)) =
      64 + (if @decide s is' then 1 else 0) +
        2 * (if (@decide e ie' || @decide a ia') then 1 else 0) +
        8 * (if (@decide e ie' && @decide z iz') then 1 else 0) := by
  by_cases hs : s <;> by_cases he : e <;> by_cases ha : a <;> by_cases hz : z <;>
    simp [hs, he, ha, hz]

theorem find_cons_ne {locals : Environment F Nat} {a b : String} {v w : SourceValue F}
    (hab : a ≠ b) (h : locals.find? (·.1 == b) = some (b, w)) :
    ((a, v) :: locals).find? (·.1 == b) = some (b, w) := by
  rw [List.find?_cons_of_neg (by simpa using hab)]
  exact h

/-- The end of a step of `b3_rows_chunks`: the `(empty, at15)` match after the block's chaining
value `digest` is computed, given the specification on shorter inputs. The cursor holds the
elements after the block. -/
theorem rc_tail (xs : List UInt64) (ih : ∀ ys : List UInt64, ys.length < xs.length → RCSpec ys)
    {n : Nat} {c : UInt64} {cv : CV} {layer : List CV} {cp rp ccp lp r : SourceValue F}
    {locals : Environment F Nat} {m h' : Heap F}
    (hn : n ≤ 15) (hxs : xs ≠ []) (hc : Cursor m (xs.drop 8) cp rp)
    (hcc : loadValue m ccp = .ok (u64v c))
    (hl : IxVM.Refinement.Ingress.Stack m layer.reverse lp)
    (fE : locals.find? (·.1 == "empty") =
      some ("empty", .field (if xs.drop 8 = [] then 1 else 0)))
    (fA : locals.find? (·.1 == "at15") =
      some ("at15", .field (if (n : F) - 15 = 0 then 1 else 0)))
    (fD : locals.find? (·.1 == "digest") =
      some ("digest", vecV (compress cv (blockWords (Keyed.flatBytes (xs.take 8))) c
        (8 * min 8 xs.length).toUInt32
        (Keyed.kFlags (decide (n = 0)) (decide (xs.drop 8 = []) || decide (n = 15))
          (decide (xs.drop 8 = []) && decide (c = 0))))))
    (fL : locals.find? (·.1 == "layer") = some ("layer", lp))
    (fC : locals.find? (·.1 == "c8") = some ("c8", cp))
    (fR : locals.find? (·.1 == "r8") = some ("r8", rp))
    (fB : locals.find? (·.1 == "block_no") = some ("block_no", .field (n : F)))
    (fK : locals.find? (·.1 == "chunk_count") = some ("chunk_count", ccp))
    (dm : EvalExpr W [] locals
      (.matchValue (.tuple [.var "empty", .var "at15"])
        [(.tuple [.literal 1, .wildcard],
            .store (.construct "Blake3::LayerNode" (some []) "Push" [.var "layer", .var "digest"])),
          (.tuple [.wildcard, .literal 1],
            .letValue (.bind "leaf_cv") (.call "StarkHash::v6_merkle_leaf_cv" (some []) [])
              (.call "StarkHash::b3_rows_chunks" (some [])
                [.var "c8", .var "r8", .literal 0,
                  .store (.call "UInt64::wrapping_succ" (some []) [.load (.var "chunk_count")]),
                  .store (.var "leaf_cv"),
                  .store (.construct "Blake3::LayerNode" (some []) "Push"
                    [.var "layer", .var "digest"])])),
          (.tuple [.wildcard, .wildcard],
            .call "StarkHash::b3_rows_chunks" (some [])
              [.var "c8", .var "r8", .binary .add (.var "block_no") (.literal 1),
                .var "chunk_count", .store (.var "digest"), .var "layer"])])
      m r h') :
    IxVM.Refinement.Ingress.Stack h'
      (Keyed.hashBlocksK leafKey (Keyed.flatBytes xs) n c cv layer).reverse r ∧
      ∀ x ∈ xs.drop 8, x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order := by
  have hn1024 : n < 1024 := by omega
  set D := compress cv (blockWords (Keyed.flatBytes (xs.take 8))) c
    (8 * min 8 xs.length).toUInt32
    (Keyed.kFlags (decide (n = 0)) (decide (xs.drop 8 = []) || decide (n = 15))
      (decide (xs.drop 8 = []) && decide (c = 0)))
    with hD
  -- the `(empty, at15)` match
  obtain ⟨vt, mt, bst, bodyt, dtu, selt, dbt⟩ := dm.matchValue_inv
  obtain ⟨vs23, args23, rfl⟩ := dtu.tuple_inv
  obtain ⟨w1, vs24, m24, rfl, dw1, args24⟩ := args23.cons_inv
  obtain ⟨rfl, rfl⟩ := pure_var fE dw1
  obtain ⟨w2, vs25, m25, rfl, dw2, args25⟩ := args24.cons_inv
  obtain ⟨rfl, rfl⟩ := pure_var fA dw2
  obtain ⟨rfl, rfl⟩ := args25.nil_inv
  simp only [IxVM.Refinement.Ingress.sub15_eq_zero hn1024] at selt
  by_cases hE : xs.drop 8 = []
  · -- the last block
    have hlen : xs.length ≤ 8 := by
      have := congrArg List.length hE
      simp at this
      omega
    have hpos : 0 < xs.length := List.length_pos_iff.mpr hxs
    refine ⟨?_, fun x hx => by simp [hE] at hx⟩
    rcases selectArm_cons_inv selt with ⟨mt1, rfl⟩ | ⟨nm1, -⟩
    swap
    · exact absurd (by simp [hE]) (Keyed.none_lit1_wild nm1)
    obtain ⟨b1, b2, mtb1, mlb, rfl⟩ :=
      matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt1)
    obtain ⟨-, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mtb1
    obtain ⟨b3, b4, mtb2, mlb2, rfl⟩ := matchListWith_cons_cons_inv mlb
    obtain rfl := matchPattern_wildcard_inv mtb2
    obtain ⟨-, rfl⟩ := matchListWith_nil_inv mlb2
    obtain ⟨pv, mp, dp, rfl, rfl⟩ := dbt.store_inv
    obtain ⟨vs26, args26, rfl⟩ := dp.construct_inv
    obtain ⟨c1, vs27, m27, rfl, dc1, args27⟩ := args26.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var fL dc1
    obtain ⟨c2, vs28, m28, rfl, dc2, args28⟩ := args27.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var fD dc2
    obtain ⟨rfl, rfl⟩ := args28.nil_inv
    have hmodel : Keyed.hashBlocksK leafKey (Keyed.flatBytes xs) n c cv layer = layer ++ [D] := by
      rw [Keyed.hashBlocksK_rows_last leafKey xs n c cv layer hpos hlen, hD,
        List.take_of_length_le hlen, Nat.min_eq_right hlen]
      simp [hE]
    rw [hmodel, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simpa only [instanceName_plain_some, IxVM.Refinement.Ingress.type_construct] using
      IxVM.Refinement.Ingress.stack_push_snoc (cv := D) hl
  · have hlong : 8 < xs.length := by
      by_contra hc'
      apply hE
      rw [List.drop_eq_nil_iff]
      omega
    rcases selectArm_cons_inv selt with ⟨mt1, -⟩ | ⟨-, selt2⟩
    · obtain ⟨b1, b2, mtb1, -, -⟩ :=
        matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt1)
      exact absurd (MatchesConst.some_inv (MatchesConst.literal 1) mtb1).1 (by simp [hE])
    have IH := @ih (xs.drop 8) (by rw [List.length_drop]; omega)
    unfold RCSpec at IH
    by_cases hn15 : n = 15
    · -- a chunk's last block, more input after it
      subst hn15
      rcases selectArm_cons_inv selt2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
      swap
      · exact absurd (by simp) (Keyed.none_wild_lit1 nm2)
      obtain ⟨b1, b2, mtb1, mlb, rfl⟩ :=
        matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt2)
      obtain rfl := matchPattern_wildcard_inv mtb1
      obtain ⟨b3, b4, mtb2, mlb2, rfl⟩ := matchListWith_cons_cons_inv mlb
      obtain ⟨-, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 1) mtb2
      obtain ⟨-, rfl⟩ := matchListWith_nil_inv mlb2
      -- `leaf_cv`
      obtain ⟨vk, mk, bsk, dk, mtk, dcall⟩ := dbt.letValue_inv
      obtain ⟨vs29, m29, args29, ck⟩ := dk.call_inv
      obtain ⟨rfl, rfl⟩ := args29.nil_inv
      rw [instanceName_plain_some] at ck
      obtain ⟨_, cko⟩ := ck.observe
      obtain ⟨rfl, rfl⟩ := merkle_leaf_cv_spec cko
      obtain rfl := matchPattern_bind_inv mtk
      -- the recursive call
      obtain ⟨vs30, m30, args30, crec⟩ := dcall.call_inv
      obtain ⟨u1, vs31, m31, rfl, du1, args31⟩ := args30.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var (find_cons_ne (by decide) fC) du1
      obtain ⟨u2, vs32, m32, rfl, du2, args32⟩ := args31.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var (find_cons_ne (by decide) fR) du2
      obtain ⟨u3, vs33, m33, rfl, du3, args33⟩ := args32.cons_inv
      obtain ⟨rfl, rfl⟩ := du3.literal_inv
      obtain ⟨u4, vs34, m34, rfl, du4, args34⟩ := args33.cons_inv
      obtain ⟨sv, ms, dsv, rfl, rfl⟩ := du4.store_inv
      obtain ⟨vs35, m35, args35, csucc⟩ := dsv.call_inv
      obtain ⟨u5, vs36, m36, rfl, du5, args36⟩ := args35.cons_inv
      obtain ⟨q7, dq7, lq7⟩ := du5.load_inv
      obtain ⟨rfl, rfl⟩ := pure_var (find_cons_ne (by decide) fK) dq7
      obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcc.symm.trans lq7)
      obtain ⟨rfl, rfl⟩ := args36.nil_inv
      rw [instanceName_plain_some] at csucc
      obtain ⟨_, csucco⟩ := csucc.observe
      obtain ⟨rfl, rfl⟩ := Keyed.u64_wrappingSucc_k csucco
      obtain ⟨u6, vs37, m37, rfl, du6, args37⟩ := args34.cons_inv
      obtain ⟨kv, mkv, dkv, rfl, rfl⟩ := du6.store_inv
      obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dkv
      obtain ⟨u7, vs38, m38, rfl, du7, args38⟩ := args37.cons_inv
      obtain ⟨pv, mp, dp, rfl, rfl⟩ := du7.store_inv
      obtain ⟨vs39, args39, rfl⟩ := dp.construct_inv
      obtain ⟨c1, vs40, m40, rfl, dc1, args40⟩ := args39.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var (find_cons_ne (by decide) fL) dc1
      obtain ⟨c2, vs41, m41, rfl, dc2, args41⟩ := args40.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var (find_cons_ne (by decide) fD) dc2
      obtain ⟨rfl, rfl⟩ := args41.nil_inv
      obtain ⟨rfl, rfl⟩ := args38.nil_inv
      rw [instanceName_plain_some] at crec
      simp only [instanceName_plain_some, IxVM.Refinement.Ingress.type_construct] at crec
      rw [show (0 : F) = ((0 : Nat) : F) by simp] at crec
      rw [Keyed.hashBlocksK_rows_end15 leafKey xs c cv layer hlong]
      exact IH (n := 0) (c := c + 1) (cv := leafKey) (layer := layer ++ [D])
        (by omega) (fun _ => rfl)
        (hc.mono ((Heap.Extends.snoc _ _).trans
          ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))))
        (loadValue_extend ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))
          (loadValue_snoc _ _))
        (loadValue_extend (Heap.Extends.snoc _ _) (loadValue_snoc _ _))
        (by
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact IxVM.Refinement.Ingress.stack_push_snoc
            (hl.mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))))
        crec
    · -- a block inside a chunk, more input after it
      rcases selectArm_cons_inv selt2 with ⟨mt2, -⟩ | ⟨-, selt3⟩
      · obtain ⟨b1, b2, -, mlb, -⟩ :=
          matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt2)
        obtain ⟨b3, b4, mtb2, -, -⟩ := matchListWith_cons_cons_inv mlb
        exact absurd (MatchesConst.some_inv (MatchesConst.literal 1) mtb2).1 (by simp [hn15])
      rcases selectArm_cons_inv selt3 with ⟨mt3, rfl⟩ | ⟨-, selt4⟩
      swap
      · exact (selectArm_nil_inv selt4).elim
      obtain ⟨b1, b2, mtb1, mlb, rfl⟩ :=
        matchListWith_cons_cons_inv (matchPattern_tuple_tuple_inv mt3)
      obtain rfl := matchPattern_wildcard_inv mtb1
      obtain ⟨b3, b4, mtb2, mlb2, rfl⟩ := matchListWith_cons_cons_inv mlb
      obtain rfl := matchPattern_wildcard_inv mtb2
      obtain ⟨-, rfl⟩ := matchListWith_nil_inv mlb2
      obtain ⟨vs30, m30, args30, crec⟩ := dbt.call_inv
      obtain ⟨u1, vs31, m31, rfl, du1, args31⟩ := args30.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var fC du1
      obtain ⟨u2, vs32, m32, rfl, du2, args32⟩ := args31.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var fR du2
      obtain ⟨u3, vs33, m33, rfl, du3, args33⟩ := args32.cons_inv
      obtain ⟨rfl, rfl⟩ :=
        (pure_badd (pure_var fB) (pure_literal 1) : Pure _ _ (.field ((n : F) + 1))) du3
      obtain ⟨u4, vs34, m34, rfl, du4, args34⟩ := args33.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var fK du4
      obtain ⟨u5, vs35, m35, rfl, du5, args35⟩ := args34.cons_inv
      obtain ⟨sv, ms, dsv, rfl, rfl⟩ := du5.store_inv
      obtain ⟨rfl, rfl⟩ := pure_var fD dsv
      obtain ⟨u6, vs36, m36, rfl, du6, args36⟩ := args35.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var fL du6
      obtain ⟨rfl, rfl⟩ := args36.nil_inv
      rw [instanceName_plain_some] at crec
      rw [show (n : F) + 1 = ((n + 1 : Nat) : F) by push_cast; ring] at crec
      rw [Keyed.hashBlocksK_rows_mid leafKey xs n c cv layer hlong hn15]
      exact IH (n := n + 1) (c := c) (cv := D) (layer := layer)
        (by omega) (fun h0 => absurd h0 hE) (hc.mono (Heap.Extends.snoc _ _))
        (loadValue_extend (Heap.Extends.snoc _ _) hcc) (loadValue_snoc _ _)
        (hl.mono (Heap.Extends.snoc _ _)) crec


/-- A property of the first element of each of the first eight suffixes holds of the first eight
elements. -/
theorem mem_take8 {P : UInt64 → Prop} {xs : List UInt64}
    (h : ∀ k < 8, ∀ y, (xs.drop k).head? = some y → P y) : ∀ x ∈ xs.take 8, P x := by
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_take] at hi
  split at hi
  · exact h i (by assumption) x (by rw [List.head?_drop]; exact hi)
  · simp at hi

set_option maxRecDepth 4096 in
/-- One step of `b3_rows_chunks`, given the specification on shorter inputs. -/
theorem rc_core (xs : List UInt64) (ih : ∀ ys : List UInt64, ys.length < xs.length → RCSpec ys) :
    RCSpec xs := by
  intro n c cv layer cp rp ccp cvp lp r h h' hn hn0 hc hcc hcv hl ev
  have body := ev.function_inv MultiStarkSource.Aggregate.StarkHash.b3_rows_chunks.lookup
    (by simp [MultiStarkSource.Aggregate.StarkHash.b3_rows_chunks, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.StarkHash.b3_rows_chunks] at body
  -- the first pop
  obtain ⟨cp1, rp1, m1, hc1, ext1, hk0, d1⟩ := pop_let_drop xs 0 (by rfl) (by rfl) hc body
  obtain ⟨vg, mg, bsg, bodyg, dg, selg, dbg⟩ := d1.matchValue_inv
  obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dg
  have hcc1 := loadValue_extend ext1 hcc
  have hcv1 := loadValue_extend ext1 hcv
  have hl1 := hl.mono ext1
  rcases selectArm_literal_inv selg with ⟨hg0, rfl, rfl⟩ | ⟨hg0, selg2⟩
  · -- no element: the empty input's block, if no chunk came before
    have hxs : xs = [] := by
      by_contra hne
      simp [hne] at hg0
    subst hxs
    obtain rfl := hn0 rfl
    refine ⟨?_, fun x hx => by simp at hx⟩
    obtain ⟨vz, mz, bsz, bodyz, dz, selz, dbz⟩ := dbg.matchValue_inv
    obtain ⟨vs, mc, args, cz⟩ := dz.call_inv
    obtain ⟨a1, vs1, ma, rfl, da1, args1⟩ := args.cons_inv
    obtain ⟨p1, dp1, ld1⟩ := da1.load_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dp1
    obtain ⟨rfl, rfl⟩ := args1.nil_inv
    obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcc1.symm.trans ld1)
    rw [instanceName_plain_some] at cz
    obtain ⟨_, czo⟩ := cz.observe
    obtain ⟨rfl, rfl⟩ := Keyed.u64_isZero_k czo
    rw [Keyed.hashBlocksK_rows_nil]
    by_cases hc0 : c = 0
    · subst hc0
      rcases selectArm_literal_inv selz with ⟨-, rfl, rfl⟩ | ⟨hne, -⟩
      swap
      · simp at hne
      obtain ⟨pv, mp, dp, rfl, rfl⟩ := dbz.store_inv
      obtain ⟨vs2, args2, rfl⟩ := dp.construct_inv
      obtain ⟨b1, vs3, mb, rfl, db1, args3⟩ := args2.cons_inv
      obtain ⟨rfl, rfl⟩ := pure_var (by rfl) db1
      obtain ⟨b2, vs4, mb2, rfl, db2, args4⟩ := args3.cons_inv
      obtain ⟨rfl, rfl⟩ := args4.nil_inv
      obtain ⟨vs5, mcc, args5, ccomp⟩ := db2.call_inv
      obtain ⟨x1, vs6, mx1, rfl, dx1, args6⟩ := args5.cons_inv
      obtain ⟨q1, dq1, lq1⟩ := dx1.load_inv
      obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dq1
      obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcv1.symm.trans lq1)
      obtain ⟨x2, vs7, mx2, rfl, dx2, args7⟩ := args6.cons_inv
      obtain ⟨rfl, rfl⟩ := zero_block_eval dx2
      obtain ⟨x3, vs8, mx3, rfl, dx3, args8⟩ := args7.cons_inv
      obtain ⟨q3, dq3, lq3⟩ := dx3.load_inv
      obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dq3
      obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcc1.symm.trans lq3)
      obtain ⟨x4, vs9, mx4, rfl, dx4, args9⟩ := args8.cons_inv
      obtain ⟨rfl, rfl⟩ := dx4.literal_inv
      obtain ⟨x5, vs10, mx5, rfl, dx5, args10⟩ := args9.cons_inv
      obtain ⟨rfl, rfl⟩ := dx5.literal_inv
      obtain ⟨rfl, rfl⟩ := args10.nil_inv
      rw [instanceName_plain_some] at ccomp
      rw [show (0 : F) = ((0 : Nat) : F) by simp,
        show (75 : F) = (((75 : UInt32).toNat : Nat) : F) by simp] at ccomp
      obtain ⟨rfl, rfl⟩ := Keyed.compress_init_spec (len := 0) (by norm_num) (by decide) ccomp
      rw [ite_eq_left rfl, List.reverse_append, List.reverse_singleton,
        List.singleton_append, Aiur.Library.Blake3.blockWords_nil, kflags75,
        show (Nat.toUInt32 0 : UInt32) = 0 from rfl]
      simpa only [instanceName_plain_some, IxVM.Refinement.Ingress.type_construct] using
        IxVM.Refinement.Ingress.stack_push_snoc
          (cv := compress cv (Vector.replicate 16 0) 0 0 75) hl1
    · rcases selectArm_literal_inv selz with ⟨hz, -, -⟩ | ⟨-, selz2⟩
      · simp [hc0] at hz
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selz2
      obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dbz
      simpa [hc0] using hl1
  · -- an element: a block of up to eight elements
    have hxs : xs ≠ [] := by
      intro e
      subst e
      exact absurd (by simp) hg0
    obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selg2
    obtain ⟨cp2, rp2, m2, hc2, ext2, hk1, d2⟩ := pop_let_drop xs 1 (by rfl) (by rfl) hc1 dbg
    obtain ⟨cp3, rp3, m3, hc3, ext3, hk2, d3⟩ := pop_let_drop xs 2 (by rfl) (by rfl) hc2 d2
    obtain ⟨cp4, rp4, m4, hc4, ext4, hk3, d4⟩ := pop_let_drop xs 3 (by rfl) (by rfl) hc3 d3
    obtain ⟨cp5, rp5, m5, hc5, ext5, hk4, d5⟩ := pop_let_drop xs 4 (by rfl) (by rfl) hc4 d4
    obtain ⟨cp6, rp6, m6, hc6, ext6, hk5, d6⟩ := pop_let_drop xs 5 (by rfl) (by rfl) hc5 d5
    obtain ⟨cp7, rp7, m7, hc7, ext7, hk6, d7⟩ := pop_let_drop xs 6 (by rfl) (by rfl) hc6 d6
    obtain ⟨cp8, rp8, m8, hc8, ext8, hk7, d8⟩ := pop_let_drop xs 7 (by rfl) (by rfl) hc7 d7
    rw [show 7 + 1 = 8 from rfl] at hc8
    have ext18 := ext2.trans (ext3.trans (ext4.trans (ext5.trans (ext6.trans (ext7.trans ext8)))))
    have hcc8 := loadValue_extend ext18 hcc1
    have hcv8 := loadValue_extend ext18 hcv1
    have hl8 := hl1.mono ext18
    -- `nbytes`
    obtain ⟨nb, mn, bsn, dnb, mtn, dn⟩ := d8.letValue_inv
    obtain ⟨rfl, rfl⟩ := (Pure.congr (pure_bmul (pure_literal 8)
      (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd (pure_badd lk% lk%) lk%)
        lk%) lk%) lk%) lk%) lk%))
      (w := .field ((8 * min 8 xs.length : Nat) : F))
      (by rw [count8 xs, Nat.cast_mul, Nat.cast_ofNat])) dnb
    obtain rfl := matchPattern_bind_inv mtn
    -- `block`
    obtain ⟨blk, mb, bsb, dbl, mtb, db⟩ := dn.letValue_inv
    obtain ⟨rfl, rfl⟩ := (Pure.congr
      (pure_array <| pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <|
        pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <|
        pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <|
        pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <| pureArgs_cons e4% <|
        pureArgs_cons e4% <| pureArgs_nil _)
      (w := vecV (blockWords (Keyed.flatBytes (xs.take 8))))
      (by first
        | (rw [← block_pad8, pad8, block_value]; done)
        | (rw [← block_pad8, pad8, block_value]; rfl))) dbl
    obtain rfl := matchPattern_bind_inv mtb
    -- `empty`
    obtain ⟨ve, me, bse, dem, mte, de⟩ := db.letValue_inv
    obtain ⟨rfl, rfl⟩ := empty_eval (by rfl) (by rfl) hc8 dem
    obtain rfl := matchPattern_bind_inv mte
    -- `at15`
    obtain ⟨va, ma, bsa, dat, mta, da⟩ := de.letValue_inv
    obtain ⟨vs11, m11, args11, cat⟩ := dat.call_inv
    obtain ⟨y1, vs12, m12, rfl, dy1, args12⟩ := args11.cons_inv
    obtain ⟨rfl, rfl⟩ := (pure_bsub lk% (pure_literal 15) : Pure _ _ (.field ((n : F) - 15))) dy1
    obtain ⟨rfl, rfl⟩ := args12.nil_inv
    rw [instanceName_plain_some] at cat
    obtain ⟨_, cato⟩ := cat.observe
    obtain ⟨rfl, rfl⟩ := Keyed.fields_isZero_k' cato
    obtain rfl := matchPattern_bind_inv mta
    -- `start_flag`
    obtain ⟨vst, mst, bsst, dst, mtst, dsf⟩ := da.letValue_inv
    obtain ⟨vs13, m13, args13, cst⟩ := dst.call_inv
    obtain ⟨y2, vs14, m14, rfl, dy2, args14⟩ := args13.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dy2
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at cst
    obtain ⟨_, csto⟩ := cst.observe
    obtain ⟨rfl, rfl⟩ := Keyed.fields_isZero_k' csto
    obtain rfl := matchPattern_bind_inv mtst
    -- `end_flag`
    obtain ⟨ven, men, bsen, den, mten, dend⟩ := dsf.letValue_inv
    obtain ⟨rfl, rfl⟩ := (pure_bsub (pure_badd lk% lk%) (pure_bmul lk% lk%)) den
    obtain rfl := matchPattern_bind_inv mten
    -- `root_flag`
    obtain ⟨vr, mr, bsr, drt, mtr, drf⟩ := dend.letValue_inv
    obtain ⟨x, y, mxy, dx, dy, opr⟩ := drt.binary_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dx
    obtain ⟨vs15, m15, args15, ciz⟩ := dy.call_inv
    obtain ⟨y3, vs16, m16, rfl, dy3, args16⟩ := args15.cons_inv
    obtain ⟨q4, dq4, lq4⟩ := dy3.load_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dq4
    obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcc8.symm.trans lq4)
    obtain ⟨rfl, rfl⟩ := args16.nil_inv
    rw [instanceName_plain_some] at ciz
    obtain ⟨_, cizo⟩ := ciz.observe
    obtain ⟨rfl, rfl⟩ := Keyed.u64_isZero_k cizo
    obtain rfl := IxVM.Refinement.Ingress.binop_mul opr
    obtain rfl := matchPattern_bind_inv mtr
    -- `flags`
    have hn1024 : n < 1024 := by omega
    obtain ⟨vf, mf, bsf, dfl, mtf, dfg⟩ := drf.letValue_inv
    obtain ⟨rfl, rfl⟩ := (Pure.congr (pure_badd (pure_badd (pure_badd (pure_literal 64) lk%)
        (pure_bmul (pure_literal 2) lk%)) (pure_bmul (pure_literal 8) lk%))
      (w := .field (((Keyed.kFlags (decide (n = 0)) (decide (xs.drop 8 = []) || decide (n = 15))
        (decide (xs.drop 8 = []) && decide (c = 0))).toNat : Nat) : F))
      (by
        rw [Keyed.kFlags_field]
        congr 1
        simp only [IxVM.Refinement.Ingress.cast_eq_zero hn1024,
          IxVM.Refinement.Ingress.sub15_eq_zero hn1024]
        exact flags_arith)) dfl
    obtain rfl := matchPattern_bind_inv mtf
    -- `digest`
    obtain ⟨vd, md, bsd, ddg, mtd, dm⟩ := dfg.letValue_inv
    obtain ⟨vs17, m17, args17, ccomp⟩ := ddg.call_inv
    obtain ⟨z1, vs18, m18, rfl, dz1, args18⟩ := args17.cons_inv
    obtain ⟨q5, dq5, lq5⟩ := dz1.load_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dq5
    obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcv8.symm.trans lq5)
    obtain ⟨z2, vs19, m19, rfl, dz2, args19⟩ := args18.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dz2
    obtain ⟨z3, vs20, m20, rfl, dz3, args20⟩ := args19.cons_inv
    obtain ⟨q6, dq6, lq6⟩ := dz3.load_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dq6
    obtain rfl := IxVM.Refinement.Ingress.ok_inj (hcc8.symm.trans lq6)
    obtain ⟨z4, vs21, m21, rfl, dz4, args21⟩ := args20.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dz4
    obtain ⟨z5, vs22, m22, rfl, dz5, args22⟩ := args21.cons_inv
    obtain ⟨rfl, rfl⟩ := pure_var (by rfl) dz5
    obtain ⟨rfl, rfl⟩ := args22.nil_inv
    rw [instanceName_plain_some] at ccomp
    have hmin : 8 * min 8 xs.length < 256 := by omega
    obtain ⟨rfl, rfl⟩ := Keyed.compress_init_spec (len := 8 * min 8 xs.length) hmin
      (Keyed.kFlags_lt _ _ _) ccomp
    obtain rfl := matchPattern_bind_inv mtd
    obtain ⟨hst, hrest⟩ := rc_tail xs ih hn hxs hc8 hcc8 hl8 (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) dm
    refine ⟨hst, fun x hx => ?_⟩
    rw [← List.take_append_drop 8 xs, List.mem_append] at hx
    rcases hx with hx | hx
    · exact mem_take8 (fun k hk => by interval_cases k <;> assumption) x hx
    · exact hrest x hx

theorem rows_chunks_le (N : Nat) : ∀ xs : List UInt64, xs.length ≤ N → RCSpec xs := by
  induction N with
  | zero =>
    intro xs hxs
    exact rc_core xs (fun ys hlt => absurd hlt (by omega))
  | succ N ih =>
    intro xs hxs
    exact rc_core xs (fun ys hlt => ih ys (by omega))

/-- **`StarkHash::b3_rows_chunks(cur, rows, block_no, chunk_count, cv, layer)`**: on a cursor
holding the elements `xs`, block number `n`, a pointer to the chunk counter `c`, a pointer to
the chaining value `cv` and a stack holding `layer` (last first), the result is a stack holding
the chaining values of `hashBlocksK` under the leaf key on the bytes of `xs`, in an extension of
the heap. `xs` may be empty only at the start of the input. Every element of `xs` is below
the Goldilocks order. -/
theorem rows_chunks_spec (xs : List UInt64) {n : Nat} {c : UInt64} {cv : CV} {layer : List CV}
    {cp rp ccp cvp lp r : SourceValue F} {h h' : Heap F}
    (hn : n ≤ 15) (hn0 : xs = [] → n = 0) (hc : Cursor h xs cp rp)
    (hcc : loadValue h ccp = .ok (u64v c)) (hcv : loadValue h cvp = .ok (vecV cv))
    (hl : IxVM.Refinement.Ingress.Stack h layer.reverse lp)
    (ev : EvalFn W "StarkHash::b3_rows_chunks" [cp, rp, .field (n : F), ccp, cvp, lp] h r h') :
    Heap.Extends h h' ∧ IxVM.Refinement.Ingress.Stack h'
      (Keyed.hashBlocksK leafKey (Keyed.flatBytes xs) n c cv layer).reverse r ∧
      ∀ x ∈ xs, x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order :=
  ⟨ev.heap_extends, rows_chunks_le xs.length xs (le_refl _) hn hn0 hc hcc hcv hl ev⟩

/-! ## `StarkHash::b3_rows` -/

/-- The empty list of words `b3_rows` starts from. -/
abbrev elemNil : SourceValue F := .construct elemNode "Nil" []

/-- The chunk counter `0` `b3_rows` starts from. -/
abbrev zero8 : SourceValue F := .tuple (List.replicate 8 (.field 0))

/-- The empty layer stack `b3_rows` starts from. -/
abbrev layerNil : SourceValue F := .construct "Blake3::LayerNode" "Nil" []

/-- **`StarkHash::b3_rows(rows)`** hashes the elements of the rows: on a list holding nonempty
rows `rs` whose bytes number fewer than `2^64`, the result is a chaining value whose bytes are
CertiFRI's `Blake3Domain.merkleLeaf.hash` of the bytes of the elements, each little-endian, in an
extension of the heap. Every element is below the Goldilocks order: `Pcs::rows_pop` asserts
it of each. -/
theorem b3_rows_spec {rs : List (List UInt64)} {rp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_rows" [rp] h r h') (hr : RowList h rs rp)
    (hne : ∀ q ∈ rs, q ≠ []) (native : (Keyed.flatBytes rs.flatten).length < 2 ^ 64) :
    Heap.Extends h h' ∧ (∀ x ∈ rs.flatten, x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) ∧
      ∃ cv, r = vecV cv ∧
      (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash ⟨(Keyed.flatBytes rs.flatten).toArray⟩).toBytes =
        ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray := by
  refine ⟨ev.heap_extends, ?_⟩
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨v, m0, cs0, m1, cs1, v2, m2, cs2, m3, m4, m5, evk, hm1, hm3, hm4, hm5, evc, evl, -⟩ :=
    Obs.«StarkHash::b3_rows».obs ob
  obtain ⟨hv, hm0⟩ := merkle_leaf_cv_spec evk
  subst hv
  subst m0
  subst hm1 hm3 hm4 hm5
  have e1 := Heap.Extends.snoc h (vecV leafKey)
  have e2 := Heap.Extends.snoc (h ++ [vecV leafKey]) elemNil
  have e3 := Heap.Extends.snoc (h ++ [vecV leafKey] ++ [elemNil]) zero8
  have e4 := Heap.Extends.snoc (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8]) layerNil
  have hcur : Cursor (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8] ++ [layerNil])
      rs.flatten (.ptr (.enum elemNode) (h ++ [vecV leafKey]).length) rp :=
    ⟨[], rs, ElemList.mono (e3.trans e4) (.nil (by simp)),
      hr.mono (e1.trans (e2.trans (e3.trans e4))), hne, by simp⟩
  have hcc : loadValue (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8] ++ [layerNil])
      (.ptr (.tuple (List.map Value.type (List.replicate 8 ((.field 0) : SourceValue F))))
        (h ++ [vecV leafKey] ++ [elemNil]).length) = .ok (u64v 0) := by
    have e := loadValue_snoc (h ++ [vecV leafKey] ++ [elemNil]) zero8
    rw [IxVM.Refinement.Ingress.type_tuple] at e
    rw [u64v_zero]
    exact loadValue_extend e4 e
  have hk : loadValue (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8] ++ [layerNil])
      (.ptr (vecV leafKey : SourceValue F).type h.length) = .ok (vecV leafKey) :=
    loadValue_extend (e2.trans (e3.trans e4)) (loadValue_snoc _ _)
  have hst : IxVM.Refinement.Ingress.Stack (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8] ++
      [layerNil]) ([] : List CV).reverse
      (.ptr (.enum "Blake3::LayerNode") (h ++ [vecV leafKey] ++ [elemNil] ++ [zero8]).length) :=
    IxVM.Refinement.Ingress.stack_nil_snoc _
  obtain ⟨ext1, hst1, hcan⟩ :=
    rows_chunks_spec rs.flatten (n := 0) (c := 0) (cv := leafKey) (layer := [])
      (by omega) (fun _ => rfl) hcur hcc hk hst (by simpa only [Nat.cast_zero] using evc.erase)
  obtain ⟨-, rfl⟩ := Keyed.compress_layer_spec leafKey _ evl.erase (loadValue_extend ext1 hk) hst1
  refine ⟨hcan, _, rfl, ?_⟩
  have hm : Keyed.clM leafKey (Keyed.hashBlocksK leafKey (Keyed.flatBytes rs.flatten) 0 0 leafKey
      []).reverse = Keyed.hashModelK leafKey (Keyed.flatBytes rs.flatten) := rfl
  rw [hm, Keyed.hashModelK_spec _ _ native, Ix.Cert.MultiStark.blake3Domain_hash_eq_digestWith,
    show Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.domainFlags = 64 by decide,
    Ix.Cert.MultiStark.digestWith_eq_cvBytes_digestCVWith]


/-! ## Rows of Goldilocks elements

CertiFRI hashes a row of Goldilocks elements as the concatenation of their canonical words, each
little-endian (`Hashers.rowBytes`). On rows of canonical words these are the bytes `b3_rows`
hashes. -/

/-- A byte of a word shifted right by `8 * k` bits is its byte `k`. -/
theorem shr_toUInt8 (w s : UInt64) {k : Nat} (hs : s.toNat = 8 * k) (hk : k < 8) :
    (w >>> s).toUInt8 = u64b w k := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs,
    Nat.mod_eq_of_lt (show 8 * k < 64 by omega), Nat.shiftRight_eq_div_pow,
    IxVM.Refinement.Ingress.u64b, pow_mul]
  simp

theorem toUInt8_eq (w : UInt64) : w.toUInt8 = u64b w 0 := by
  apply UInt8.toNat_inj.mp
  simp [IxVM.Refinement.Ingress.u64b]

theorem pushBytes_toList (bytes : ByteArray) (a : Cryptix.CertiFRI.P3.Goldilocks) :
    (Cryptix.CertiFRI.P3.Goldilocks.pushBytes bytes a).data.toList =
      bytes.data.toList ++ Keyed.u64Bytes a.val := by
  simp only [Cryptix.CertiFRI.P3.Goldilocks.pushBytes, ByteArray.data_push, Array.toList_push,
    List.append_assoc, List.singleton_append, Keyed.u64Bytes]
  rw [shr_toUInt8 a.val 8 (k := 1) rfl (by omega), shr_toUInt8 a.val 16 (k := 2) rfl (by omega),
    shr_toUInt8 a.val 24 (k := 3) rfl (by omega), shr_toUInt8 a.val 32 (k := 4) rfl (by omega),
    shr_toUInt8 a.val 40 (k := 5) rfl (by omega), shr_toUInt8 a.val 48 (k := 6) rfl (by omega),
    shr_toUInt8 a.val 56 (k := 7) rfl (by omega), toUInt8_eq]
  simp only [List.cons_append, List.nil_append]

theorem foldl_pushBytes_toList : ∀ (l : List Cryptix.CertiFRI.P3.Goldilocks) (bytes : ByteArray),
    (l.foldl Cryptix.CertiFRI.P3.Goldilocks.pushBytes bytes).data.toList =
      bytes.data.toList ++ Keyed.flatBytes (l.map (·.val))
  | [], bytes => by simp [Keyed.flatBytes_nil]
  | a :: l, bytes => by
    rw [List.foldl_cons, foldl_pushBytes_toList l, pushBytes_toList, List.map_cons,
      Keyed.flatBytes_cons, List.append_assoc]

theorem byteArray_eq_of_toList {b : ByteArray} {l : List UInt8} (h : b.data.toList = l) :
    b = ⟨l.toArray⟩ := by
  cases b with
  | mk d =>
    rw [← h, Array.toArray_toList]

/-- **CertiFRI's bytes of a row** of Goldilocks elements are the little-endian bytes of their
canonical words. -/
theorem rowBytes_eq (row : List Cryptix.CertiFRI.P3.Goldilocks) :
    Cryptix.CertiFRI.P3.Hashers.rowBytes row.toArray = ⟨(Keyed.flatBytes (row.map (·.val))).toArray⟩ := by
  apply byteArray_eq_of_toList
  rw [Cryptix.CertiFRI.P3.Hashers.rowBytes, List.foldl_toArray, foldl_pushBytes_toList]
  rfl

/-- **`StarkHash::b3_rows` on rows of Goldilocks elements**: on a list holding the canonical
words of nonempty rows `gs` of fewer than `2^61` elements in all, the result is a chaining value
whose bytes are CertiFRI's `Blake3Domain.merkleLeaf.hash` of `Hashers.rowBytes` of the rows'
concatenation, in an extension of the heap. -/
theorem b3_rows_goldilocks_spec {gs : List (List Cryptix.CertiFRI.P3.Goldilocks)} {rp r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "StarkHash::b3_rows" [rp] h r h')
    (hr : RowList h (gs.map (·.map (·.val))) rp) (hne : ∀ q ∈ gs, q ≠ [])
    (native : 8 * gs.flatten.length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ cv, r = vecV cv ∧
      (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash
          (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray)).toBytes =
        ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray := by
  have hflat : (gs.map (·.map (·.val))).flatten = gs.flatten.map (·.val) := by
    rw [List.map_flatten]
  obtain ⟨ext, -, cv, hcv, hh⟩ := b3_rows_spec ev hr
    (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      simpa using hne q' hq')
    (by rw [hflat, Keyed.flatBytes_length, List.length_map]; exact native)
  refine ⟨ext, cv, hcv, ?_⟩
  rw [rowBytes_eq, ← hflat]
  exact hh


theorem ofUInt64_val {x : UInt64} (hx : x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) :
    (Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 x).val = x := by
  have hp : (0xFFFFFFFF00000001 : UInt64).toNat = Cryptix.CertiFRI.P3.Goldilocks.order := rfl
  have h : x < 0xFFFFFFFF00000001 := UInt64.lt_iff_toNat_lt.mpr (by rw [hp]; exact hx)
  simp only [Cryptix.CertiFRI.P3.Goldilocks.ofUInt64, h, ↓reduceDIte]

/-- **`StarkHash::b3_rows` hashes rows of Goldilocks elements**: on a list holding nonempty rows
`rs` whose bytes number fewer than `2^64`, the rows are the canonical words of rows `gs` of
Goldilocks elements, and the result is a chaining value whose bytes are CertiFRI's
`Blake3Domain.merkleLeaf.hash` of `Hashers.rowBytes` of the concatenation of `gs`, in an extension
of the heap. -/
theorem b3_rows_rowBytes_spec {rs : List (List UInt64)} {rp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::b3_rows" [rp] h r h') (hr : RowList h rs rp)
    (hne : ∀ q ∈ rs, q ≠ []) (native : (Keyed.flatBytes rs.flatten).length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ gs : List (List Cryptix.CertiFRI.P3.Goldilocks), gs.map (·.map (·.val)) = rs ∧
      ∃ cv, r = vecV cv ∧
        (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash
            (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray)).toBytes =
          ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray := by
  obtain ⟨ext, hcan, cv, hcv, hh⟩ := b3_rows_spec ev hr hne native
  have hrow : ∀ q ∈ rs, (q.map Cryptix.CertiFRI.P3.Goldilocks.ofUInt64).map (·.val) = q := by
    intro q hq
    rw [List.map_map]
    conv_rhs => rw [← List.map_id q]
    exact List.map_congr_left
      (fun x hx => ofUInt64_val (hcan x (List.mem_flatten.mpr ⟨q, hq, hx⟩)))
  have hgs : (rs.map (·.map Cryptix.CertiFRI.P3.Goldilocks.ofUInt64)).map (·.map (·.val)) = rs := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id rs]
    exact List.map_congr_left hrow
  refine ⟨ext, _, hgs, cv, hcv, ?_⟩
  rw [rowBytes_eq, List.map_flatten, hgs]
  exact hh

end MultiStarkSource.Aggregate.Rows
