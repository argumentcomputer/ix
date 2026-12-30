import IxVM_A.Obs.Bytes
import IxVM_A.Obs.UInt8
import Ix.IxVM_A.Refinement.Address64
import Aiur.Generic.Refinement.Obs
import Aiur.Library.Bytes.Correctness
import Aiur.Library.U64.Goldilocks
import Mathlib.Tactic.IntervalCases

/-! # Native 64-byte `B2M16` addresses and `Bytes::address_eq` on `IxVM_A.source.world`

Re-exports `Address64`, `addrTy64`, `RepAddress64`, `RepAddress64Ref` from
`Ix.IxVM_A.Refinement.Address64` and proves source-level refinement of `Bytes::pack7`,
`Bytes::address_eq_tail`, and `Bytes::address_eq` over `IxVM_A.source.world`.

`Bytes::address_eq(a, b)` checks byte 0 first, then compares bytes 1..63 in nine exact
7-byte Goldilocks-packed limbs (`9 * 7 = 63`, `256^7 = 2^56 < p`), returning `1` iff
`a = b` and `0` otherwise without allocating. -/

namespace IxVM.Refinement.Lib

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxVM.Refinement.Obs (W)
open IxVM_A (F)

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## Re-exported 64-byte address representation -/

abbrev Address64 := IxVM.Refinement.Address64
abbrev addrTy64 := IxVM.Refinement.addrTy64
abbrev RepAddress64 := IxVM.Refinement.RepAddress64
abbrev RepAddress64Ref := IxVM.Refinement.RepAddress64Ref
abbrev repAddress64_heapMono₂ := @IxVM.Refinement.repAddress64_heapMono₂
abbrev repAddress64Ref_heapMono₂ := @IxVM.Refinement.repAddress64Ref_heapMono₂
abbrev addrCell64 := IxVM.Refinement.addrCell64
abbrev addrCell64_length := @IxVM.Refinement.addrCell64_length
abbrev addrCell64_type := @IxVM.Refinement.addrCell64_type
abbrev load_addr64 := @IxVM.Refinement.load_addr64
abbrev projectValue_addrCell64 := @IxVM.Refinement.projectValue_addrCell64

theorem _root_.IxVM.Refinement.repAddress64_inj {h : Heap F} {a b : Address64} {v : SourceValue F}
    (ha : RepAddress64 h a v) (hb : RepAddress64 h b v) : a = b := by
  have heq : a.toList.map (fun x => (Value.field (x.toNat : F) : SourceValue F)) =
      b.toList.map (fun x => (Value.field (x.toNat : F) : SourceValue F)) := by
    have h1 : Value.tuple (a.toList.map fun x => .field (x.toNat : F)) =
        Value.tuple (b.toList.map fun x => .field (x.toNat : F)) := ha.symm.trans hb
    exact Value.tuple.inj h1
  apply Vector.ext
  intro i hi
  have hget := congrArg (fun l => l[i]?) heq
  simp only [List.getElem?_map, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi,
    Option.map_some, Option.some.injEq, Value.field.injEq] at hget
  exact UInt8.toNat_inj.mp (IxVM_A.natCast_inj
    (by have := a[i].toNat_lt; omega) (by have := b[i].toNat_lt; omega) hget)

theorem _root_.IxVM.Refinement.repAddress64Ref_inj {ty : Aiur.Ty} {h : Heap F}
    {a b : Address64} {v : SourceValue F}
    (ha : RepAddress64Ref ty h a v) (hb : RepAddress64Ref ty h b v) : a = b := by
  obtain ⟨n1, c1, rfl, hc1, hr1⟩ := ha
  obtain ⟨n2, c2, hptr, hc2, hr2⟩ := hb
  obtain ⟨-, rfl⟩ := Value.ptr.inj hptr
  have hceq : c1 = c2 := Option.some.inj (hc1.symm.trans hc2)
  subst hceq
  exact IxVM.Refinement.repAddress64_inj hr1 hr2

theorem _root_.IxVM.Refinement.repAddress64Ref_eq_of_heapValueEq {ty : Aiur.Ty} {h : Heap F}
    {a b : Address64} {x y : SourceValue F}
    (ha : RepAddress64Ref ty h a x) (hb : RepAddress64Ref ty h b y)
    (heq : HeapValueEq h x y) : a = b := by
  obtain ⟨n1, c1, rfl, hc1, hr1⟩ := ha
  obtain ⟨n2, c2, rfl, hc2, hr2⟩ := hb
  cases heq with
  | refl =>
    have hceq : c1 = c2 := Option.some.inj (hc1.symm.trans hc2)
    subst hceq
    exact IxVM.Refinement.repAddress64_inj hr1 hr2
  | ptr h1 h2 _ _ contents =>
    have hs1 : c1 = _ := Option.some.inj (hc1.symm.trans h1)
    have hs2 : c2 = _ := Option.some.inj (hc2.symm.trans h2)
    subst hs1 hs2
    have hfree : c1.pointerFree = true := by
      rw [hr1]
      simp [Value.pointerFree]
    have hceq : c1 = c2 := contents.eq_of_pointerFree hfree
    subst hceq
    exact IxVM.Refinement.repAddress64_inj hr1 hr2

abbrev repAddress64_inj := @IxVM.Refinement.repAddress64_inj
abbrev repAddress64Ref_inj := @IxVM.Refinement.repAddress64Ref_inj
abbrev repAddress64Ref_eq_of_heapValueEq := @IxVM.Refinement.repAddress64Ref_eq_of_heapValueEq

/-- Reusable inversion for any two-argument `ptr_eq` fast-path wrapper
`match ptr_eq(p1, p2) { 1 => 1, _ => callee(p1, p2) }`. -/
theorem obs_ptrEq_wrapper_inv {p1 p2 callee : String} {x y r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hne : (p1 == p2) = false)
    (d : ObsExpr W [] [(p1, x), (p2, y)]
      (.matchValue (.builtin .ptrEq [.var p1, .var p2])
        [(Generic.Pattern.literal 1, .literal 1),
         (Generic.Pattern.wildcard, .call callee (some []) [.var p1, .var p2])]) h r h' cs) :
    (HeapValueEq h x y ∧ r = .field 1 ∧ h' = h ∧ cs = []) ∨
    (∃ cs', ObsFn W callee [x, y] h r h' cs' ∧ cs = ⟨callee, [x, y], h⟩ :: cs') := by
  obtain ⟨v, m, bs, body, cs1, cs2, dpe, sel, db, hcs⟩ := d.matchValue_inv
  obtain ⟨vs, dargs, hpe⟩ := dpe.builtin_inv
  obtain ⟨v1, vs1, m1, c1, c12, rfl, d1, dargs1, hcs1⟩ := dargs.cons_inv
  obtain ⟨v2, vs2, m2, c2, c23, rfl, d2, dargs2, hcs12⟩ := dargs1.cons_inv
  obtain ⟨rfl, hm, rfl⟩ := dargs2.nil_inv
  obtain ⟨l1, hm1, rfl⟩ := d1.var_inv
  obtain ⟨l2, hm2, rfl⟩ := d2.var_inv
  subst m; subst m2; subst m1
  have hv1 : v1 = x := by
    have hlook : ([(p1, x), (p2, y)] : List (String × SourceValue F)).find? (·.1 == p1) =
        some (p1, x) := by simp
    exact (Prod.mk.inj (Option.some.inj (l1.symm.trans hlook))).2
  have hv2 : v2 = y := by
    have hlook : ([(p1, x), (p2, y)] : List (String × SourceValue F)).find? (·.1 == p2) =
        some (p2, y) := by simp [List.find?, hne]
    exact (Prod.mk.inj (Option.some.inj (l2.symm.trans hlook))).2
  subst v1; subst v2; subst hcs1; subst hcs12
  simp only [List.append_nil, List.nil_append] at hcs
  subst hcs
  rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨_, sel2⟩
  · obtain ⟨hv, hbs⟩ := MatchesConst.some_inv (MatchesConst.literal (1 : F)) mt
    subst v; subst hbs
    obtain ⟨hr, hh, hcs2⟩ := db.literal_inv
    subst r; subst h'; subst hcs2
    change Builtin.ptrEqEval h [x, y] (.field (1 : F)) at hpe
    cases x with
    | ptr t1 a1 =>
      cases y with
      | ptr t2 a2 =>
        obtain ⟨rfl, _, _, eqb, heqb, hsound⟩ := hpe
        cases eqb
        · simp at heqb
        · exact .inl ⟨hsound rfl, rfl, rfl, rfl⟩
      | field _ | tuple _ | construct _ _ _ => exact hpe.elim
    | field _ | tuple _ | construct _ _ _ => exact hpe.elim
  · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, _⟩
    · have hbs := matchPattern_wildcard_inv mt2
      subst hbs
      simp only [List.nil_append] at db
      obtain ⟨cvals, cm, cc1, cc2, cargs, evc, hcs2⟩ := db.call_inv
      rw [instanceName_plain_some] at evc hcs2
      obtain ⟨u1, us1, cm1, cc1a, cc1b, rfl, du1, cargs1, hcc1⟩ := cargs.cons_inv
      obtain ⟨u2, us2, cm2, cc2a, cc2b, rfl, du2, cargs2, hcc2⟩ := cargs1.cons_inv
      obtain ⟨rfl, hcm, rfl⟩ := cargs2.nil_inv
      obtain ⟨lu1, hcm1, rfl⟩ := du1.var_inv
      obtain ⟨lu2, hcm2, rfl⟩ := du2.var_inv
      subst cm; subst cm2; subst cm1
      have hu1 : u1 = x := by
        have hlook : ([(p1, x), (p2, y)] : List (String × SourceValue F)).find? (·.1 == p1) =
            some (p1, x) := by simp
        exact (Prod.mk.inj (Option.some.inj (lu1.symm.trans hlook))).2
      have hu2 : u2 = y := by
        have hlook : ([(p1, x), (p2, y)] : List (String × SourceValue F)).find? (·.1 == p2) =
            some (p2, y) := by simp [List.find?, hne]
        exact (Prod.mk.inj (Option.some.inj (lu2.symm.trans hlook))).2
      subst u1; subst u2; subst hcc1; subst hcc2
      simp only [List.append_nil, List.nil_append] at hcs2
      exact .inr ⟨cc2, evc, hcs2⟩
    · exact (matchPattern_wildcard_none nm2).elim

/-! ## Exact 7-byte Goldilocks limb packing (`256^7 = 2^56 < p`) -/

/-- Little-endian 7-byte integer packing (`< 2^56 < Goldilocks.p`). -/
def pack7Nat (b0 b1 b2 b3 b4 b5 b6 : UInt8) : Nat :=
  ((((((b6.toNat * 256 + b5.toNat) * 256 + b4.toNat) * 256 + b3.toNat) * 256 +
    b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat)

theorem pack7Nat_lt (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    pack7Nat b0 b1 b2 b3 b4 b5 b6 < 18446744069414584321 := by
  unfold pack7Nat
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt; have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt
  omega

theorem pack7Nat_inj {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : UInt8}
    (h : ((pack7Nat a0 a1 a2 a3 a4 a5 a6 : Nat) : F) =
         ((pack7Nat b0 b1 b2 b3 b4 b5 b6 : Nat) : F)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  have hnat : pack7Nat a0 a1 a2 a3 a4 a5 a6 = pack7Nat b0 b1 b2 b3 b4 b5 b6 := by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (pack7Nat_lt _ _ _ _ _ _ _),
         ZMod.val_natCast_of_lt (pack7Nat_lt _ _ _ _ _ _ _)] at hv
  unfold pack7Nat at hnat
  have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt
  have ha3 := a3.toNat_lt; have ha4 := a4.toNat_lt; have ha5 := a5.toNat_lt
  have ha6 := a6.toNat_lt
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
  have hb3 := b3.toNat_lt; have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt
  have hb6 := b6.toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
         UInt8.toNat_inj.mp (by omega)⟩

/-- `k`-th 7-byte tail limb (`k = 0..8`, covering bytes `1 + 7*k .. 7 + 7*k`). -/
def limb64 (a : Address64) (k : Fin 9) : F :=
  ((pack7Nat
    (a[1 + 7 * k.val]'(by omega)) (a[2 + 7 * k.val]'(by omega)) (a[3 + 7 * k.val]'(by omega))
    (a[4 + 7 * k.val]'(by omega)) (a[5 + 7 * k.val]'(by omega)) (a[6 + 7 * k.val]'(by omega))
    (a[7 + 7 * k.val]'(by omega)) : Nat) : F)

theorem eq_of_byte0_and_limbs {a b : Address64}
    (h0 : (a[0].toNat : F) = (b[0].toNat : F))
    (h1 : limb64 a 0 = limb64 b 0) (h2 : limb64 a 1 = limb64 b 1)
    (h3 : limb64 a 2 = limb64 b 2) (h4 : limb64 a 3 = limb64 b 3)
    (h5 : limb64 a 4 = limb64 b 4) (h6 : limb64 a 5 = limb64 b 5)
    (h7 : limb64 a 6 = limb64 b 6) (h8 : limb64 a 7 = limb64 b 7)
    (h9 : limb64 a 8 = limb64 b 8) : a = b := by
  have hb0 : a[0] = b[0] :=
    UInt8.toNat_inj.mp (IxVM_A.natCast_inj (by have := a[0].toNat_lt; omega)
      (by have := b[0].toNat_lt; omega) h0)
  unfold limb64 at h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := pack7Nat_inj h1
  obtain ⟨e8, e9, e10, e11, e12, e13, e14⟩ := pack7Nat_inj h2
  obtain ⟨e15, e16, e17, e18, e19, e20, e21⟩ := pack7Nat_inj h3
  obtain ⟨e22, e23, e24, e25, e26, e27, e28⟩ := pack7Nat_inj h4
  obtain ⟨e29, e30, e31, e32, e33, e34, e35⟩ := pack7Nat_inj h5
  obtain ⟨e36, e37, e38, e39, e40, e41, e42⟩ := pack7Nat_inj h6
  obtain ⟨e43, e44, e45, e46, e47, e48, e49⟩ := pack7Nat_inj h7
  obtain ⟨e50, e51, e52, e53, e54, e55, e56⟩ := pack7Nat_inj h8
  obtain ⟨e57, e58, e59, e60, e61, e62, e63⟩ := pack7Nat_inj h9
  apply Vector.ext
  intro i hi
  interval_cases i <;> assumption

/-! ## `Bytes::pack7`, `Bytes::address_eq_tail`, and `Bytes::address_eq` on `IxVM_A.source.world` -/

/-- Expression evaluation helper for `IxVM_A.source.world`: evaluates `e` under `locals`
to field element `u` without allocating. -/
def Computes64 (h : Heap F) (locals : List (String × SourceValue F)) (e : Generic.Expr F)
    (u : F) : Prop :=
  ∀ (r : SourceValue F) (h' : Heap F) (cs : List (Call F)),
    ObsExpr W [] locals e h r h' cs → r = .field u ∧ h' = h

theorem find_here64 {α : Type} {n : String} {v : α} {rest : List (String × α)} :
    ((n, v) :: rest).find? (·.1 == n) = some (n, v) := by
  simp

theorem find_skip64 {α : Type} {m n : String} {v : α} {rest : List (String × α)}
    (hne : (m == n) = false) (h : rest.find? (·.1 == n) = some (n, v)) :
    ∀ w, ((m, w) :: rest).find? (·.1 == n) = some (n, v) := by
  intro w; simp [List.find?, hne, h]

theorem c64_lit {h : Heap F} {locals : List (String × SourceValue F)} (c : F) :
    Computes64 h locals (.literal c) c := by
  intro r h' cs d
  obtain ⟨hr, hh, -⟩ := d.literal_inv
  exact ⟨hr, hh⟩

theorem c64_var {h : Heap F} {locals : List (String × SourceValue F)}
    {n : String} {u : F} (hn : locals.find? (·.1 == n) = some (n, .field u)) :
    Computes64 h locals (.var n) u := by
  intro r h' cs d
  obtain ⟨l, hh, -⟩ := d.var_inv
  exact ⟨((Prod.mk.inj (Option.some.inj (hn.symm.trans l))).2).symm, hh⟩

theorem c64_add {h : Heap F} {locals : List (String × SourceValue F)}
    {e1 e2 : Generic.Expr F} {a b : F}
    (ha : Computes64 h locals e1 a) (hb : Computes64 h locals e2 b) :
    Computes64 h locals (.binary .add e1 e2) (a + b) := by
  intro r h' cs d
  obtain ⟨x, y, m, c1, c2, d1, d2, op, -⟩ := d.binary_inv
  obtain ⟨rfl, rfl⟩ := ha _ _ _ d1
  obtain ⟨rfl, hh⟩ := hb _ _ _ d2
  simp only [evalBinOp, Except.ok.injEq] at op
  exact ⟨op.symm, hh⟩

theorem c64_sub {h : Heap F} {locals : List (String × SourceValue F)}
    {e1 e2 : Generic.Expr F} {a b : F}
    (ha : Computes64 h locals e1 a) (hb : Computes64 h locals e2 b) :
    Computes64 h locals (.binary .sub e1 e2) (a - b) := by
  intro r h' cs d
  obtain ⟨x, y, m, c1, c2, d1, d2, op, -⟩ := d.binary_inv
  obtain ⟨rfl, rfl⟩ := ha _ _ _ d1
  obtain ⟨rfl, hh⟩ := hb _ _ _ d2
  simp only [evalBinOp, Except.ok.injEq] at op
  exact ⟨op.symm, hh⟩

theorem c64_mul {h : Heap F} {locals : List (String × SourceValue F)}
    {e1 e2 : Generic.Expr F} {a b : F}
    (ha : Computes64 h locals e1 a) (hb : Computes64 h locals e2 b) :
    Computes64 h locals (.binary .mul e1 e2) (a * b) := by
  intro r h' cs d
  obtain ⟨x, y, m, c1, c2, d1, d2, op, -⟩ := d.binary_inv
  obtain ⟨rfl, rfl⟩ := ha _ _ _ d1
  obtain ⟨rfl, hh⟩ := hb _ _ _ d2
  simp only [evalBinOp, Except.ok.injEq] at op
  exact ⟨op.symm, hh⟩

theorem c64_let {h : Heap F} {locals : List (String × SourceValue F)}
    {name : String} {val rest : Generic.Expr F} {u w : F}
    (hv : Computes64 h locals val u)
    (hrest : Computes64 h ((name, .field u) :: locals) rest w) :
    Computes64 h locals (.letValue (.bind name) val rest) w := by
  intro r h' cs d
  obtain ⟨input, m, bs, _, _, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨rfl, rfl⟩ := hv _ _ _ dv
  have hbs := matchPattern_bind_inv mt
  subst hbs
  exact hrest _ _ _ db

theorem c64_toField {h : Heap F} {locals : List (String × SourceValue F)}
    {e : Generic.Expr F} {u : F} (he : Computes64 h locals e u) :
    Computes64 h locals (.call "UInt8::to_field" (some []) [e]) u := by
  intro r h' cs d
  obtain ⟨vs, m, c1, c2, a, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨v, vs2, m2, c3, c4, rfl, dv, a2, -⟩ := a.cons_inv
  obtain ⟨rfl, rfl⟩ := he _ _ _ dv
  obtain ⟨rfl, rfl, -⟩ := a2.nil_inv
  obtain ⟨hr, hh, -⟩ := Obs.«UInt8::to_field».obs ev
  exact ⟨hr, hh⟩

theorem c64_idx {h : Heap F} {locals : List (String × SourceValue F)}
    {n : String} {a : Address64} (i : Nat) (hi : i < 64)
    (hn : locals.find? (·.1 == n) = some (n, .tuple (addrCell64 a))) :
    Computes64 h locals (.index (.var n) i) (a[i].toNat : F) := by
  intro r h' cs d
  obtain ⟨inp, dv, hpr⟩ := d.index_inv
  obtain ⟨l, hh, -⟩ := dv.var_inv
  have hin : inp = .tuple (addrCell64 a) :=
    ((Prod.mk.inj (Option.some.inj (hn.symm.trans l))).2).symm
  subst hin
  rw [projectValue_addrCell64 a i hi] at hpr
  exact ⟨(Except.ok.inj hpr).symm, hh⟩

theorem c64_let_load {h : Heap F} {locals : List (String × SourceValue F)}
    {pVar outVar : String} {ptr : SourceValue F} {a : Address64}
    {rest : Generic.Expr F} {w : F}
    (hp : locals.find? (·.1 == pVar) = some (pVar, ptr))
    (hld : ∀ v, loadValue h ptr = .ok v → v = .tuple (addrCell64 a))
    (hrest : Computes64 h ((outVar, .tuple (addrCell64 a)) :: locals) rest w) :
    Computes64 h locals (.letValue (.bind outVar) (.load (.var pVar)) rest) w := by
  intro r h' cs d
  obtain ⟨input, m, bs, c1, c2, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨pv, dpv, ld⟩ := dv.load_inv
  obtain ⟨l, hm, -⟩ := dpv.var_inv
  have hpv : pv = ptr := ((Prod.mk.inj (Option.some.inj (hp.symm.trans l))).2).symm
  subst hpv hm
  have hin : input = .tuple (addrCell64 a) := hld input ld
  subst hin
  have hbs := matchPattern_bind_inv mt
  subst hbs
  exact hrest _ _ _ db

theorem c64_match0 {h : Heap F} {locals : List (String × SourceValue F)}
    {s b0 b1 : Generic.Expr F} {c w0 w1 : F} {dec : Decidable (c = 0)}
    (hs : Computes64 h locals s c)
    (h0 : c = 0 → Computes64 h locals b0 w0)
    (h1 : c ≠ 0 → Computes64 h locals b1 w1) :
    Computes64 h locals
      (.matchValue s [(Generic.Pattern.literal 0, b0), (Generic.Pattern.wildcard, b1)])
      (@ite _ (c = 0) dec w0 w1) := by
  intro r h' cs d
  obtain ⟨v, m, bs, body, c1, c2, dv, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨rfl, rfl⟩ := hs _ _ _ dv
  rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, sel2⟩
  · simp only [matchPattern_literal] at mt
    split at mt
    · rename_i heq
      cases mt
      have hc : c = 0 := heq.symm
      subst hc
      have res := h0 rfl _ _ _ db
      simpa [ite_true] using res
    · cases mt
  · simp only [matchPattern_literal] at nm
    split at nm
    · cases nm
    · rename_i hne
      have hc : c ≠ 0 := fun e => hne e.symm
      rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
      · simp only [matchPattern_wildcard, Except.ok.injEq, Option.some.injEq] at mt2
        subst mt2
        have res := h1 hc _ _ _ db
        simpa [hc] using res
      · simp [matchPattern_wildcard] at nm2

/-- **`Bytes::pack7`** computes `pack7Nat` of its seven byte arguments without allocating. -/
theorem pack7_spec {b0 b1 b2 b3 b4 b5 b6 : UInt8} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Bytes::pack7"
      [.field (b0.toNat : F), .field (b1.toNat : F), .field (b2.toNat : F),
       .field (b3.toNat : F), .field (b4.toNat : F), .field (b5.toNat : F),
       .field (b6.toNat : F)] h r h' cs) :
    r = .field ((pack7Nat b0 b1 b2 b3 b4 b5 b6 : Nat) : F) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.pack7.lookup
    (by simp [IxVM_A.Bytes.pack7, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.pack7, List.map, List.zip, List.zipWith] at d0
  have hc : Computes64 h
      [("b0", .field (b0.toNat : F)), ("b1", .field (b1.toNat : F)),
       ("b2", .field (b2.toNat : F)), ("b3", .field (b3.toNat : F)),
       ("b4", .field (b4.toNat : F)), ("b5", .field (b5.toNat : F)),
       ("b6", .field (b6.toNat : F))]
      IxVM_A.Bytes.pack7.body
      ((((((((b6.toNat : F) * 256) + (b5.toNat : F)) * 256 + (b4.toNat : F)) * 256 +
         (b3.toNat : F)) * 256 + (b2.toNat : F)) * 256 + (b1.toNat : F)) * 256 + (b0.toNat : F)) := by
    simp only [IxVM_A.Bytes.pack7]
    exact c64_add
      (c64_mul
        (c64_add
          (c64_mul
            (c64_add
              (c64_mul
                (c64_add
                  (c64_mul
                    (c64_add
                      (c64_mul
                        (c64_add
                          (c64_mul (c64_toField (c64_var (by simp))) (c64_lit 256))
                          (c64_toField (c64_var (by simp))))
                        (c64_lit 256))
                      (c64_toField (c64_var (by simp))))
                    (c64_lit 256))
                  (c64_toField (c64_var (by simp))))
                (c64_lit 256))
              (c64_toField (c64_var (by simp))))
            (c64_lit 256))
          (c64_toField (c64_var (by simp))))
        (c64_lit 256))
      (c64_toField (c64_var (by simp)))
  obtain ⟨hr, hh⟩ := hc _ _ _ d0
  refine ⟨hr.trans ?_, hh⟩
  congr 1
  unfold pack7Nat
  push_cast
  ring

private theorem c64_pack7_call {h : Heap F} {locals : List (String × SourceValue F)}
    {n : String} {a : Address64} (k : Fin 9)
    (hn : locals.find? (·.1 == n) = some (n, .tuple (addrCell64 a))) :
    Computes64 h locals
      (.call "Bytes::pack7" (some [])
        [.index (.var n) (1 + 7 * k.val), .index (.var n) (2 + 7 * k.val),
         .index (.var n) (3 + 7 * k.val), .index (.var n) (4 + 7 * k.val),
         .index (.var n) (5 + 7 * k.val), .index (.var n) (6 + 7 * k.val),
         .index (.var n) (7 + 7 * k.val)])
      (limb64 a k) := by
  intro r h' cs d
  obtain ⟨vs, m, _, _, args, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨v0, vs0, m0, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, m1, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, vs2, m2, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, vs3, m3, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨v4, vs4, m4, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨v5, vs5, m5, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨v6, vs6, m6, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨rfl, rfl, -⟩ := a7.nil_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (1 + 7 * k.val) (by omega) hn _ _ _ d0
  obtain ⟨rfl, rfl⟩ := c64_idx (2 + 7 * k.val) (by omega) hn _ _ _ d1
  obtain ⟨rfl, rfl⟩ := c64_idx (3 + 7 * k.val) (by omega) hn _ _ _ d2
  obtain ⟨rfl, rfl⟩ := c64_idx (4 + 7 * k.val) (by omega) hn _ _ _ d3
  obtain ⟨rfl, rfl⟩ := c64_idx (5 + 7 * k.val) (by omega) hn _ _ _ d4
  obtain ⟨rfl, rfl⟩ := c64_idx (6 + 7 * k.val) (by omega) hn _ _ _ d5
  obtain ⟨rfl, rfl⟩ := c64_idx (7 + 7 * k.val) (by omega) hn _ _ _ d6
  unfold limb64
  exact pack7_spec ev

/-- Model of `Bytes::address_eq_tail` on two 64-byte addresses. -/
def addressEqTail64 (a b : Address64) : F :=
  if limb64 a 0 - limb64 b 0 = 0 then
    if limb64 a 1 - limb64 b 1 = 0 then
      if limb64 a 2 - limb64 b 2 = 0 then
        if limb64 a 3 - limb64 b 3 = 0 then
          if limb64 a 4 - limb64 b 4 = 0 then
            if limb64 a 5 - limb64 b 5 = 0 then
              if limb64 a 6 - limb64 b 6 = 0 then
                if limb64 a 7 - limb64 b 7 = 0 then
                  if limb64 a 8 - limb64 b 8 = 0 then 1 else 0
                else 0
              else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  else 0

theorem address_eq_tail64_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (hx : ∀ v, loadValue h x = .ok v → v = .tuple (addrCell64 a))
    (hy : ∀ v, loadValue h y = .ok v → v = .tuple (addrCell64 b))
    (ev : ObsFn W "Bytes::address_eq_tail" [x, y] h r h' cs) :
    r = .field (addressEqTail64 a b) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq_tail.lookup
    (by simp [IxVM_A.Bytes.address_eq_tail, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq_tail, List.map, List.zip, List.zipWith] at d0
  have hc : Computes64 h [("a", x), ("b", y)] IxVM_A.Bytes.address_eq_tail.body
      (addressEqTail64 a b) := by
    unfold addressEqTail64
    simp only [IxVM_A.Bytes.address_eq_tail]
    refine c64_let_load (by simp) hx ?_
    refine c64_let_load (by simp) hy ?_
    refine c64_match0 (c64_sub (c64_pack7_call 0 (by simp)) (c64_pack7_call 0 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 1 (by simp)) (c64_pack7_call 1 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 2 (by simp)) (c64_pack7_call 2 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 3 (by simp)) (c64_pack7_call 3 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 4 (by simp)) (c64_pack7_call 4 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 5 (by simp)) (c64_pack7_call 5 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 6 (by simp)) (c64_pack7_call 6 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    refine c64_match0 (c64_sub (c64_pack7_call 7 (by simp)) (c64_pack7_call 7 (by simp)))
      (fun _ => ?_) (fun _ => c64_lit 0)
    exact c64_match0 (c64_sub (c64_pack7_call 8 (by simp)) (c64_pack7_call 8 (by simp)))
      (fun _ => c64_lit 1) (fun _ => c64_lit 0)
  exact hc _ _ _ d0

/-- **`Bytes::address_eq_ne`** on two represented 64-byte addresses returns `1` iff `a = b`,
else `0`, without allocating. -/
theorem address_eq64_ne_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (ev : ObsFn W "Bytes::address_eq_ne" [x, y] h r h' cs)
    (ha : RepAddress64Ref addrTy64 h a x) (hb : RepAddress64Ref addrTy64 h b y) :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have hxl := load_addr64 ha
  have hyl := load_addr64 hb
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq_ne.lookup
    (by simp [IxVM_A.Bytes.address_eq_ne, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq_ne, List.map, List.zip, List.zipWith] at d0
  have hc : Computes64 h [("a", x), ("b", y)] IxVM_A.Bytes.address_eq_ne.body
      (if (a[0].toNat : F) - (b[0].toNat : F) = 0 then addressEqTail64 a b else 0) := by
    simp only [IxVM_A.Bytes.address_eq_ne]
    refine c64_let_load (by simp) hxl ?_
    refine c64_let_load (by simp) hyl ?_
    refine c64_match0
      (c64_sub (c64_toField (c64_idx 0 (by decide) (by simp)))
               (c64_toField (c64_idx 0 (by decide) (by simp))))
      (fun _ => ?_) (fun _ => c64_lit 0)
    intro r' h'' cs' dcall
    obtain ⟨vs, m, _, _, args, evtail, -⟩ := dcall.call_inv
    rw [instanceName_plain_some] at evtail
    obtain ⟨v0, vs0, m0, _, _, rfl, d1, a1, -⟩ := args.cons_inv
    obtain ⟨v1, vs1, m1, _, _, rfl, d2, a2, -⟩ := a1.cons_inv
    obtain ⟨rfl, rfl, -⟩ := a2.nil_inv
    obtain ⟨l1, rfl, -⟩ := d1.var_inv
    obtain ⟨l2, rfl, -⟩ := d2.var_inv
    have hv0 : v0 = x := by
      have hlook : ([("bv", Value.tuple (addrCell64 b)), ("av", Value.tuple (addrCell64 a)),
          ("a", x), ("b", y)] : List (String × SourceValue F)).find? (·.1 == "a") = some ("a", x) := by
        simp
      exact (Prod.mk.inj (Option.some.inj (l1.symm.trans hlook))).2
    have hv1 : v1 = y := by
      have hlook : ([("bv", Value.tuple (addrCell64 b)), ("av", Value.tuple (addrCell64 a)),
          ("a", x), ("b", y)] : List (String × SourceValue F)).find? (·.1 == "b") = some ("b", y) := by
        simp
      exact (Prod.mk.inj (Option.some.inj (l2.symm.trans hlook))).2
    subst hv0 hv1
    exact address_eq_tail64_spec hxl hyl evtail
  obtain ⟨hr, hh⟩ := hc _ _ _ d0
  refine ⟨hr.trans ?_, hh⟩
  congr 1
  by_cases hab : a = b
  · subst hab
    simp [addressEqTail64]
  · simp only [hab, ite_false]
    unfold addressEqTail64
    split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    · exact absurd (eq_of_byte0_and_limbs (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)
        (sub_eq_zero.mp h2) (sub_eq_zero.mp h3) (sub_eq_zero.mp h4) (sub_eq_zero.mp h5)
        (sub_eq_zero.mp h6) (sub_eq_zero.mp h7) (sub_eq_zero.mp h8) (sub_eq_zero.mp h9)) hab
    all_goals rfl

/-- **`Bytes::address_eq`** on two represented 64-byte addresses returns `1` iff `a = b`,
else `0`, without allocating (with `ptr_eq` fast path). -/
theorem address_eq64_spec {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Address64}
    (ev : ObsFn W "Bytes::address_eq" [x, y] h r h' cs)
    (ha : RepAddress64Ref addrTy64 h a x) (hb : RepAddress64Ref addrTy64 h b y) :
    r = .field (if a = b then 1 else 0) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq.lookup
    (by simp [IxVM_A.Bytes.address_eq, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq, List.map, List.zip, List.zipWith] at d0
  rcases obs_ptrEq_wrapper_inv (by decide) d0 with ⟨heq, rfl, rfl, -⟩ | ⟨_, evne, -⟩
  · have hab : a = b := repAddress64Ref_eq_of_heapValueEq ha hb heq
    subst hab
    exact ⟨by simp, rfl⟩
  · exact address_eq64_ne_spec evne ha hb

theorem eq_of_byte0_and_tail64 {a b : Address64}
    (h0 : a[0] = b[0]) (ht : addressEqTail64 a b = 1) : a = b := by
  unfold addressEqTail64 at ht
  split_ifs at ht with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact eq_of_byte0_and_limbs (by rw [h0]) (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      (sub_eq_zero.mp h3) (sub_eq_zero.mp h4) (sub_eq_zero.mp h5) (sub_eq_zero.mp h6)
      (sub_eq_zero.mp h7) (sub_eq_zero.mp h8) (sub_eq_zero.mp h9)
  all_goals exact absurd ht zero_ne_one

theorem address_eq64_loads {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Bytes::address_eq" [x, y] h r h' cs) (hz : r = .field 0) :
    ∃ vx vy, loadValue h x = .ok vx ∧ loadValue h y = .ok vy := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq.lookup
    (by simp [IxVM_A.Bytes.address_eq, ControlLower.hasControl]) ev
  simp only [IxVM_A.Bytes.address_eq, List.map, List.zip, List.zipWith] at d0
  rcases obs_ptrEq_wrapper_inv (by decide) d0 with ⟨_, hr1, -, -⟩ | ⟨_, evne, -⟩
  · exact absurd (Value.field.inj (hz.symm.trans hr1)) zero_ne_one
  · have dne := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.Bytes.address_eq_ne.lookup
      (by simp [IxVM_A.Bytes.address_eq_ne, ControlLower.hasControl]) evne
    simp only [IxVM_A.Bytes.address_eq_ne, List.map, List.zip, List.zipWith] at dne
    obtain ⟨vx, m1, bs1, _, _, dv1, mt1, db1, -⟩ := dne.letValue_inv
    obtain ⟨px, dpx, ldx⟩ := dv1.load_inv
    obtain ⟨lx, rfl, -⟩ := dpx.var_inv
    have hpx : px = x := (Prod.mk.inj (Option.some.inj lx)).2.symm
    subst px
    have hbs1 := matchPattern_bind_inv mt1
    subst hbs1
    obtain ⟨vy, m2, bs2, _, _, dv2, _, _, -⟩ := db1.letValue_inv
    obtain ⟨py, dpy, ldy⟩ := dv2.load_inv
    obtain ⟨ly, rfl, -⟩ := dpy.var_inv
    have hpy : py = y := by
      have hlook : ([("av", vx), ("a", x), ("b", y)] : List (String × SourceValue F)).find?
          (·.1 == "b") = some ("b", y) := by simp
      exact (Prod.mk.inj (Option.some.inj (ly.symm.trans hlook))).2
    subst py
    exact ⟨vx, vy, ldx, ldy⟩

/-! ## `IxonSerialize::put_bytes16` and `IxonSerialize::put_address` for 64-byte addresses -/

private abbrev byteStreamEnum64 : String := Obs.Names.«Lists::Node<Field>»

private theorem eval_cons_byte_store {h h' : Heap F} {locals : List (String × SourceValue F)}
    {bs : List UInt8} (hbs_len : bs.length = 16)
    (hbs : locals.find? (·.1 == "bs") =
      some ("bs", .tuple (bs.map fun b => .field (b.toNat : F))))
    {prevVar : String} {prevPtr : SourceValue F} {rest : List UInt8}
    (hprev : locals.find? (·.1 == prevVar) = some (prevVar, prevPtr))
    (hrep : Bytes.RepByteStream byteStreamEnum64 h rest prevPtr)
    {tyArgs : Option (List Generic.Ty)}
    (hen : instanceName [] "Lists::Node" tyArgs = byteStreamEnum64)
    {idx : Nat} (hidx : idx < 16) {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.store (.construct "Lists::Node" tyArgs "Cons"
        [.index (.var "bs") idx, .var prevVar])) h r h' cs) :
    Heap.Extends h h' ∧
    Bytes.RepByteStream byteStreamEnum64 h' ((bs[idx]'(by omega)) :: rest) r := by
  obtain ⟨v, m, dc, rfl, rfl⟩ := d.store_inv
  obtain ⟨vs, dargs, rfl⟩ := dc.construct_inv
  obtain ⟨v0, vs1, m1, _, _, rfl, d0, a1, -⟩ := dargs.cons_inv
  obtain ⟨v1, vs2, m2, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, -⟩ := a2.nil_inv
  obtain ⟨tup, dtup, hpr⟩ := d0.index_inv
  obtain ⟨ltup, rfl, -⟩ := dtup.var_inv
  have htup : tup = .tuple (bs.map fun b => .field (b.toNat : F)) :=
    (Prod.mk.inj (Option.some.inj (ltup.symm.trans hbs))).2
  subst htup
  have hget : (bs.map fun b => (Value.field (b.toNat : F) : SourceValue F))[idx]? =
      some (.field ((bs[idx]'(by omega)).toNat : F)) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    rfl
  simp only [projectValue, hget, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hpr
  subst hpr
  obtain ⟨lprev, rfl, -⟩ := d1.var_inv
  have hv1 : v1 = prevPtr :=
    (Prod.mk.inj (Option.some.inj (lprev.symm.trans hprev))).2
  subst v1
  rw [hen]
  have ext := Heap.Extends.snoc m (.construct byteStreamEnum64 "Cons"
    [.field ((bs[idx]'(by omega)).toNat : F), prevPtr])
  refine ⟨ext, ?_⟩
  rw [Value.type]
  exact .cons List.getElem?_concat_length rfl (Bytes.repByteStream_heapMono₂ _ ext hrep)

private theorem eval_let_cons_byte {h h' : Heap F} {locals : List (String × SourceValue F)}
    {bs : List UInt8} (hbs_len : bs.length = 16)
    (hbs : locals.find? (·.1 == "bs") =
      some ("bs", .tuple (bs.map fun b => .field (b.toNat : F))))
    {prevVar outVar : String} {prevPtr : SourceValue F} {rest : List UInt8}
    (hprev : locals.find? (·.1 == prevVar) = some (prevVar, prevPtr))
    (hrep : Bytes.RepByteStream byteStreamEnum64 h rest prevPtr)
    {tyArgs : Option (List Generic.Ty)}
    (hen : instanceName [] "Lists::Node" tyArgs = byteStreamEnum64)
    {idx : Nat} (hidx : idx < 16) {body : Generic.Expr F} {r : SourceValue F}
    {cs : List (Call F)} {outBytes : List UInt8}
    (d : ObsExpr W [] locals
      (.letValue (.bind outVar)
        (.store (.construct "Lists::Node" tyArgs "Cons" [.index (.var "bs") idx, .var prevVar]))
        body) h r h' cs)
    (hbody : ∀ m ptr cs', Heap.Extends h m →
      Bytes.RepByteStream byteStreamEnum64 m ((bs[idx]'(by omega)) :: rest) ptr →
      ObsExpr W [] ((outVar, ptr) :: locals) body m r h' cs' →
      Heap.Extends m h' ∧ Bytes.RepByteStream byteStreamEnum64 h' outBytes r) :
    Heap.Extends h h' ∧ Bytes.RepByteStream byteStreamEnum64 h' outBytes r := by
  obtain ⟨v, m, bnd, _, _, dv, mt, db, -⟩ := d.letValue_inv
  obtain ⟨ext1, hrep1⟩ := eval_cons_byte_store hbs_len hbs hprev hrep hen hidx dv
  have hbnd := matchPattern_bind_inv mt
  subst hbnd
  simp only [List.cons_append, List.nil_append] at db
  obtain ⟨ext2, hrep2⟩ := hbody m v _ ext1 hrep1 db
  exact ⟨ext1.trans ext2, hrep2⟩

private theorem list16_eq_getElem (bs : List UInt8) (hlen : bs.length = 16) :
    [bs[0]'(by omega), bs[1]'(by omega), bs[2]'(by omega), bs[3]'(by omega),
     bs[4]'(by omega), bs[5]'(by omega), bs[6]'(by omega), bs[7]'(by omega),
     bs[8]'(by omega), bs[9]'(by omega), bs[10]'(by omega), bs[11]'(by omega),
     bs[12]'(by omega), bs[13]'(by omega), bs[14]'(by omega), bs[15]'(by omega)] = bs := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi : i < 16 := by omega
  interval_cases i <;> rfl

/-- **`IxonSerialize::put_bytes16`** prepends a 16-byte array in front of `rest`. -/
theorem put_bytes16_spec {bs rest : List UInt8} (hbs : bs.length = 16)
    {x_rest r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hrest : Bytes.RepByteStream byteStreamEnum64 h rest x_rest)
    (ev : ObsFn W "IxonSerialize::put_bytes16"
      [.tuple (bs.map fun b => .field (b.toNat : F)), x_rest] h r h' cs) :
    Heap.Extends h h' ∧ Bytes.RepByteStream byteStreamEnum64 h' (bs ++ rest) r := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.IxonSerialize.put_bytes16.lookup
    (by simp [IxVM_A.IxonSerialize.put_bytes16, ControlLower.hasControl]) ev
  simp only [IxVM_A.IxonSerialize.put_bytes16, List.map, List.zip, List.zipWith] at d0
  have hcons : (bs ++ rest) =
      (bs[0]'(by omega)) :: (bs[1]'(by omega)) :: (bs[2]'(by omega)) :: (bs[3]'(by omega)) ::
      (bs[4]'(by omega)) :: (bs[5]'(by omega)) :: (bs[6]'(by omega)) :: (bs[7]'(by omega)) ::
      (bs[8]'(by omega)) :: (bs[9]'(by omega)) :: (bs[10]'(by omega)) :: (bs[11]'(by omega)) ::
      (bs[12]'(by omega)) :: (bs[13]'(by omega)) :: (bs[14]'(by omega)) :: (bs[15]'(by omega)) ::
      rest := by
    conv_lhs => rw [← list16_eq_getElem bs hbs]
    rfl
  rw [hcons]
  have hen : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum64 := by
    decide +kernel
  refine eval_let_cons_byte hbs (by simp) (by simp) hrest hen (by decide) d0 fun m15 p15 _ _ r15 d15 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r15 hen (by decide) d15 fun m14 p14 _ _ r14 d14 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r14 hen (by decide) d14 fun m13 p13 _ _ r13 d13 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r13 hen (by decide) d13 fun m12 p12 _ _ r12 d12 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r12 hen (by decide) d12 fun m11 p11 _ _ r11 d11 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r11 hen (by decide) d11 fun m10 p10 _ _ r10 d10 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r10 hen (by decide) d10 fun m9 p9 _ _ r9 d9 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r9 hen (by decide) d9 fun m8 p8 _ _ r8 d8 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r8 hen (by decide) d8 fun m7 p7 _ _ r7 d7 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r7 hen (by decide) d7 fun m6 p6 _ _ r6 d6 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r6 hen (by decide) d6 fun m5 p5 _ _ r5 d5 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r5 hen (by decide) d5 fun m4 p4 _ _ r4 d4 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r4 hen (by decide) d4 fun m3 p3 _ _ r3 d3 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r3 hen (by decide) d3 fun m2 p2 _ _ r2 d2 => ?_
  refine eval_let_cons_byte hbs (by simp) (by simp) r2 hen (by decide) d2 fun m1 p1 _ _ r1 d1 => ?_
  exact eval_cons_byte_store hbs (by simp) (by simp) r1 hen (by decide) d1

private theorem eval_arr16_slice {h h' : Heap F} {locals : List (String × SourceValue F)}
    {b : Address64} (harr : locals.find? (·.1 == "arr") = some ("arr", .tuple (addrCell64 b)))
    {off : Nat} (hoff : off + 16 ≤ 64) {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.array
        [.index (.var "arr") off, .index (.var "arr") (off + 1),
         .index (.var "arr") (off + 2), .index (.var "arr") (off + 3),
         .index (.var "arr") (off + 4), .index (.var "arr") (off + 5),
         .index (.var "arr") (off + 6), .index (.var "arr") (off + 7),
         .index (.var "arr") (off + 8), .index (.var "arr") (off + 9),
         .index (.var "arr") (off + 10), .index (.var "arr") (off + 11),
         .index (.var "arr") (off + 12), .index (.var "arr") (off + 13),
         .index (.var "arr") (off + 14), .index (.var "arr") (off + 15)]) h r h' cs) :
    r = .tuple (((b.toList.drop off).take 16).map fun c => .field (c.toNat : F)) ∧ h' = h := by
  obtain ⟨vs, a0, rfl⟩ := d.array_inv
  obtain ⟨v0, _, _, _, _, rfl, d0, a1, -⟩ := a0.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx off (by omega) harr _ _ _ d0
  obtain ⟨v1, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 1) (by omega) harr _ _ _ d1
  obtain ⟨v2, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 2) (by omega) harr _ _ _ d2
  obtain ⟨v3, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 3) (by omega) harr _ _ _ d3
  obtain ⟨v4, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 4) (by omega) harr _ _ _ d4
  obtain ⟨v5, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 5) (by omega) harr _ _ _ d5
  obtain ⟨v6, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 6) (by omega) harr _ _ _ d6
  obtain ⟨v7, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 7) (by omega) harr _ _ _ d7
  obtain ⟨v8, _, _, _, _, rfl, d8, a9, -⟩ := a8.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 8) (by omega) harr _ _ _ d8
  obtain ⟨v9, _, _, _, _, rfl, d9, a10, -⟩ := a9.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 9) (by omega) harr _ _ _ d9
  obtain ⟨v10, _, _, _, _, rfl, d10, a11, -⟩ := a10.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 10) (by omega) harr _ _ _ d10
  obtain ⟨v11, _, _, _, _, rfl, d11, a12, -⟩ := a11.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 11) (by omega) harr _ _ _ d11
  obtain ⟨v12, _, _, _, _, rfl, d12, a13, -⟩ := a12.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 12) (by omega) harr _ _ _ d12
  obtain ⟨v13, _, _, _, _, rfl, d13, a14, -⟩ := a13.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 13) (by omega) harr _ _ _ d13
  obtain ⟨v14, _, _, _, _, rfl, d14, a15, -⟩ := a14.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 14) (by omega) harr _ _ _ d14
  obtain ⟨v15, _, _, _, _, rfl, d15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl⟩ := c64_idx (off + 15) (by omega) harr _ _ _ d15
  obtain ⟨rfl, rfl, -⟩ := a16.nil_inv
  refine ⟨congrArg Value.tuple ?_, rfl⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < 16 := by simpa using h1
    rw [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList]
    interval_cases i <;> rfl

private theorem eval_call_put_bytes16 {h h' : Heap F} {locals : List (String × SourceValue F)}
    {b : Address64} (harr : locals.find? (·.1 == "arr") = some ("arr", .tuple (addrCell64 b)))
    {restVar : String} {restPtr : SourceValue F} {rest : List UInt8}
    (hrestV : locals.find? (·.1 == restVar) = some (restVar, restPtr))
    (hrest : Bytes.RepByteStream byteStreamEnum64 h rest restPtr)
    {off : Nat} (hoff : off + 16 ≤ 64) {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.call "IxonSerialize::put_bytes16" (some [])
        [.array
          [.index (.var "arr") off, .index (.var "arr") (off + 1),
           .index (.var "arr") (off + 2), .index (.var "arr") (off + 3),
           .index (.var "arr") (off + 4), .index (.var "arr") (off + 5),
           .index (.var "arr") (off + 6), .index (.var "arr") (off + 7),
           .index (.var "arr") (off + 8), .index (.var "arr") (off + 9),
           .index (.var "arr") (off + 10), .index (.var "arr") (off + 11),
           .index (.var "arr") (off + 12), .index (.var "arr") (off + 13),
           .index (.var "arr") (off + 14), .index (.var "arr") (off + 15)],
         .var restVar]) h r h' cs) :
    Heap.Extends h h' ∧
    Bytes.RepByteStream byteStreamEnum64 h' (((b.toList.drop off).take 16) ++ rest) r := by
  obtain ⟨vs, m, _, _, args, ev, -⟩ := d.call_inv
  rw [instanceName_plain_some] at ev
  obtain ⟨v0, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := eval_arr16_slice harr hoff d0
  obtain ⟨v1, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨l1, rfl, -⟩ := d1.var_inv
  have hv1 : v1 = restPtr := (Prod.mk.inj (Option.some.inj (l1.symm.trans hrestV))).2
  subst hv1
  obtain ⟨rfl, rfl, -⟩ := a2.nil_inv
  have hlen : ((b.toList.drop off).take 16).length = 16 := by simp; omega
  exact put_bytes16_spec hlen hrest ev

/-- **`IxonSerialize::put_address`** prepends all 64 bytes of a represented `Address64`
before `rest`, extending the heap. -/
theorem put_address64_spec {b : Address64} {rest : List UInt8}
    {x_a x_rest r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAddress64Ref addrTy64 h b x_a)
    (hrest : Bytes.RepByteStream byteStreamEnum64 h rest x_rest)
    (ev : ObsFn W "IxonSerialize::put_address" [x_a, x_rest] h r h' cs) :
    Heap.Extends h h' ∧ Bytes.RepByteStream byteStreamEnum64 h' (b.toList ++ rest) r := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.IxonSerialize.put_address.lookup
    (by simp [IxVM_A.IxonSerialize.put_address, ControlLower.hasControl]) ev
  simp only [IxVM_A.IxonSerialize.put_address, List.map, List.zip, List.zipWith] at d0
  obtain ⟨arrv, m0, b0, _, _, darr, mt0, db0, -⟩ := d0.letValue_inv
  obtain ⟨pa, dpa, lpa⟩ := darr.load_inv
  obtain ⟨la, rfl, -⟩ := dpa.var_inv
  have hpa : pa = x_a := (Prod.mk.inj (Option.some.inj la)).2.symm
  subst pa
  have harrv := load_addr64 ha _ lpa
  subst harrv
  have hb0 := matchPattern_bind_inv mt0
  subst hb0
  simp only [List.cons_append, List.nil_append] at db0
  obtain ⟨s3, m3, b3, _, _, ds3, mt3, db3, -⟩ := db0.letValue_inv
  obtain ⟨ext3, r3⟩ := eval_call_put_bytes16 (b := b) (off := 48) (by simp) (by simp) hrest (by decide) ds3
  have hb3 := matchPattern_bind_inv mt3
  subst hb3
  simp only [List.cons_append, List.nil_append] at db3
  obtain ⟨s2, m2, b2, _, _, ds2, mt2, db2, -⟩ := db3.letValue_inv
  obtain ⟨ext2, r2⟩ := eval_call_put_bytes16 (b := b) (off := 32) (by simp) (by simp) r3 (by decide) ds2
  have hb2 := matchPattern_bind_inv mt2
  subst hb2
  simp only [List.cons_append, List.nil_append] at db2
  obtain ⟨s1, m1, b1, _, _, ds1, mt1, db1, -⟩ := db2.letValue_inv
  obtain ⟨ext1, r1⟩ := eval_call_put_bytes16 (b := b) (off := 16) (by simp) (by simp) r2 (by decide) ds1
  have hb1 := matchPattern_bind_inv mt1
  subst hb1
  simp only [List.cons_append, List.nil_append] at db1
  obtain ⟨ext0, r0⟩ := eval_call_put_bytes16 (b := b) (off := 0) (by simp) (by simp) r1 (by decide) db1
  refine ⟨((ext3.trans ext2).trans ext1).trans ext0, ?_⟩
  have hsplit : b.toList =
      (b.toList.drop 0).take 16 ++ (b.toList.drop 16).take 16 ++
      (b.toList.drop 32).take 16 ++ (b.toList.drop 48).take 16 := by
    have h64 : b.toList.length = 64 := by simp
    have h1 := List.take_add (l := b.toList) (i := 16) (j := 16)
    have h2 := List.take_add (l := b.toList) (i := 32) (j := 16)
    have h3 := List.take_add (l := b.toList) (i := 48) (j := 16)
    have h4 : b.toList.take 64 = b.toList := List.take_of_length_le (by omega)
    rw [show (48 : Nat) + 16 = 64 by rfl, h4] at h3
    rw [show (32 : Nat) + 16 = 48 by rfl] at h2
    rw [show (16 : Nat) + 16 = 32 by rfl] at h1
    simp only [List.drop_zero, ← h3, ← h2, ← h1]
  rw [hsplit]
  simpa only [List.append_assoc] using r0

end IxVM.Refinement.Lib
