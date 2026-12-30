import IxCCAiur.Compression.Refine.Pcs.FriExt
import Ix.Cert.MultiStarkSource.Obs.MPcs1
import Ix.Cert.MultiStarkSource.Obs.MPcs2
import Ix.Cert.MultiStarkSource.Obs.MPcs3

/-! # Bits, the binary fold and the roll-in of `Pcs` against the mirror (`Refine.Pcs`)

A query index is a list of bits, least significant first (`Lists::List<Field>`, the mirror's
`BitList`, `RepBitList`). The deployed bits are field elements; the mirror's are canonical
naturals, so a bit is set exactly when it is not zero on both sides (`natCast_eq_zero_iff`).

* `bits_to_num_refines`: `Pcs::bits_to_num` is the cast of `bitsToNum`;
* `glist_rev_refines`: `Pcs::glist_rev` is `bitListRevOnto`;
* `exp_by_bits_refines`: `Pcs::exp_by_bits` is `glExpByBits` (`cast_glExpByBits_F`);
* `fri_fold2_refines`: `Pcs::fri_fold2` is the mirror's `friFold2`. The deployed contract
  (`FriFold.fri_fold2_spec`) is CertiFRI's `foldRow` at the point `x` the bits select, and the
  mirror's butterfly is `foldRow` at the same point (`friFold2_toF3`, through
  `WireBridge.toF3_friFold2Step`), for heights `k + 1 ≤ 32`;
* `rollin_refines`: `Pcs::rollin` is `rollinArity` at arity `1` (`β ^ 2 = β · β`). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Cryptix.CertiFRI.P3 (Fp3Model)
open MultiStarkSource.Aggregate.Field (egV)
open MultiStarkSource.Aggregate.FriFold (FList expBits tg fieldNode)
open WireBridge (toF3)

/-! ## Lists in the heap -/

/-- A represented list whose pointer loads to `v`: `v` is its first node. -/
theorem repList_load {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p v : SourceValue F}
    (hs : Aiur.Library.List.RepList e R h xs p) (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct e "Nil" []) ∨
      (∃ x xs' hv q, xs = x :: xs' ∧ v = .construct e "Cons" [hv, q] ∧ R h x hv ∧
        Aiur.Library.List.RepList e R h xs' q) := by
  cases hs with
  | nil cell =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hr rest =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hr, rest⟩

theorem construct_args {e e' c c' : String} {xs ys : List (SourceValue F)}
    (he : (Value.construct e c xs : SourceValue F) = .construct e' c' ys) : xs = ys :=
  (Value.construct.inj he).2.2

theorem nil_ne_cons {e e' : String} {xs ys : List (SourceValue F)} :
    (Value.construct e "Nil" xs : SourceValue F) ≠ .construct e' "Cons" ys :=
  fun he => absurd (Value.construct.inj he).2.1 (by decide)

/-- The canonical naturals of a list as field elements. -/
def natsF (l : List Nat) : List F := l.map (Nat.cast : Nat → F)

/-- The bits of a bit list as field elements. -/
abbrev bitsF (bs : BitList) : List F := natsF (bitsL bs)

/-- The entries of a represented list of naturals are canonical. -/
theorem canon_of_repList {e : String} {h : Heap F} :
    ∀ {xs : List Nat} {v : SourceValue F},
      Aiur.Library.List.RepList e RepNat h xs v → ∀ b ∈ xs, Canon b
  | _, _, .nil _ => by simp
  | _, _, .cons _ ⟨_, hc⟩ rest => by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hc
    · exact canon_of_repList rest b hb

theorem canon_of_repBits {h : Heap F} {bs : BitList} {v : SourceValue F}
    (r : RepBitList h bs v) : ∀ b ∈ bitsL bs, Canon b :=
  canon_of_repList r

/-- A represented list of naturals is a list of their casts (`FriFold.FList`). -/
theorem fList_of_repList {h : Heap F} :
    ∀ {xs : List Nat} {v : SourceValue F},
      Aiur.Library.List.RepList fieldNode RepNat h xs v → FList h (natsF xs) v
  | _, _, .nil cell => .nil cell
  | _, _, .cons cell ⟨hv, _⟩ rest => by
    subst hv
    exact .cons cell (fList_of_repList rest)

theorem fList_of_bits {h : Heap F} {bs : BitList} {v : SourceValue F} (r : RepBitList h bs v) :
    FList h (bitsF bs) v :=
  fList_of_repList r

/-- A list of field elements, read back as canonical naturals. -/
theorem rep_of_fList {h : Heap F} :
    ∀ {ys : List F} {v : SourceValue F}, FList h ys v →
      Aiur.Library.List.RepList fieldNode RepNat h (ys.map ZMod.val) v
  | _, _, .nil cell => .nil cell
  | _, _, .cons cell rest => .cons cell ⟨(natV_val _).symm, canon_val _⟩ (rep_of_fList rest)

theorem map_val_natsF : ∀ l : List Nat, (∀ b ∈ l, Canon b) → (natsF l).map ZMod.val = l
  | [], _ => rfl
  | b :: l, hc => by
    show ZMod.val (b : F) :: (natsF l).map ZMod.val = b :: l
    rw [map_val_natsF l fun x hx => hc x (List.mem_cons_of_mem _ hx), ZMod.val_natCast,
      Nat.mod_eq_of_lt (hc b List.mem_cons_self)]

theorem bitsL_revOnto : ∀ xs acc : BitList,
    bitsL (bitListRevOnto xs acc) = (bitsL xs).reverse ++ bitsL acc
  | .nil, acc => by simp [bitListRevOnto, bitsL]
  | .cons b xs, acc => by
    rw [bitListRevOnto, bitsL_revOnto xs (.cons b acc)]
    simp [bitsL]

theorem cast_eq_zero_iff {b : Nat} (hb : Canon b) : ((b : F) = 0) ↔ b = 0 := by
  constructor
  · intro h
    exact natCast_inj hb ((canon_iff 0).2 (by decide)) (by simpa using h)
  · rintro rfl; simp

/-! ## Bits as numbers -/

/-- **`Pcs::bits_to_num(bits)`** is the cast of the mirror's `bitsToNum`, and leaves the heap. -/
theorem bits_to_num_obs : ∀ (bs : BitList) {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepBitList h bs p → ObsFn W "Pcs::bits_to_num" [p] h r h' cs →
    h' = h ∧ r = .field ((bitsToNum bs : Nat) : F)
  | bs, p, r, h, h', cs, hb, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bits_to_num».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xb, xr, ym, yr, cs1, ld, ev1, hop1, hop2, -⟩
    · rcases repList_load hb ld with ⟨hbs, -⟩ | ⟨x, xs', hv, q, hbs, he, -, -⟩
      · cases bs with
        | nil => subst hr hh; exact ⟨rfl, by simp [bitsToNum]⟩
        | cons b rest => simp [bitsL] at hbs
      · exact absurd he nil_ne_cons
    · rcases repList_load hb ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hbs, he, hx, hq⟩
      · exact absurd he.symm nil_ne_cons
      · have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        cases bs with
        | nil => simp [bitsL] at hbs
        | cons b rest =>
          simp only [bitsL, List.cons.injEq] at hbs
          obtain ⟨rfl, rfl⟩ := hbs
          obtain ⟨rfl, rfl⟩ := bits_to_num_obs rest hq ev1
          obtain ⟨rfl, -⟩ := hx
          have e1 : ym = .field (2 * ((bitsToNum rest : Nat) : F)) := (Except.ok.inj hop1).symm
          subst e1
          have e2 : r = .field ((b : F) + 2 * ((bitsToNum rest : Nat) : F)) :=
            (Except.ok.inj hop2).symm
          subst e2
          refine ⟨rfl, ?_⟩
          simp only [bitsToNum]
          congr 1
          push_cast
          ring

theorem bits_to_num_refines {bs : BitList} {p r : SourceValue F} {h h' : Heap F}
    (hb : RepBitList h bs p) (ev : EvalFn W "Pcs::bits_to_num" [p] h r h') :
    h' = h ∧ r = .field ((bitsToNum bs : Nat) : F) :=
  let ⟨_, ob⟩ := ev.observe
  bits_to_num_obs bs hb ob

/-! ## Reversal and exponentiation -/

/-- **`Pcs::glist_rev(l, acc)`** is the mirror's `bitListRevOnto`. -/
theorem glist_rev_refines {xs acc : BitList} {lp ap r : SourceValue F} {h h' : Heap F}
    (hx : RepBitList h xs lp) (ha : RepBitList h acc ap)
    (ev : EvalFn W "Pcs::glist_rev" [lp, ap] h r h') :
    Heap.Extends h h' ∧ RepBitList h' (bitListRevOnto xs acc) r := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨ext, hf⟩ := MultiStarkSource.Aggregate.FriFold.glist_rev_obs _ (fList_of_bits hx)
    (fList_of_bits ha) ob
  refine ⟨ext, ?_⟩
  have hr := rep_of_fList hf
  rw [List.map_append, List.map_reverse, map_val_natsF _ (canon_of_repBits hx),
    map_val_natsF _ (canon_of_repBits ha), ← bitsL_revOnto] at hr
  exact hr

/-- The mirror's square-and-multiply, cast to the field, is the contract's `expBits`. -/
theorem cast_glExpByBits_F : ∀ (bs : BitList) (base : Nat), (∀ b ∈ bitsL bs, Canon b) →
    ((glExpByBits base bs : Nat) : F) = expBits (base : F) (bitsF bs)
  | .nil, base, _ => by simp [glExpByBits, expBits, bitsL, natsF]
  | .cons b rest, base, hc => by
    have hb : Canon b := hc b (by simp [bitsL])
    have ih := cast_glExpByBits_F rest (glMul base base)
      (fun x hx => hc x (by simp [bitsL, hx]))
    have hmul : ((glMul base base : Nat) : F) = (base : F) * (base : F) :=
      WireBridge.cast_glMul base base
    rw [hmul] at ih
    show ((glCondMul b base (glExpByBits (glMul base base) rest) : Nat) : F) =
      expBits (base : F) ((b : F) :: bitsF rest)
    unfold glCondMul
    by_cases h0 : b = 0
    · subst h0
      simp [expBits, ih]
    · have hbf : (b == 0) = false := beq_false_of_ne h0
      have hF : ¬ ((b : F) = 0) := fun e => h0 ((cast_eq_zero_iff hb).1 e)
      simp only [expBits, hbf, Bool.false_eq_true, ↓reduceIte, hF]
      rw [← ih]
      exact WireBridge.cast_glMul base _

/-- **`Pcs::exp_by_bits(base, bits)`** is the mirror's `glExpByBits`. -/
theorem exp_by_bits_refines {base : Nat} {bs : BitList} {bp r : SourceValue F} {h h' : Heap F}
    (hb : RepBitList h bs bp) (ev : EvalFn W "Pcs::exp_by_bits" [natV base, bp] h r h') :
    h' = h ∧ RepNat h' (glExpByBits base bs) r := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.FriFold.exp_by_bits_obs (bitsF bs)
    (base := (base : F)) (fList_of_bits hb) ob
  refine ⟨rfl, ?_, (canon_iff _).2 (WireBridge.glExpByBits_lt _ _)⟩
  show _ = Value.field ((glExpByBits base bs : Nat) : F)
  rw [cast_glExpByBits_F bs base (canon_of_repBits hb)]

/-! ## The binary fold -/

theorem tg_eq (k : Nat) (hk : k ≤ 32) : (((glTwoAdicGen k : Nat)) : F) = tg k :=
  WireBridge.cast_glTwoAdicGen_genZ k hk

/-- **The mirror's binary fold is `foldRow`** at the point the deployed contract names. -/
theorem friFold2_toF3 (bits : BitList) (lf : Nat) (hlf : lf + 1 ≤ 32)
    (hc : ∀ b ∈ bitsL bits, Canon b) (beta e0 e1 : ExtGl)
    (hx : expBits (tg (lf + 1)) (bitsF bits).reverse ≠ 0) :
    toF3 (friFold2 bits lf beta e0 e1) = Cryptix.CertiFRI.Compiled.foldRow (toF3 beta)
      (Fp3Model.embedHom (expBits (tg (lf + 1)) (bitsF bits).reverse)) (toF3 e0) (toF3 e1) := by
  have hcr : ∀ b ∈ bitsL (bitListRevOnto bits .nil), Canon b := by
    rw [bitsL_revOnto]
    intro b hb
    simp only [bitsL, List.append_nil, List.mem_reverse] at hb
    exact hc b hb
  have hs : ((glExpByBits (glTwoAdicGen (lf + 1)) (bitListRevOnto bits .nil) : Nat) : F) =
      expBits (tg (lf + 1)) (bitsF bits).reverse := by
    rw [cast_glExpByBits_F _ _ hcr, tg_eq _ hlf]
    show expBits (tg (lf + 1)) (natsF (bitsL (bitListRevOnto bits .nil))) =
      expBits (tg (lf + 1)) (natsF (bitsL bits)).reverse
    rw [bitsL_revOnto]
    simp [natsF, bitsL]
  show toF3 (friFold2Step (glInv (glAdd (glExpByBits (glTwoAdicGen (lf + 1))
    (bitListRevOnto bits .nil)) (glExpByBits (glTwoAdicGen (lf + 1))
    (bitListRevOnto bits .nil)))) beta e0 e1) = _
  rw [WireBridge.toF3_friFold2Step _ _ _ _ _ (hs.trans_ne hx)
    (by rw [WireBridge.cast_glInv, WireBridge.cast_glAdd]; rfl)]
  rw [hs]
  unfold WireBridge.foldM Cryptix.CertiFRI.Compiled.foldRow
  rw [div_eq_mul_inv]

/-- **`Pcs::fri_fold2(bits, k, β, e0, e1)`** is the mirror's `friFold2`, for `k + 1 ≤ 32`. -/
theorem fri_fold2_refines {bits : BitList} {lf : Nat} {beta e0 e1 : ExtGl}
    {ip r : SourceValue F} {h h' : Heap F} (hlf : lf + 1 ≤ 32) (hb : RepBitList h bits ip)
    (ev : EvalFn W "Pcs::fri_fold2" [ip, natV lf, extV beta, extV e0, extV e1] h r h') :
    Heap.Extends h h' ∧ RepExt h' (friFold2 bits lf beta e0 e1) r := by
  obtain ⟨hx, ext, rfl⟩ := MultiStarkSource.Aggregate.FriFold.fri_fold2_spec (bits := bitsF bits)
    (k := lf) (β := toF3 beta) (e₀ := toF3 e0) (e₁ := toF3 e1) hlf ev (fList_of_bits hb)
  refine ⟨ext, repExt_of_toF3 ?_ (friFold2_toF3 bits lf hlf (canon_of_repBits hb) _ _ _ hx)⟩
  exact (extOk_iff _).2 (WireBridge.friFold2Step_canon _ _ _ _)

/-! ## The roll-in -/

theorem sub_field (a b : F) :
    evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl

theorem rollinArity_one_nil (f beta : ExtGl) (lf : Nat) :
    rollinArity f lf 1 beta .nil = { folded := f, rest := .nil } := rfl

/-- **`Pcs::rollin(folded, k, β, ro_rest)`** is the mirror's `rollinArity` at arity `1`: when
the first roll bucket is at height `k`, `folded + β² · ro` and the remaining buckets, otherwise
`folded` and the buckets unchanged. -/
theorem rollin_refines {f beta : ExtGl} {lf : Nat} {rb : RollBucketList}
    {rp r : SourceValue F} {h h' : Heap F} (hf : ExtOk f) (hlf : Canon lf)
    (hrb : RepRollBucketList h rb rp)
    (ev : EvalFn W "Pcs::rollin" [extV f, natV lf, extV beta, rp] h r h') :
    h' = h ∧ ∃ fv pv, r = .tuple [fv, pv] ∧ RepExt h (rollinArity f lf 1 beta rb).folded fv ∧
      RepRollBucketList h (rollinArity f lf 1 beta rb).rest pv := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::rollin».obs ob with
    ⟨ld, hr, hh, -⟩ |
    ⟨xrest, xh, xro, m1, cs1, vsub, vres, m4, cs4, vmul2, m3, cs3, vmul1, m2, cs2, ld, hsub, eiz,
      hr, em1, em2, ea, hh, -⟩ |
    ⟨xrest, xh, xro, viz, m1, cs1, vsub, ld, hsub, eiz, hne, hr, hh, -⟩
  · rcases repList_load hrb ld with ⟨hbs, -⟩ | ⟨x, xs', hv, q, hbs, he, -, -⟩
    · cases rb with
      | nil =>
        subst hr hh
        exact ⟨rfl, _, _, rfl, ⟨rfl, hf⟩, hrb⟩
      | cons b rest => simp [rollBucketsL] at hbs
    · simp at he
  · rcases repList_load hrb ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hbs, he, hx, hq⟩
    · simp at he
    · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      cases rb with
      | nil => simp [rollBucketsL] at hbs
      | cons b rest =>
        simp only [rollBucketsL, List.cons.injEq] at hbs
        obtain ⟨rfl, rfl⟩ := hbs
        obtain ⟨hv', hcb, hro⟩ := hx
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        obtain rfl : vsub = .field ((b.height : F) - (lf : F)) := (Except.ok.inj hsub).symm
        obtain ⟨e1, rfl⟩ := fields_is_zero_spec eiz.erase
        have hz : ((b.height : F) - (lf : F)) = 0 := by
          by_contra hne'
          simp [hne'] at e1
        have hbl : b.height = lf := natCast_inj hcb hlf (sub_eq_zero.1 hz)
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (a := beta) (b := beta) em1.erase
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (a := extMul beta beta) (b := b.ro) em2.erase
        obtain ⟨rfl, hadd⟩ := eg3_add_refines (a := f) (b := extMul (extMul beta beta) b.ro)
          ea.erase
        subst hr hh
        have hm : rollinArity f lf 1 beta (.cons b rest) =
            { folded := extAdd f (extMul (extMul beta beta) b.ro), rest := rest } := by
          simp [rollinArity, hbl, extExpPow2, extSquare]
        rw [hm]
        exact ⟨rfl, _, _, rfl, hadd, hq⟩
  · rcases repList_load hrb ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hbs, he, hx, hq⟩
    · simp at he
    · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      cases rb with
      | nil => simp [rollBucketsL] at hbs
      | cons b rest =>
        simp only [rollBucketsL, List.cons.injEq] at hbs
        obtain ⟨rfl, rfl⟩ := hbs
        obtain ⟨hv', hcb, hro⟩ := hx
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        obtain rfl : vsub = .field ((b.height : F) - (lf : F)) := (Except.ok.inj hsub).symm
        obtain ⟨rfl, rfl⟩ := fields_is_zero_spec eiz.erase
        have hbl : b.height ≠ lf := by
          intro e
          apply hne
          rw [e, sub_self]
          simp
        subst hr hh
        have hm : rollinArity f lf 1 beta (.cons b rest) = { folded := f, rest := .cons b rest } := by
          simp [rollinArity, hbl]
        rw [hm]
        exact ⟨rfl, _, _, rfl, ⟨rfl, hf⟩, hrb⟩

end Refine.Pcs
