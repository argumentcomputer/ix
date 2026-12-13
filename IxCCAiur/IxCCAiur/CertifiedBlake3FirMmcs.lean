import IxCCAiur.CertifiedBlake3FirCompress

/-! # Clocked FIR semantics of a compiled `StarkWire.v6MerkleCompress`

`checkB3MmcsFir P g kDB kU64 n S` symbolically executes the compiled function `g` of `P` on two
symbolic `DigestBytes` (constructor key `kDB`, each of four `U64Bytes` with key `kU64`, whose 64
`Nat` bytes are inputs bounded by `256`), with call-depth budget `n` and step budget `S`, and
compares its result with a reference graph of the source:

* the sixteen message words `u32OfBytes b0 b1 b2 b3 = (b0 + 256 * b1 + 65536 * b2 +
  16777216 * b3) % 2^32` (`u64LoU32` / `u64HiU32`), as `natMul` / `natAdd` / `natMod` nodes;
* `blake3Compress v6MerkleCompressCv blk 0 0 64 75` through `refCompress` on literal nodes;
* `digest32ToDigestBytes`: per word, `toNat` then three divisions by `256` and four `byteOf`.

The output side is accepted in each of the forms of `outForms`: `UInt32.toNat` as a `w32 toNat`
primitive or erased, and `byteOf x = (UInt8.ofNat x).toNat` as `w8 ofNat` then `w8 toNat`, as
`w8 ofNat` alone, or as `natMod x 256`. Every form denotes the same bytes, so the choice only
affects which compiled programs pass.

On success the checker returns the output `DigestBytes` and `U64Bytes` constructors, and
`checkB3MmcsFir_sound` gives, for every pair of digests whose bytes are below `256`,

  `Fir.run P k g [dbVal cD cU a, dbVal cD cU b] = .ok (dbVal cOut uOut (v6MerkleCompress a b))`

at every clock `k ≥ n + 1`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.FirSym

open IxCC IxCC.Fir
open StarkWire (Digest32 Block16 DigestBytes U64Bytes)

/-! ## Values -/

/-- The FIR value of a `Nat`. -/
abbrev nv (x : Nat) : Val := .lit (.nat x)

/-- Node `i` denotes the `Nat` `x`. -/
abbrev NDen (T : Tab) (ins : List Val) (i x : Nat) : Prop := Den T ins i (nv x)

/-- The eight bytes of a `U64Bytes`. -/
def u64List (u : U64Bytes) : List Nat := [u.b0, u.b1, u.b2, u.b3, u.b4, u.b5, u.b6, u.b7]

/-- The 32 bytes of a `DigestBytes`. -/
def dbBytes (d : DigestBytes) : List Nat :=
  u64List d.d0 ++ u64List d.d1 ++ u64List d.d2 ++ u64List d.d3

/-- The FIR value of a `U64Bytes` with constructor `c`. -/
def u64Val (c : CtorInfo) (u : U64Bytes) : Val := .ctor c ((u64List u).map nv)

/-- The FIR value of a `DigestBytes` with constructor `cD` over `U64Bytes` constructor `cU`. -/
def dbVal (cD cU : CtorInfo) (d : DigestBytes) : Val :=
  .ctor cD [u64Val cU d.d0, u64Val cU d.d1, u64Val cU d.d2, u64Val cU d.d3]

/-! ## Primitive steps on `Nat` nodes -/

theorem map_nv_inj : ∀ {xs ns : List Nat}, xs.map nv = ns.map nv → xs = ns
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, n :: ns, h => by
    simp only [List.map_cons, nv, List.cons.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at h
    rw [h.1, map_nv_inj h.2]

theorem symPrim_nats {T T' : Tab} {ins : List Val} {p : Lam.Prim} {ids xs : List Nat} {r : Nat}
    (h : symPrim T p ids = some (r, T')) (hargs : List.Forall₂ (NDen T ins) ids xs) :
    Ext T T' ∧ ∃ n, p.sem xs = some (.nat n) ∧ NDen T' ins r n := by
  have hargs' : List.Forall₂ (Den T ins) ids (xs.map nv) := List.forall₂_map_right_iff.mpr hargs
  obtain ⟨hx, ns, n, hns, hsem, hd⟩ := symPrim_sound h hargs'
  have : xs = ns := map_nv_inj hns
  subst this
  exact ⟨hx, n, hsem, hd⟩

/-- Thread a node-building step into a continuation. -/
def chain {α β : Type} (f : Tab → Option (α × Tab)) (g : α → Tab → Option (β × Tab)) (T : Tab) :
    Option (β × Tab) :=
  match f T with
  | some (x, T1) => g x T1
  | none => none

theorem chain_some {α β : Type} {f : Tab → Option (α × Tab)} {g : α → Tab → Option (β × Tab)}
    {T T' : Tab} {r : β} (h : chain f g T = some (r, T')) :
    ∃ x T1, f T = some (x, T1) ∧ g x T1 = some (r, T') := by
  unfold chain at h
  split at h
  · next x T1 hf => exact ⟨x, T1, hf, h⟩
  · cases h

/-- A unary primitive on node `a`. -/
def p1 (p : Lam.Prim) (a : Nat) (T : Tab) : Option (Nat × Tab) := symPrim T p [a]

/-- A binary primitive on nodes `a`, `b`. -/
def p2 (p : Lam.Prim) (a b : Nat) (T : Tab) : Option (Nat × Tab) := symPrim T p [a, b]

/-- A binary primitive on node `a` and the literal `k`. -/
def p2L (p : Lam.Prim) (a k : Nat) (T : Tab) : Option (Nat × Tab) :=
  match intern T (.lit k) with
  | (c, T1) => symPrim T1 p [a, c]

/-- A binary primitive on the literal `k` and node `b`. -/
def pL2 (p : Lam.Prim) (k b : Nat) (T : Tab) : Option (Nat × Tab) :=
  match intern T (.lit k) with
  | (c, T1) => symPrim T1 p [c, b]

theorem p1_sound {T T' : Tab} {ins : List Val} {p : Lam.Prim} {a r x : Nat}
    (h : p1 p a T = some (r, T')) (ha : NDen T ins a x) :
    Ext T T' ∧ ∃ n, p.sem [x] = some (.nat n) ∧ NDen T' ins r n :=
  symPrim_nats h (.cons ha .nil)

theorem p2_sound {T T' : Tab} {ins : List Val} {p : Lam.Prim} {a b r x y : Nat}
    (h : p2 p a b T = some (r, T')) (ha : NDen T ins a x) (hb : NDen T ins b y) :
    Ext T T' ∧ ∃ n, p.sem [x, y] = some (.nat n) ∧ NDen T' ins r n :=
  symPrim_nats h (.cons ha (.cons hb .nil))

theorem p2L_sound {T T' : Tab} {ins : List Val} {p : Lam.Prim} {a k r x : Nat}
    (h : p2L p a k T = some (r, T')) (ha : NDen T ins a x) :
    Ext T T' ∧ ∃ n, p.sem [x, k] = some (.nat n) ∧ NDen T' ins r n := by
  unfold p2L at h
  split at h
  next c T1 hc =>
  obtain ⟨g, x1⟩ := intern_eq_spec hc
  obtain ⟨x2, n, hs, hd⟩ := symPrim_nats h (.cons (ha.ext x1) (.cons (den_lit g) .nil))
  exact ⟨x1.trans x2, n, hs, hd⟩

theorem pL2_sound {T T' : Tab} {ins : List Val} {p : Lam.Prim} {k b r y : Nat}
    (h : pL2 p k b T = some (r, T')) (hb : NDen T ins b y) :
    Ext T T' ∧ ∃ n, p.sem [k, y] = some (.nat n) ∧ NDen T' ins r n := by
  unfold pL2 at h
  split at h
  next c T1 hc =>
  obtain ⟨g, x1⟩ := intern_eq_spec hc
  obtain ⟨x2, n, hs, hd⟩ := symPrim_nats h (.cons (den_lit g) (.cons (hb.ext x1) .nil))
  exact ⟨x1.trans x2, n, hs, hd⟩

/-! ## Meanings of the primitives used -/

theorem sem_natAdd {x y n : Nat} (h : Lam.Prim.sem .natAdd [x, y] = some (.nat n)) :
    n = x + y := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h
  exact h.symm

theorem sem_natMul {x y n : Nat} (h : Lam.Prim.sem .natMul [x, y] = some (.nat n)) :
    n = x * y := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h
  exact h.symm

theorem sem_natDiv {x k n : Nat} (hk : k ≠ 0) (h : Lam.Prim.sem .natDiv [x, k] = some (.nat n)) :
    n = x / k := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hk] at h
  exact h.symm

theorem sem_natMod {x k n : Nat} (hk : k ≠ 0) (h : Lam.Prim.sem .natMod [x, k] = some (.nat n)) :
    n = x % k := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, hk] at h
  exact h.symm

theorem sem_ofNat8 {x n : Nat} (h : Lam.Prim.sem (.word .w8 .ofNat) [x] = some (.nat n)) :
    n = x % 256 := by
  simp [Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity, Src.WordOp.isDecision, Src.WordOp.eval,
    Src.WordResult.val, Src.Width.size, Src.Width.bits] at h
  exact h.symm

theorem sem_toNat {w : Src.Width} {x n : Nat}
    (h : Lam.Prim.sem (.word w .toNat) [x] = some (.nat n)) : n = x := by
  simp only [Lam.Prim.sem, Lam.wordSem] at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq, Src.PrimResult.nat.injEq, Src.WordOp.eval,
        Src.WordResult.val] at h
      exact h.symm
    · cases h

/-! ## Message words -/

/-- `u32OfBytes x0 x1 x2 x3` on byte nodes, as the source computes it:
`(x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) % 4294967296`. -/
def refU32 (x0 x1 x2 x3 : Nat) : Tab → Option (Nat × Tab) :=
  chain (pL2 .natMul 256 x1) fun m1 =>
  chain (p2 .natAdd x0 m1) fun s1 =>
  chain (pL2 .natMul 65536 x2) fun m2 =>
  chain (p2 .natAdd s1 m2) fun s2 =>
  chain (pL2 .natMul 16777216 x3) fun m3 =>
  chain (p2 .natAdd s2 m3) fun s3 =>
  p2L .natMod s3 4294967296

theorem u32OfBytes_toNat (y0 y1 y2 y3 : Nat) :
    (StarkWire.u32OfBytes y0 y1 y2 y3).toNat =
      (y0 + 256 * y1 + 65536 * y2 + 16777216 * y3) % 4294967296 := rfl

theorem refU32_sound {T T' : Tab} {ins : List Val} {x0 x1 x2 x3 r y0 y1 y2 y3 : Nat}
    (h : refU32 x0 x1 x2 x3 T = some (r, T'))
    (h0 : NDen T ins x0 y0) (h1 : NDen T ins x1 y1) (h2 : NDen T ins x2 y2)
    (h3 : NDen T ins x3 y3) :
    Ext T T' ∧ Den T' ins r (wv (StarkWire.u32OfBytes y0 y1 y2 y3)) := by
  unfold refU32 at h
  obtain ⟨m1, T1, e1, h⟩ := chain_some h
  obtain ⟨x1', n1, s1, d1⟩ := pL2_sound e1 h1
  obtain ⟨a1, T2, e2, h⟩ := chain_some h
  obtain ⟨x2', n2, s2, d2⟩ := p2_sound e2 (h0.ext x1') d1
  obtain ⟨m2, T3, e3, h⟩ := chain_some h
  obtain ⟨x3', n3, s3, d3⟩ := pL2_sound e3 ((h2.ext x1').ext x2')
  obtain ⟨a2, T4, e4, h⟩ := chain_some h
  obtain ⟨x4', n4, s4, d4⟩ := p2_sound e4 (d2.ext x3') d3
  obtain ⟨m3, T5, e5, h⟩ := chain_some h
  obtain ⟨x5', n5, s5, d5⟩ := pL2_sound e5 (((h3.ext x1').ext x2').ext (x3'.trans x4'))
  obtain ⟨a3, T6, e6, h⟩ := chain_some h
  obtain ⟨x6', n6, s6, d6⟩ := p2_sound e6 (d4.ext x5') d5
  obtain ⟨x7', n7, s7, d7⟩ := p2L_sound h d6
  refine ⟨x1'.trans (x2'.trans (x3'.trans (x4'.trans (x5'.trans (x6'.trans x7'))))), ?_⟩
  rw [sem_natMul s1] at s2
  rw [sem_natAdd s2, sem_natMul s3] at s4
  rw [sem_natAdd s4, sem_natMul s5] at s6
  rw [sem_natAdd s6] at s7
  rw [sem_natMod (by decide) s7] at d7
  simpa only [wv, u32OfBytes_toNat] using d7

/-- The message words of a list of byte nodes, four bytes per word. -/
def refWords : List Nat → Tab → Option (List Nat × Tab)
  | [], T => some ([], T)
  | x0 :: x1 :: x2 :: x3 :: rest, T =>
    match refU32 x0 x1 x2 x3 T with
    | some (w, T1) =>
      match refWords rest T1 with
      | some (ws, T2) => some (w :: ws, T2)
      | none => none
    | none => none
  | _, _ => none

/-- The words `u32OfBytes` of a list of bytes, four bytes per word. -/
def packW : List Nat → List UInt32
  | x0 :: x1 :: x2 :: x3 :: rest => StarkWire.u32OfBytes x0 x1 x2 x3 :: packW rest
  | _ => []

theorem refWords_sound {ins : List Val} :
    ∀ (ids : List Nat) {T T' : Tab} {ws xs : List Nat},
      refWords ids T = some (ws, T') → List.Forall₂ (NDen T ins) ids xs →
      Ext T T' ∧ WDen T' ins ws (packW xs)
  | [], T, T', ws, xs, h, hx => by
    cases hx
    simp only [refWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, .nil⟩
  | [_], _, _, _, _, h, _ => by simp [refWords] at h
  | [_, _], _, _, _, _, h, _ => by simp [refWords] at h
  | [_, _, _], _, _, _, _, h, _ => by simp [refWords] at h
  | x0 :: x1 :: x2 :: x3 :: rest, T, T', ws, xs, h, hx => by
    match xs, hx with
    | y0 :: y1 :: y2 :: y3 :: ys, .cons h0 (.cons h1 (.cons h2 (.cons h3 hr))) =>
      simp only [refWords] at h
      split at h
      · next w T1 hw =>
        split at h
        · next ws' T2 hws =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨x1', dw⟩ := refU32_sound hw h0 h1 h2 h3
          obtain ⟨x2', dws⟩ := refWords_sound rest hws (hr.imp fun {_ _} d => d.ext x1')
          exact ⟨x1'.trans x2', .cons (dw.ext x2') dws⟩
        · cases h
      · cases h

/-! ## Literal nodes -/

/-- Literal nodes for a list of numbers. -/
def refLits : List Nat → Tab → List Nat × Tab
  | [], T => ([], T)
  | n :: ns, T =>
    match intern T (.lit n) with
    | (i, T1) =>
      match refLits ns T1 with
      | (is, T2) => (i :: is, T2)

theorem refLits_sound {ins : List Val} :
    ∀ (ns : List Nat) {T T' : Tab} {ids : List Nat},
      refLits ns T = (ids, T') → Ext T T' ∧ List.Forall₂ (NDen T' ins) ids ns
  | [], T, T', ids, h => by
    simp only [refLits, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, .nil⟩
  | n :: ns, T, T', ids, h => by
    obtain ⟨g, x1⟩ := intern_spec (T := T) (nd := .lit n)
    obtain ⟨x2, ds⟩ := refLits_sound (ins := ins) ns (T := (intern T (.lit n)).2) rfl
    simp only [refLits, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x1.trans x2, .cons ((den_lit g).ext x2) ds⟩

theorem wden_of_nats {T : Tab} {ins : List Val} {ids ns : List Nat} {ws : List UInt32}
    (h : List.Forall₂ (NDen T ins) ids ns) (he : ns = ws.map UInt32.toNat) : WDen T ins ids ws := by
  subst he
  have h' := List.forall₂_map_right_iff.mp h
  exact h'

/-! ## Output bytes -/

/-- How `byteOf x = (UInt8.ofNat x).toNat` appears in compiled code. -/
inductive ByteForm where
  | ofNatToNat
  | ofNatOnly
  | mod256
  deriving DecidableEq

/-- How `digest32ToDigestBytes` appears in compiled code: whether `UInt32.toNat` is a
primitive, and the form of `byteOf`. -/
structure OutForm where
  toNat32 : Bool
  byte : ByteForm
  deriving DecidableEq

/-- The accepted output forms. -/
def outForms : List OutForm :=
  [⟨true, .ofNatToNat⟩, ⟨false, .ofNatToNat⟩, ⟨true, .ofNatOnly⟩, ⟨false, .ofNatOnly⟩,
   ⟨true, .mod256⟩, ⟨false, .mod256⟩]

/-- `byteOf` on node `x`. -/
def refByte : ByteForm → Nat → Tab → Option (Nat × Tab)
  | .ofNatToNat, x, T => chain (p1 (.word .w8 .ofNat) x) (p1 (.word .w8 .toNat)) T
  | .ofNatOnly, x, T => p1 (.word .w8 .ofNat) x T
  | .mod256, x, T => p2L .natMod x 256 T

theorem refByte_sound {F : ByteForm} {T T' : Tab} {ins : List Val} {x r n : Nat}
    (h : refByte F x T = some (r, T')) (hx : NDen T ins x n) :
    Ext T T' ∧ NDen T' ins r (n % 256) := by
  cases F with
  | ofNatToNat =>
    simp only [refByte] at h
    obtain ⟨y, T1, e1, h⟩ := chain_some h
    obtain ⟨x1, m, s1, d1⟩ := p1_sound e1 hx
    obtain ⟨x2, m', s2, d2⟩ := p1_sound h d1
    rw [sem_toNat s2, sem_ofNat8 s1] at d2
    exact ⟨x1.trans x2, d2⟩
  | ofNatOnly =>
    simp only [refByte] at h
    obtain ⟨x1, m, s1, d1⟩ := p1_sound h hx
    rw [sem_ofNat8 s1] at d1
    exact ⟨x1, d1⟩
  | mod256 =>
    simp only [refByte] at h
    obtain ⟨x1, m, s1, d1⟩ := p2L_sound h hx
    rw [sem_natMod (by decide) s1] at d1
    exact ⟨x1, d1⟩

/-- `UInt32.toNat` on node `w`: a primitive, or the node itself. -/
def refToNat (b : Bool) (w : Nat) (T : Tab) : Option (Nat × Tab) :=
  if b then p1 (.word .w32 .toNat) w T else some (w, T)

theorem refToNat_sound {b : Bool} {T T' : Tab} {ins : List Val} {w r n : Nat}
    (h : refToNat b w T = some (r, T')) (hw : NDen T ins w n) : Ext T T' ∧ NDen T' ins r n := by
  unfold refToNat at h
  split at h
  · obtain ⟨x1, m, s1, d1⟩ := p1_sound h hw
    rw [sem_toNat s1] at d1
    exact ⟨x1, d1⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, hw⟩

theorem div256_sound {T T' : Tab} {ins : List Val} {x r n : Nat}
    (h : p2L .natDiv x 256 T = some (r, T')) (hx : NDen T ins x n) :
    Ext T T' ∧ NDen T' ins r (n / 256) := by
  obtain ⟨x1, m, s1, d1⟩ := p2L_sound h hx
  rw [sem_natDiv (by decide) s1] at d1
  exact ⟨x1, d1⟩

/-- The four little-endian bytes of word node `w` (one half of `u64OfTwoU32`). -/
def refHalf (F : OutForm) (w : Nat) : Tab → Option (List Nat × Tab) :=
  chain (refToNat F.toNat32 w) fun n =>
  chain (refByte F.byte n) fun b0 =>
  chain (p2L .natDiv n 256) fun q1 =>
  chain (refByte F.byte q1) fun b1 =>
  chain (p2L .natDiv q1 256) fun q2 =>
  chain (refByte F.byte q2) fun b2 =>
  chain (p2L .natDiv q2 256) fun q3 =>
  chain (refByte F.byte q3) fun b3 T =>
  some ([b0, b1, b2, b3], T)

theorem refHalf_sound {F : OutForm} {T T' : Tab} {ins : List Val} {w x : Nat} {r : List Nat}
    (h : refHalf F w T = some (r, T')) (hw : NDen T ins w x) :
    Ext T T' ∧ List.Forall₂ (NDen T' ins) r
      [x % 256, x / 256 % 256, x / 256 / 256 % 256, x / 256 / 256 / 256 % 256] := by
  unfold refHalf at h
  obtain ⟨n, T1, e1, h⟩ := chain_some h
  obtain ⟨x1, d1⟩ := refToNat_sound e1 hw
  obtain ⟨b0, T2, e2, h⟩ := chain_some h
  obtain ⟨x2, d2⟩ := refByte_sound e2 d1
  obtain ⟨q1, T3, e3, h⟩ := chain_some h
  obtain ⟨x3, d3⟩ := div256_sound e3 (d1.ext x2)
  obtain ⟨b1, T4, e4, h⟩ := chain_some h
  obtain ⟨x4, d4⟩ := refByte_sound e4 d3
  obtain ⟨q2, T5, e5, h⟩ := chain_some h
  obtain ⟨x5, d5⟩ := div256_sound e5 (d3.ext x4)
  obtain ⟨b2, T6, e6, h⟩ := chain_some h
  obtain ⟨x6, d6⟩ := refByte_sound e6 d5
  obtain ⟨q3, T7, e7, h⟩ := chain_some h
  obtain ⟨x7, d7⟩ := div256_sound e7 (d5.ext x6)
  obtain ⟨b3, T8, e8, h⟩ := chain_some h
  obtain ⟨x8, d8⟩ := refByte_sound e8 d7
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨x1.trans (x2.trans (x3.trans (x4.trans (x5.trans (x6.trans (x7.trans x8)))))), ?_⟩
  exact .cons (d2.ext (x3.trans (x4.trans (x5.trans (x6.trans (x7.trans x8))))))
    (.cons (d4.ext (x5.trans (x6.trans (x7.trans x8))))
    (.cons (d6.ext (x7.trans x8)) (.cons d8 .nil)))

/-- `u64OfTwoU32` on word nodes `lo`, `hi`: the eight byte nodes. -/
def refU64Out (F : OutForm) (lo hi : Nat) : Tab → Option (List Nat × Tab) :=
  chain (refHalf F lo) fun l1 =>
  chain (refHalf F hi) fun l2 T =>
  some (l1 ++ l2, T)

theorem u64OfTwoU32_list (lo hi : UInt32) :
    u64List (StarkWire.u64OfTwoU32 lo hi) =
      [lo.toNat % 256, lo.toNat / 256 % 256, lo.toNat / 256 / 256 % 256,
       lo.toNat / 256 / 256 / 256 % 256,
       hi.toNat % 256, hi.toNat / 256 % 256, hi.toNat / 256 / 256 % 256,
       hi.toNat / 256 / 256 / 256 % 256] := by
  simp [u64List, StarkWire.u64OfTwoU32]

theorem refU64Out_sound {F : OutForm} {T T' : Tab} {ins : List Val} {lo hi : Nat}
    {xlo xhi : UInt32} {r : List Nat} (h : refU64Out F lo hi T = some (r, T'))
    (hlo : Den T ins lo (wv xlo)) (hhi : Den T ins hi (wv xhi)) :
    Ext T T' ∧ List.Forall₂ (NDen T' ins) r (u64List (StarkWire.u64OfTwoU32 xlo xhi)) := by
  unfold refU64Out at h
  obtain ⟨l1, T1, e1, h⟩ := chain_some h
  obtain ⟨x1, d1⟩ := refHalf_sound e1 hlo
  obtain ⟨l2, T2, e2, h⟩ := chain_some h
  obtain ⟨x2, d2⟩ := refHalf_sound e2 (hhi.ext x1)
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨x1.trans x2, ?_⟩
  rw [u64OfTwoU32_list]
  exact List.rel_append (d1.imp fun {_ _} d => d.ext x2) d2

/-- `u64OfTwoU32` on consecutive pairs of word nodes. -/
def refOut (F : OutForm) : List Nat → Tab → Option (List (List Nat) × Tab)
  | [], T => some ([], T)
  | lo :: hi :: rest, T =>
    match refU64Out F lo hi T with
    | some (l, T1) =>
      match refOut F rest T1 with
      | some (ls, T2) => some (l :: ls, T2)
      | none => none
    | none => none
  | _, _ => none

/-- `u64OfTwoU32` on consecutive pairs of words. -/
def pairU64 : List UInt32 → List U64Bytes
  | lo :: hi :: rest => StarkWire.u64OfTwoU32 lo hi :: pairU64 rest
  | _ => []

theorem refOut_sound {F : OutForm} {ins : List Val} :
    ∀ (ids : List Nat) {T T' : Tab} {ls : List (List Nat)} {ws : List UInt32},
      refOut F ids T = some (ls, T') → WDen T ins ids ws →
      Ext T T' ∧ List.Forall₂ (fun l u => List.Forall₂ (NDen T' ins) l (u64List u)) ls (pairU64 ws)
  | [], T, T', ls, ws, h, hw => by
    unfold WDen at hw
    cases hw
    simp only [refOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, .nil⟩
  | [_], _, _, _, _, h, _ => by simp [refOut] at h
  | lo :: hi :: rest, T, T', ls, ws, h, hw => by
    unfold WDen at hw
    match ws, hw with
    | xlo :: xhi :: xs, .cons hlo (.cons hhi hr) =>
      simp only [refOut] at h
      split at h
      · next l T1 hl =>
        split at h
        · next ls' T2 hls =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨x1, dl⟩ := refU64Out_sound hl hlo hhi
          obtain ⟨x2, dls⟩ := refOut_sound rest hls (WDen.ext hr x1)
          exact ⟨x1.trans x2, .cons (dl.imp fun {_ _} d => d.ext x2) dls⟩
        · cases h
      · cases h

/-! ## The reference and the checker -/

/-- The words of `v6MerkleCompressCv`. -/
def v6CvNats : List Nat :=
  [0xCC4D7633, 0xF8492FEC, 0x5704B1FD, 0x2D69A6B5, 0xA871EBB5, 0x6439610D, 0x89E86BE6, 0x02E22A34]

/-- The compression of the 64 byte nodes `ids` under `v6MerkleCompressCv`, counter `0`, block
length `64` and flags `75`: the eight output word nodes. -/
def refMmcsIn (ids : List Nat) (T : Tab) : Option (List Nat × Tab) :=
  match refWords ids T with
  | none => none
  | some (m, T1) =>
    match refLits v6CvNats T1 with
    | (cv, T2) =>
      match refLits [0, 0, 64, 75] T2 with
      | ([lo, hi, len, fl], T3) => refCompress cv m lo hi len fl T3
      | _ => none

/-- Byte node ids `s … s + 7`. -/
def ids8 (s : Nat) : List Nat := [s, s + 1, s + 2, s + 3, s + 4, s + 5, s + 6, s + 7]

/-- The initial table: the 64 input bytes (inputs `10 … 73`, nodes `0 … 63`), the eight
`U64Bytes` parameters (inputs `2 … 9`, nodes `64 … 71`) and the two `DigestBytes` parameters
(inputs `0`, `1`, nodes `72`, `73`). -/
def mmInitTab (kD kU : Key.CtorKey) : Tab :=
  (List.range' 0 64).map (fun i => SNode.inp (10 + i) 256) ++
  ((List.range' 0 8).map (fun q => SNode.param (2 + q) kU (ids8 (8 * q))) ++
    [.param 0 kD [64, 65, 66, 67], .param 1 kD [68, 69, 70, 71]])

/-- Node ids of the two parameters. -/
def mmParamIds : List Nat := [72, 73]

/-- The two parameter values and the eight `U64Bytes` values. -/
def mmHead (cD cU : CtorInfo) (a b : DigestBytes) : List Val :=
  [dbVal cD cU a, dbVal cD cU b,
   u64Val cU a.d0, u64Val cU a.d1, u64Val cU a.d2, u64Val cU a.d3,
   u64Val cU b.d0, u64Val cU b.d1, u64Val cU b.d2, u64Val cU b.d3]

/-- The inputs: the two parameter values, the eight `U64Bytes` values, then the 64 bytes. -/
def mmIns (cD cU : CtorInfo) (a b : DigestBytes) : List Val :=
  mmHead cD cU a b ++ (dbBytes a ++ dbBytes b).map nv

/-- The constructor and field nodes of a constructor node. -/
def ctorAt (T : Tab) (i : Nat) : Option (CtorInfo × List Nat) :=
  match T[i]? with
  | some (.ctor c ids) => some (c, ids)
  | _ => none

/-- The byte node lists of output form `F` equal `ls`. -/
def outMatch (out : List Nat) (T : Tab) (ls : List (List Nat)) (F : OutForm) : Bool :=
  match refOut F out T with
  | some (ls', _) => decide (ls' = ls)
  | none => false

/-- The result node `r` is a `DigestBytes` constructor (key `kD`) of four `U64Bytes`
constructors (one constructor, key `kU`) whose bytes are those of some output form on the
reference words `out`. -/
def mmCheckOut (T : Tab) (r : Nat) (kD kU : Key.CtorKey) (out : List Nat) :
    Option (CtorInfo × CtorInfo) :=
  match T[r]? with
  | some (.ctor c [i0, i1, i2, i3]) =>
    match ctorAt T i0, ctorAt T i1, ctorAt T i2, ctorAt T i3 with
    | some (u, l0), some (u1, l1), some (u2, l2), some (u3, l3) =>
      if c.key = kD ∧ u.key = kU ∧ u1 = u ∧ u2 = u ∧ u3 = u ∧
          outForms.any (outMatch out T [l0, l1, l2, l3]) = true then
        some (c, u)
      else none
    | _, _, _, _ => none
  | _ => none

/-- **Checker** for a compiled `v6MerkleCompress`: the output `DigestBytes` and `U64Bytes`
constructors on success. -/
def checkB3MmcsFir (P : Program) (g : FunId) (kDB kU64 : Key.CtorKey) (n S : Nat) :
    Option (CtorInfo × CtorInfo) :=
  match P.fun? g with
  | none => none
  | some fd =>
    if fd.params.length = 2 then
      match refMmcsIn (List.range' 0 64) (mmInitTab kDB kU64) with
      | none => none
      | some (out, T1) =>
        match symCode P n S (bindIds .leaf (fd.params.map (·.1)) mmParamIds) fd.body T1 with
        | none => none
        | some (r, T2) => mmCheckOut T2 r kDB kU64 out
    else none

/-! ## Soundness -/

/-- The message block of `v6MerkleCompress`. -/
def mmBlock (a b : DigestBytes) : Block16 :=
  { m0 := StarkWire.u64LoU32 a.d0, m1 := StarkWire.u64HiU32 a.d0
    m2 := StarkWire.u64LoU32 a.d1, m3 := StarkWire.u64HiU32 a.d1
    m4 := StarkWire.u64LoU32 a.d2, m5 := StarkWire.u64HiU32 a.d2
    m6 := StarkWire.u64LoU32 a.d3, m7 := StarkWire.u64HiU32 a.d3
    m8 := StarkWire.u64LoU32 b.d0, m9 := StarkWire.u64HiU32 b.d0
    m10 := StarkWire.u64LoU32 b.d1, m11 := StarkWire.u64HiU32 b.d1
    m12 := StarkWire.u64LoU32 b.d2, m13 := StarkWire.u64HiU32 b.d2
    m14 := StarkWire.u64LoU32 b.d3, m15 := StarkWire.u64HiU32 b.d3 }

theorem packW_bytes (a b : DigestBytes) :
    packW (dbBytes a ++ dbBytes b) = bList (mmBlock a b) := rfl

theorem v6MerkleCompress_eq (a b : DigestBytes) :
    StarkWire.v6MerkleCompress a b =
      StarkWire.digest32ToDigestBytes
        (StarkWire.blake3Compress StarkWire.v6MerkleCompressCv (mmBlock a b)
          (StarkWire.u32Lit 0) (StarkWire.u32Lit 0) (StarkWire.u32Lit 64)
          (StarkWire.u32Lit 75)) := rfl

theorem pairU64_dList (h : Digest32) :
    pairU64 (dList h) =
      [(StarkWire.digest32ToDigestBytes h).d0, (StarkWire.digest32ToDigestBytes h).d1,
       (StarkWire.digest32ToDigestBytes h).d2, (StarkWire.digest32ToDigestBytes h).d3] := rfl

theorem refMmcsIn_sound {T T' : Tab} {ins : List Val} {ids out : List Nat} {xs : List Nat}
    {a b : DigestBytes} (h : refMmcsIn ids T = some (out, T'))
    (hx : List.Forall₂ (NDen T ins) ids xs) (hxs : xs = dbBytes a ++ dbBytes b) :
    Ext T T' ∧ WDen T' ins out (dList (StarkWire.blake3Compress StarkWire.v6MerkleCompressCv
      (mmBlock a b) (StarkWire.u32Lit 0) (StarkWire.u32Lit 0) (StarkWire.u32Lit 64)
      (StarkWire.u32Lit 75))) := by
  subst hxs
  unfold refMmcsIn at h
  split at h
  · cases h
  next m T1 hm =>
  split at h
  next cv T2 hcv =>
  split at h
  · next lo hi len fl T3 hsc =>
    obtain ⟨x1, dm⟩ := refWords_sound ids hm hx
    rw [packW_bytes] at dm
    obtain ⟨x2, dcv⟩ := refLits_sound (ins := ins) v6CvNats hcv
    obtain ⟨x3, dsc⟩ := refLits_sound (ins := ins) [0, 0, 64, 75] hsc
    have wcv : WDen T3 ins cv (dList StarkWire.v6MerkleCompressCv) :=
      wden_of_nats (dcv.imp fun {_ _} d => d.ext x3) rfl
    have wsc : WDen T3 ins [lo, hi, len, fl]
        [StarkWire.u32Lit 0, StarkWire.u32Lit 0, StarkWire.u32Lit 64, StarkWire.u32Lit 75] :=
      wden_of_nats dsc rfl
    obtain ⟨x4, hout⟩ := refCompress_sound h wcv ((dm.ext x2).ext x3) wsc
    exact ⟨x1.trans (x2.trans (x3.trans x4)), hout⟩
  · cases h

theorem ctorAt_some {T : Tab} {i : Nat} {c : CtorInfo} {ids : List Nat}
    (h : ctorAt T i = some (c, ids)) : T[i]? = some (.ctor c ids) := by
  unfold ctorAt at h
  split at h
  · next c' ids' hi =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hi
  · cases h

/-- A `U64Bytes` constructor node whose fields denote the bytes of `u`. -/
theorem den_u64_out {T : Tab} {ins : List Val} {i : Nat} {c : CtorInfo} {l : List Nat}
    {u : U64Bytes} {v : Val} (hi : T[i]? = some (.ctor c l))
    (hl : List.Forall₂ (NDen T ins) l (u64List u)) (hd : Den T ins i v) : v = u64Val c u := by
  obtain ⟨vs, rfl, hvs⟩ := den_ctor_inv hi hd
  have := forall₂_den_func hvs (List.forall₂_map_right_iff.mpr hl)
  subst this
  rfl

theorem mmCheckOut_sound {T : Tab} {ins : List Val} {r : Nat} {kD kU : Key.CtorKey}
    {out : List Nat} {cOut uOut : CtorInfo} {v : Val} {h : Digest32}
    (hchk : mmCheckOut T r kD kU out = some (cOut, uOut))
    (hw : WDen T ins out (dList h)) (hd : Den T ins r v) :
    cOut.key = kD ∧ uOut.key = kU ∧ v = dbVal cOut uOut (StarkWire.digest32ToDigestBytes h) := by
  unfold mmCheckOut at hchk
  split at hchk
  · next c i0 i1 i2 i3 hr =>
    split at hchk
    · next u l0 u1 l1 u2 l2 u3 l3 h0 h1 h2 h3 =>
      split at hchk
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        obtain ⟨hkD, hkU, rfl, rfl, rfl, hany⟩ := hc
        refine ⟨hkD, hkU, ?_⟩
        obtain ⟨F, -, hF⟩ := List.any_eq_true.mp hany
        unfold outMatch at hF
        split at hF
        · next ls' T4 hrf =>
          have hls : ls' = [l0, l1, l2, l3] := of_decide_eq_true hF
          subst hls
          obtain ⟨x4, hls⟩ := refOut_sound out hrf hw
          rw [pairU64_dList] at hls
          obtain ⟨vs, rfl, hvs⟩ := den_ctor_inv (x4.get hr) (hd.ext x4)
          match vs, hvs, hls with
          | [v0, v1, v2, v3], .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil))),
              .cons f0 (.cons f1 (.cons f2 (.cons f3 .nil))) =>
            rw [den_u64_out (x4.get (ctorAt_some h0)) f0 e0,
              den_u64_out (x4.get (ctorAt_some h1)) f1 e1,
              den_u64_out (x4.get (ctorAt_some h2)) f2 e2,
              den_u64_out (x4.get (ctorAt_some h3)) f3 e3]
            rfl
        · cases hF
      · cases hchk
    · cases hchk
  · cases hchk

theorem forall₂_range' {β : Type} {R : Nat → β → Prop} :
    ∀ (l : List β) (s : Nat), (∀ i (h : i < l.length), R (s + i) l[i]) →
      List.Forall₂ R (List.range' s l.length) l
  | [], _, _ => .nil
  | x :: l, s, h => by
    refine .cons (h 0 (by simp)) (forall₂_range' l (s + 1) fun i hi => ?_)
    have := h (i + 1) (by simp only [List.length_cons]; omega)
    have e : s + 1 + i = s + (i + 1) := by omega
    rw [e]
    exact this

/-- Eight byte denotations make the `U64Bytes` field list. -/
theorem forall₂_ids8 {R : Nat → Nat → Prop} {s : Nat} {u : U64Bytes}
    (h0 : R s u.b0) (h1 : R (s + 1) u.b1) (h2 : R (s + 2) u.b2) (h3 : R (s + 3) u.b3)
    (h4 : R (s + 4) u.b4) (h5 : R (s + 5) u.b5) (h6 : R (s + 6) u.b6) (h7 : R (s + 7) u.b7) :
    List.Forall₂ R (ids8 s) (u64List u) :=
  .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 .nil)))))))

theorem mm_byte_den {kD kU : Key.CtorKey} {cD cU : CtorInfo} {a b : DigestBytes}
    (hall : ∀ x ∈ dbBytes a ++ dbBytes b, x < 256) (i : Nat) (hi : i < 64) :
    NDen (mmInitTab kD kU) (mmIns cD cU a b) i ((dbBytes a ++ dbBytes b)[i]'(by
      simpa [dbBytes, u64List] using hi)) := by
  have hlt : i < (dbBytes a ++ dbBytes b).length := by simpa [dbBytes, u64List] using hi
  have hT : (mmInitTab kD kU)[i]? = some (.inp (10 + i) 256) := by
    rw [mmInitTab, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_range' hi]
    simp
  have hlen : (mmHead cD cU a b).length = 10 := rfl
  have hI : (mmIns cD cU a b)[10 + i]? = some (nv ((dbBytes a ++ dbBytes b)[i])) := by
    rw [mmIns, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  exact den_inp hT hI (hall _ (List.getElem_mem ..))

/-- **Soundness** of `checkB3MmcsFir`: on success, the compiled function computes
`StarkWire.v6MerkleCompress` on every pair of digests whose bytes are below `256`, at every
clock `k ≥ n + 1`. -/
theorem checkB3MmcsFir_sound {P : Program} {g : FunId} {kDB kU64 : Key.CtorKey} {n S : Nat}
    {cOut uOut : CtorInfo} (hchk : checkB3MmcsFir P g kDB kU64 n S = some (cOut, uOut))
    {cD cU : CtorInfo} (hkD : cD.key = kDB) (hkU : cU.key = kU64)
    (a b : DigestBytes) (ha : ∀ x ∈ dbBytes a, x < 256) (hb : ∀ x ∈ dbBytes b, x < 256)
    {k : Nat} (hk : n + 1 ≤ k) :
    cOut.key = kDB ∧ uOut.key = kU64 ∧
      Fir.run P k g [dbVal cD cU a, dbVal cD cU b] =
        .ok (dbVal cOut uOut (StarkWire.v6MerkleCompress a b)) := by
  unfold checkB3MmcsFir at hchk
  split at hchk
  · cases hchk
  next fd hfd =>
  split at hchk
  next hps =>
    split at hchk
    · cases hchk
    next out T1 hR =>
    split at hchk
    · cases hchk
    next r T2 hsym =>
    have hall : ∀ x ∈ dbBytes a ++ dbBytes b, x < 256 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ha x h
      · exact hb x h
    have hbyte := mm_byte_den (kD := kDB) (kU := kU64) (cD := cD) (cU := cU) hall
    have hbytes : List.Forall₂ (NDen (mmInitTab kDB kU64) (mmIns cD cU a b)) (List.range' 0 64)
        (dbBytes a ++ dbBytes b) := by
      have := forall₂_range' (R := NDen (mmInitTab kDB kU64) (mmIns cD cU a b))
        (dbBytes a ++ dbBytes b) 0 fun i hi => by
          rw [Nat.zero_add]
          exact hbyte i (by simpa [dbBytes, u64List] using hi)
      exact this
    have hu : ∀ (i j : Nat) (u : U64Bytes),
        (mmInitTab kDB kU64)[i]? = some (.param j kU64 (ids8 (8 * (j - 2)))) →
        (mmIns cD cU a b)[j]? = some (u64Val cU u) →
        List.Forall₂ (NDen (mmInitTab kDB kU64) (mmIns cD cU a b)) (ids8 (8 * (j - 2)))
          (u64List u) →
        Den (mmInitTab kDB kU64) (mmIns cD cU a b) i (u64Val cU u) :=
      fun _ _ _ hT hI hf => den_param hT hI hkU (List.forall₂_map_right_iff.mpr hf)
    have hpa : Den (mmInitTab kDB kU64) (mmIns cD cU a b) 72 (dbVal cD cU a) :=
      den_param rfl rfl hkD
        (.cons (hu 64 2 a.d0 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 65 3 a.d1 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 66 4 a.d2 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 67 5 a.d3 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide)))) .nil))))
    have hpb : Den (mmInitTab kDB kU64) (mmIns cD cU a b) 73 (dbVal cD cU b) :=
      den_param rfl rfl hkD
        (.cons (hu 68 6 b.d0 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 69 7 b.d1 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 70 8 b.d2 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))))
        (.cons (hu 71 9 b.d3 rfl rfl (forall₂_ids8 (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide)))) .nil))))
    obtain ⟨e1, hout⟩ := refMmcsIn_sound (a := a) (b := b) hR hbytes rfl
    obtain ⟨kk, rfl⟩ : ∃ kk, k = kk + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e2, v, hv, hdv⟩ := symCode_sound P (mmIns cD cU a b) S n _ fd.body T1 T2 r hsym kk
      (Fir.bindAll .leaf (fd.params.map (·.1)) [dbVal cD cU a, dbVal cD cU b]) [] (by omega)
      (EnvRel.bindAll (EnvRel.empty T1 _) (.cons (hpa.ext e1) (.cons (hpb.ext e1) .nil)))
    obtain ⟨hk1, hk2, rfl⟩ := mmCheckOut_sound hchk (hout.ext e2) hdv
    refine ⟨hk1, hk2, ?_⟩
    have hlen : [dbVal cD cU a, dbVal cD cU b].length = fd.params.length := by rw [hps]; rfl
    unfold Fir.run
    rw [evalCall_unfold hfd hlen, v6MerkleCompress_eq]
    exact hv
  · cases hchk

/-! ## Per-word constructor infos

A `DigestBytes` value related to the compiled layout carries one `CtorInfo` per `U64Bytes` word;
the infos agree on their key but need not be equal. The checker reads constructors only through
their keys, so the soundness statement holds for any such choice. -/

/-- The FIR value of a `DigestBytes` with outer constructor `cD` and word constructors
`c0 … c3`. -/
def dbValC (cD c0 c1 c2 c3 : CtorInfo) (d : DigestBytes) : Val :=
  .ctor cD [u64Val c0 d.d0, u64Val c1 d.d1, u64Val c2 d.d2, u64Val c3 d.d3]

theorem dbVal_eq_dbValC (cD cU : CtorInfo) (d : DigestBytes) :
    dbVal cD cU d = dbValC cD cU cU cU cU d := rfl

/-- The two parameter values and the eight `U64Bytes` values, per-word constructors. -/
def mmHeadC (cA a0 a1 a2 a3 cB b0 b1 b2 b3 : CtorInfo) (a b : DigestBytes) : List Val :=
  [dbValC cA a0 a1 a2 a3 a, dbValC cB b0 b1 b2 b3 b,
   u64Val a0 a.d0, u64Val a1 a.d1, u64Val a2 a.d2, u64Val a3 a.d3,
   u64Val b0 b.d0, u64Val b1 b.d1, u64Val b2 b.d2, u64Val b3 b.d3]

/-- The inputs with per-word constructors. -/
def mmInsC (cA a0 a1 a2 a3 cB b0 b1 b2 b3 : CtorInfo) (a b : DigestBytes) : List Val :=
  mmHeadC cA a0 a1 a2 a3 cB b0 b1 b2 b3 a b ++ (dbBytes a ++ dbBytes b).map nv

theorem mm_byte_denC {kD kU : Key.CtorKey} {cA a0 a1 a2 a3 cB b0 b1 b2 b3 : CtorInfo}
    {a b : DigestBytes}
    (hall : ∀ x ∈ dbBytes a ++ dbBytes b, x < 256) (i : Nat) (hi : i < 64) :
    NDen (mmInitTab kD kU) (mmInsC cA a0 a1 a2 a3 cB b0 b1 b2 b3 a b) i
      ((dbBytes a ++ dbBytes b)[i]'(by simpa [dbBytes, u64List] using hi)) := by
  have hlt : i < (dbBytes a ++ dbBytes b).length := by simpa [dbBytes, u64List] using hi
  have hT : (mmInitTab kD kU)[i]? = some (.inp (10 + i) 256) := by
    rw [mmInitTab, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_range' hi]
    simp
  have hlen : (mmHeadC cA a0 a1 a2 a3 cB b0 b1 b2 b3 a b).length = 10 := rfl
  have hI : (mmInsC cA a0 a1 a2 a3 cB b0 b1 b2 b3 a b)[10 + i]? =
      some (nv ((dbBytes a ++ dbBytes b)[i])) := by
    rw [mmInsC, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl
  exact den_inp hT hI (hall _ (List.getElem_mem ..))

/-- **Soundness** of `checkB3MmcsFir` for inputs whose outer and word constructors are any
`CtorInfo`s with the checked keys. -/
theorem checkB3MmcsFir_soundC {P : Program} {g : FunId} {kDB kU64 : Key.CtorKey} {n S : Nat}
    {cOut uOut : CtorInfo} (hchk : checkB3MmcsFir P g kDB kU64 n S = some (cOut, uOut))
    {cA a0 a1 a2 a3 cB b0 b1 b2 b3 : CtorInfo}
    (hkA : cA.key = kDB) (hkB : cB.key = kDB)
    (hka0 : a0.key = kU64) (hka1 : a1.key = kU64) (hka2 : a2.key = kU64) (hka3 : a3.key = kU64)
    (hkb0 : b0.key = kU64) (hkb1 : b1.key = kU64) (hkb2 : b2.key = kU64) (hkb3 : b3.key = kU64)
    (a b : DigestBytes) (ha : ∀ x ∈ dbBytes a, x < 256) (hb : ∀ x ∈ dbBytes b, x < 256)
    {k : Nat} (hk : n + 1 ≤ k) :
    cOut.key = kDB ∧ uOut.key = kU64 ∧
      Fir.run P k g [dbValC cA a0 a1 a2 a3 a, dbValC cB b0 b1 b2 b3 b] =
        .ok (dbVal cOut uOut (StarkWire.v6MerkleCompress a b)) := by
  unfold checkB3MmcsFir at hchk
  split at hchk
  · cases hchk
  next fd hfd =>
  split at hchk
  next hps =>
    split at hchk
    · cases hchk
    next out T1 hR =>
    split at hchk
    · cases hchk
    next r T2 hsym =>
    have hall : ∀ x ∈ dbBytes a ++ dbBytes b, x < 256 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ha x h
      · exact hb x h
    let I := mmInsC cA a0 a1 a2 a3 cB b0 b1 b2 b3 a b
    have hbyte := mm_byte_denC (kD := kDB) (kU := kU64) (cA := cA) (a0 := a0) (a1 := a1)
      (a2 := a2) (a3 := a3) (cB := cB) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) hall
    have hbytes : List.Forall₂ (NDen (mmInitTab kDB kU64) I) (List.range' 0 64)
        (dbBytes a ++ dbBytes b) := by
      have := forall₂_range' (R := NDen (mmInitTab kDB kU64) I)
        (dbBytes a ++ dbBytes b) 0 fun i hi => by
          rw [Nat.zero_add]
          exact hbyte i (by simpa [dbBytes, u64List] using hi)
      exact this
    have hu : ∀ (i j : Nat) (c : CtorInfo) (u : U64Bytes), c.key = kU64 →
        (mmInitTab kDB kU64)[i]? = some (.param j kU64 (ids8 (8 * (j - 2)))) →
        I[j]? = some (u64Val c u) →
        List.Forall₂ (NDen (mmInitTab kDB kU64) I) (ids8 (8 * (j - 2))) (u64List u) →
        Den (mmInitTab kDB kU64) I i (u64Val c u) :=
      fun _ _ _ _ hkc hT hI hf => den_param hT hI hkc (List.forall₂_map_right_iff.mpr hf)
    have hpa : Den (mmInitTab kDB kU64) I 72 (dbValC cA a0 a1 a2 a3 a) :=
      den_param rfl rfl hkA
        (.cons (hu 64 2 a0 a.d0 hka0 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 65 3 a1 a.d1 hka1 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 66 4 a2 a.d2 hka2 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 67 5 a3 a.d3 hka3 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)))) .nil))))
    have hpb : Den (mmInitTab kDB kU64) I 73 (dbValC cB b0 b1 b2 b3 b) :=
      den_param rfl rfl hkB
        (.cons (hu 68 6 b0 b.d0 hkb0 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 69 7 b1 b.d1 hkb1 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 70 8 b2 b.d2 hkb2 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide))))
        (.cons (hu 71 9 b3 b.d3 hkb3 rfl rfl (forall₂_ids8 (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)) (hbyte _ (by decide)) (hbyte _ (by decide))
          (hbyte _ (by decide)))) .nil))))
    obtain ⟨e1, hout⟩ := refMmcsIn_sound (a := a) (b := b) hR hbytes rfl
    obtain ⟨kk, rfl⟩ : ∃ kk, k = kk + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e2, v, hv, hdv⟩ := symCode_sound P I S n _ fd.body T1 T2 r hsym kk
      (Fir.bindAll .leaf (fd.params.map (·.1))
        [dbValC cA a0 a1 a2 a3 a, dbValC cB b0 b1 b2 b3 b]) [] (by omega)
      (EnvRel.bindAll (EnvRel.empty T1 _) (.cons (hpa.ext e1) (.cons (hpb.ext e1) .nil)))
    obtain ⟨hk1, hk2, rfl⟩ := mmCheckOut_sound hchk (hout.ext e2) hdv
    refine ⟨hk1, hk2, ?_⟩
    have hlen : [dbValC cA a0 a1 a2 a3 a, dbValC cB b0 b1 b2 b3 b].length = fd.params.length := by
      rw [hps]; rfl
    unfold Fir.run
    rw [evalCall_unfold hfd hlen, v6MerkleCompress_eq]
    exact hv
  · cases hchk

/--
info: 'IxCC.AiurBackend.FirSym.checkB3MmcsFir_soundC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkB3MmcsFir_soundC

/--
info: 'IxCC.AiurBackend.FirSym.checkB3MmcsFir_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkB3MmcsFir_sound

end IxCC.AiurBackend.FirSym
