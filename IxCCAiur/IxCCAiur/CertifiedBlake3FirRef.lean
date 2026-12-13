import IxCCAiur.CertifiedBlake3FirSym
import IxCCAiur.Compression.StarkWire

/-! # Reference node graph of `StarkWire.blake3Compress`

The BLAKE3 compression built into a symbolic table (`FirSym`) with the operations compiled code
uses: `UInt32` addition, `xor`, `or` and the two shifts by literal amounts, through `symPrim` and
`intern`. `refCompress_sound` states that the output nodes denote the words of
`StarkWire.blake3Compress` on the words the input nodes denote.

The circuit is a straight-line program (`Instr`) over a register file of node ids. Its node-level
run (`runInstrs`) and its `UInt32` meaning (`pureInstrs`) are related once and for all by
`runInstrs_sound`; the quarter-round `G` is a macro instruction whose meaning is
`StarkWire.blake3G`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.FirSym

open IxCC IxCC.Fir
open StarkWire (Digest32 Block16 State16 QuarterOut)

/-- The FIR value of a word. -/
def wv (x : UInt32) : Val := .lit (.nat x.toNat)

/-- Node ids `ids` denote the words `ws`. -/
def WDen (T : Tab) (ins : List Val) (ids : List Nat) (ws : List UInt32) : Prop :=
  List.Forall₂ (fun i w => Den T ins i (wv w)) ids ws

theorem WDen.ext {T T' : Tab} {ins : List Val} {ids : List Nat} {ws : List UInt32}
    (h : WDen T ins ids ws) (hx : Ext T T') : WDen T' ins ids ws :=
  h.imp fun {_ _} hd => hd.ext hx

theorem WDen.append {T : Tab} {ins : List Val} {ids ids' : List Nat} {ws ws' : List UInt32}
    (h : WDen T ins ids ws) (h' : WDen T ins ids' ws') : WDen T ins (ids ++ ids') (ws ++ ws') :=
  List.rel_append h h'

theorem WDen.getD {T : Tab} {ins : List Val} {ids : List Nat} {ws : List UInt32}
    (h : WDen T ins ids ws) {i : Nat} {a : Nat} (hi : ids[i]? = some a) :
    Den T ins a (wv (ws[i]?.getD 0)) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hlt' : i < ws.length := by rw [← h.length_eq]; exact hlt
  rw [List.getElem?_eq_getElem hlt']
  exact h.get hlt hlt'

/-! ## Word operations on nodes -/

/-- The `UInt32` operation of an accepted binary word operation. -/
def opU32 : Src.WordOp → UInt32 → UInt32 → UInt32
  | .add, x, y => UInt32.add x y
  | .xor, x, y => UInt32.xor x y
  | .lor, x, y => UInt32.lor x y
  | .shiftLeft, x, y => UInt32.shiftLeft x y
  | .shiftRight, x, y => UInt32.shiftRight x y
  | _, _, _ => 0

/-- The binary word operations of the circuit. -/
def opOk : Src.WordOp → Bool
  | .add | .xor | .lor | .shiftLeft | .shiftRight => true
  | _ => false

theorem opU32_eval {op : Src.WordOp} (hop : opOk op = true) (x y : UInt32) :
    (Src.WordOp.eval .w32 op x.toNat y.toNat).val = (opU32 op x y).toNat := by
  cases op <;> simp [opOk] at hop <;>
    simp only [Src.WordOp.eval, Src.WordResult.val, opU32, Src.Width.size, Src.Width.bits]
  · rw [show UInt32.add x y = x + y from rfl, UInt32.toNat_add]
  · rw [show UInt32.lor x y = x ||| y from rfl, UInt32.toNat_or]
  · rw [show UInt32.xor x y = x ^^^ y from rfl, UInt32.toNat_xor]
  · rw [show UInt32.shiftLeft x y = x <<< y from rfl, UInt32.toNat_shiftLeft]
  · rw [show UInt32.shiftRight x y = x >>> y from rfl, UInt32.toNat_shiftRight]

/-- An existing binary Nat primitive in the compiled DAG. -/
private def binaryNode (T : Tab) (op : Lam.Prim) (a b : Nat) : Option Nat :=
  findNode T (.prim op [a, b]) 0

private def reducedWord (T : Tab) (raw : Option Nat) : Option Nat := do
  let i ← raw
  let modulus ← findNode T (.lit (2 ^ 32)) 0
  binaryNode T .natMod i modulus

/-- Nat shifts use the unmasked amount, while UInt32 shifts mask to five bits. -/
private def smallShift (T : Tab) (i : Nat) : Bool :=
  match T[i]? with
  | some (.lit n) => decide (n < 32)
  | _ => false

private def natWordNode (T : Tab) (op : Src.WordOp) (a b : Nat) : Option Nat :=
  match op with
  | .add => reducedWord T (binaryNode T .natAdd a b)
  | .xor => binaryNode T .natXor a b
  | .lor => binaryNode T .natLor a b
  | .shiftLeft => if smallShift T b then reducedWord T (binaryNode T .natShl a b) else none
  | .shiftRight => if smallShift T b then binaryNode T .natShr a b else none
  | _ => none

private def shiftReference (n : Nat) : Tab :=
  [.inp 0 (2 ^ 32), .lit n, .prim .natShl [0, 1], .lit (2 ^ 32), .prim .natMod [2, 3]]

#guard natWordNode (shiftReference 31) .shiftLeft 0 1 == some 4
#guard (natWordNode (shiftReference 32) .shiftLeft 0 1).isNone
#guard (natWordNode ((shiftReference 31).take 3) .shiftLeft 0 1).isNone

private theorem binaryNode_den {T : Tab} {ins : List Val} {op : Lam.Prim} {a b i x y n : Nat}
    (found : binaryNode T op a b = some i)
    (ha : Den T ins a (.lit (.nat x))) (hb : Den T ins b (.lit (.nat y)))
    (sem : op.sem [x, y] = some (.nat n)) : Den T ins i (.lit (.nat n)) :=
  den_prim (by simpa using (findNode_spec found).2)
    (ns := [x, y]) (.cons ha (.cons hb .nil)) sem

private theorem reducedWord_den {T : Tab} {ins : List Val} {raw : Option Nat} {r n : Nat}
    (found : reducedWord T raw = some r)
    (value : ∀ i, raw = some i → Den T ins i (.lit (.nat n))) :
    Den T ins r (.lit (.nat (n % 2 ^ 32))) := by
  cases hraw : raw with
  | none => simp [reducedWord, hraw] at found
  | some i =>
    cases hmod : findNode T (.lit (2 ^ 32)) 0 with
    | none => simp [reducedWord, hraw, hmod] at found
    | some m =>
      have hm : Den T ins m (.lit (.nat (2 ^ 32))) :=
        den_lit (by simpa using (findNode_spec hmod).2)
      exact binaryNode_den (by simpa [reducedWord, hraw, hmod] using found) (value i hraw) hm rfl

private theorem smallShift_lt {T : Tab} {ins : List Val} {i : Nat} {y : UInt32}
    (small : smallShift T i = true) (value : Den T ins i (wv y)) : y.toNat < 32 := by
  unfold smallShift at small
  split at small
  next n h =>
    have eq : y.toNat = n := by simpa [wv] using den_lit_inv h value
    rw [eq]
    exact of_decide_eq_true small
  next => contradiction

private theorem natWordNode_den {T : Tab} {ins : List Val} {op : Src.WordOp} {a b i : Nat}
    {x y : UInt32} (ok : opOk op = true) (found : natWordNode T op a b = some i)
    (ha : Den T ins a (wv x)) (hb : Den T ins b (wv y)) :
    Den T ins i (wv (opU32 op x y)) := by
  cases op <;> simp [opOk] at ok
  case add =>
    change Den T ins i (.lit (.nat (x + y).toNat))
    rw [UInt32.toNat_add]
    exact reducedWord_den found (fun _ h => binaryNode_den h ha hb rfl)
  case lor =>
    change Den T ins i (.lit (.nat (x ||| y).toNat))
    rw [UInt32.toNat_or]
    exact binaryNode_den found ha hb rfl
  case xor =>
    change Den T ins i (.lit (.nat (x ^^^ y).toNat))
    rw [UInt32.toNat_xor]
    exact binaryNode_den found ha hb rfl
  case shiftLeft =>
    change Den T ins i (.lit (.nat (x <<< y).toNat))
    simp only [natWordNode] at found
    split at found
    next small =>
      rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt (smallShift_lt small hb), Nat.shiftLeft_eq]
      exact reducedWord_den found (fun _ h => binaryNode_den h ha hb rfl)
    next => contradiction
  case shiftRight =>
    change Den T ins i (.lit (.nat (x >>> y).toNat))
    simp only [natWordNode] at found
    split at found
    next small =>
      rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt (smallShift_lt small hb), Nat.shiftRight_eq_div_pow]
      apply binaryNode_den found ha hb
      change some (Src.PrimResult.nat (if x.toNat.log2 < y.toNat then 0 else x.toNat / 2 ^ y.toNat)) = _
      by_cases zero : x.toNat = 0
      · simp [zero]
      by_cases limit : x.toNat.log2 < y.toNat
      · simp [limit, Nat.div_eq_of_lt ((Nat.log2_lt zero).mp limit)]
      · simp [limit]
    next => contradiction

/-- Reuse the modular Nat lowering when its exact nodes are present. Otherwise build the
direct word primitive. Both cases denote the same UInt32 operation. -/
def wop (op : Src.WordOp) (a b : Nat) (T : Tab) : Option (Nat × Tab) :=
  match natWordNode T op a b with
  | some i => some (i, T)
  | none => symPrim T (.word .w32 op) [a, b]

theorem wop_sound {T T' : Tab} {ins : List Val} {op : Src.WordOp} (hop : opOk op = true)
    {a b r : Nat} {x y : UInt32} (h : wop op a b T = some (r, T'))
    (ha : Den T ins a (wv x)) (hb : Den T ins b (wv y)) :
    Ext T T' ∧ Den T' ins r (wv (opU32 op x y)) := by
  unfold wop at h
  split at h
  next i found =>
    cases h
    exact ⟨Ext.refl _, natWordNode_den hop found ha hb⟩
  next =>
    obtain ⟨hx, ns, n, hns, hsem, hd⟩ := symPrim_sound h (.cons ha (.cons hb .nil))
    refine ⟨hx, ?_⟩
    match ns, hns with
    | [x', y'], hns =>
      simp only [wv, List.map_cons, List.map_nil, List.cons.injEq, Val.lit.injEq,
        Lam.Lit.nat.injEq, and_true] at hns
      obtain ⟨rfl, rfl⟩ := hns
      have hx32 : x.toNat < Src.Width.size .w32 := x.toNat_lt
      have hy32 : y.toNat < Src.Width.size .w32 := y.toNat_lt
      have har : op.arity = 2 := by cases op <;> simp [opOk] at hop <;> rfl
      have hdec : op.isDecision = false := by cases op <;> simp [opOk] at hop <;> rfl
      simp only [Lam.Prim.sem, Lam.wordSem, har, hdec, bne_self_eq_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, hx32, hy32, decide_true, Bool.and_self,
        Option.some.injEq, Src.PrimResult.nat.injEq] at hsem
      subst hsem
      rw [opU32_eval hop] at hd
      exact hd

/-! ## Straight-line programs over node registers -/

/-- A basic instruction: a binary word operation on registers `i`, `j`, or a literal word. -/
inductive BInstr where
  | w (op : Src.WordOp) (i j : Nat)
  | lit (n : Nat)

def BInstr.ok : BInstr → Bool
  | .w op _ _ => opOk op
  | .lit n => decide (n < 2 ^ 32)

/-- Node-level run of basic instructions, appending one register per instruction. -/
def runB : List BInstr → List Nat → Tab → Option (List Nat × Tab)
  | [], regs, T => some (regs, T)
  | .w op i j :: rest, regs, T =>
    match regs[i]?, regs[j]? with
    | some a, some b =>
      match wop op a b T with
      | some (r, T') => runB rest (regs ++ [r]) T'
      | none => none
    | _, _ => none
  | .lit n :: rest, regs, T =>
    match intern T (.lit n) with
    | (r, T') => runB rest (regs ++ [r]) T'

/-- `UInt32` meaning of basic instructions. -/
def pureB : List BInstr → List UInt32 → List UInt32
  | [], ws => ws
  | .w op i j :: rest, ws => pureB rest (ws ++ [opU32 op (ws[i]?.getD 0) (ws[j]?.getD 0)])
  | .lit n :: rest, ws => pureB rest (ws ++ [UInt32.ofNat n])

theorem runB_sound {ins : List Val} :
    ∀ (prog : List BInstr) {regs regs' : List Nat} {T T' : Tab} {ws : List UInt32},
      prog.all BInstr.ok = true → runB prog regs T = some (regs', T') → WDen T ins regs ws →
      Ext T T' ∧ WDen T' ins regs' (pureB prog ws)
  | [], regs, regs', T, T', ws, _, h, hw => by
    simp only [runB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Ext.refl T, hw⟩
  | .w op i j :: rest, regs, regs', T, T', ws, hok, h, hw => by
    simp only [List.all_cons, Bool.and_eq_true, BInstr.ok] at hok
    simp only [runB] at h
    split at h
    · next a b ha hb =>
      split at h
      · next r T1 hr =>
        obtain ⟨hx1, hd⟩ := wop_sound hok.1 hr (hw.getD ha) (hw.getD hb)
        obtain ⟨hx2, hrest⟩ := runB_sound rest hok.2 h
          ((hw.ext hx1).append (.cons hd .nil))
        exact ⟨hx1.trans hx2, hrest⟩
      · cases h
    · cases h
  | .lit n :: rest, regs, regs', T, T', ws, hok, h, hw => by
    simp only [List.all_cons, Bool.and_eq_true, BInstr.ok, decide_eq_true_eq] at hok
    simp only [runB] at h
    obtain ⟨hget, hext⟩ := intern_spec (T := T) (nd := .lit n)
    have hd : Den (intern T (.lit n)).2 ins (intern T (.lit n)).1 (wv (UInt32.ofNat n)) := by
      have := den_lit (ins := ins) hget
      simpa [wv, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hok.1] using this
    obtain ⟨hx2, hrest⟩ := runB_sound rest hok.2 h ((hw.ext hext).append (.cons hd .nil))
    exact ⟨hext.trans hx2, hrest⟩

/-! ## The quarter-round `G` -/

/-- `StarkWire.blake3G` on registers `0 … 5` = `a b c d mx my`; outputs at `25, 34, 30, 29`. -/
def progG : List BInstr :=
  [.lit 16, .lit 12, .lit 20, .lit 8, .lit 24, .lit 7, .lit 25,
   .w .add 0 1, .w .add 13 4, .w .xor 3 14,
   .w .shiftRight 15 6, .w .shiftLeft 15 6, .w .lor 16 17,
   .w .add 2 18, .w .xor 1 19,
   .w .shiftRight 20 7, .w .shiftLeft 20 8, .w .lor 21 22,
   .w .add 14 23, .w .add 24 5, .w .xor 18 25,
   .w .shiftRight 26 9, .w .shiftLeft 26 10, .w .lor 27 28,
   .w .add 19 29, .w .xor 23 30,
   .w .shiftRight 31 11, .w .shiftLeft 31 12, .w .lor 32 33]

theorem progG_ok : progG.all BInstr.ok = true := by decide

theorem pureB_progG (a b c d mx my : UInt32) :
    let r := pureB progG [a, b, c, d, mx, my]
    r[25]?.getD 0 = (StarkWire.blake3G a b c d mx my).a ∧
    r[34]?.getD 0 = (StarkWire.blake3G a b c d mx my).b ∧
    r[30]?.getD 0 = (StarkWire.blake3G a b c d mx my).c ∧
    r[29]?.getD 0 = (StarkWire.blake3G a b c d mx my).d := by
  simp [pureB, progG, opU32, StarkWire.blake3G]

/-- `G` on six nodes: the four output nodes. -/
def refG (a b c d mx my : Nat) (T : Tab) : Option (List Nat × Tab) :=
  match runB progG [a, b, c, d, mx, my] T with
  | some (regs, T') =>
    match regs[25]?, regs[34]?, regs[30]?, regs[29]? with
    | some oa, some ob, some oc, some od => some ([oa, ob, oc, od], T')
    | _, _, _, _ => none
  | none => none

/-- The four words of a quarter-round output. -/
def qList (q : QuarterOut) : List UInt32 := [q.a, q.b, q.c, q.d]

theorem refG_sound {T T' : Tab} {ins : List Val} {a b c d mx my : Nat} {out : List Nat}
    {xa xb xc xd xmx xmy : UInt32} (h : refG a b c d mx my T = some (out, T'))
    (hin : WDen T ins [a, b, c, d, mx, my] [xa, xb, xc, xd, xmx, xmy]) :
    Ext T T' ∧ WDen T' ins out (qList (StarkWire.blake3G xa xb xc xd xmx xmy)) := by
  unfold refG at h
  split at h
  · next regs T1 hrun =>
    split at h
    · next oa ob oc od h25 h34 h30 h29 =>
      cases h
      obtain ⟨hx, hw⟩ := runB_sound (ins := ins) progG progG_ok hrun hin
      obtain ⟨e25, e34, e30, e29⟩ := pureB_progG xa xb xc xd xmx xmy
      refine ⟨hx, .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))⟩
      · have := hw.getD h25; rwa [e25] at this
      · have := hw.getD h34; rwa [e34] at this
      · have := hw.getD h30; rwa [e30] at this
      · have := hw.getD h29; rwa [e29] at this
    · cases h
  · cases h

/-! ## Rounds and the compression -/

/-- The sixteen words of a state. -/
def sList (s : State16) : List UInt32 :=
  [s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]

/-- The sixteen words of a block. -/
def bList (m : Block16) : List UInt32 :=
  [m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
   m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]

/-- The eight words of a digest. -/
def dList (d : Digest32) : List UInt32 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- Read a node id list at a position (`0` past the end). -/
def at! (l : List Nat) (i : Nat) : Nat := l[i]?.getD 0

/-- One quarter-round step of `refRound`: `G` on positions of the state and message lists. -/
def gStep (s m : List Nat) (ia ib ic id_ jx jy : Nat) (T : Tab) : Option (List Nat × Tab) :=
  refG (at! s ia) (at! s ib) (at! s ic) (at! s id_) (at! m jx) (at! m jy) T

/-- One BLAKE3 round on node ids: state `s` (16 ids) and message `m` (16 ids). -/
def refRound (s m : List Nat) (T : Tab) : Option (List Nat × Tab) :=
  match gStep s m 0 4 8 12 0 1 T with
  | none => none
  | some (c0, T) =>
  match gStep s m 1 5 9 13 2 3 T with
  | none => none
  | some (c1, T) =>
  match gStep s m 2 6 10 14 4 5 T with
  | none => none
  | some (c2, T) =>
  match gStep s m 3 7 11 15 6 7 T with
  | none => none
  | some (c3, T) =>
  match refG (at! c0 0) (at! c1 1) (at! c2 2) (at! c3 3) (at! m 8) (at! m 9) T with
  | none => none
  | some (d0, T) =>
  match refG (at! c1 0) (at! c2 1) (at! c3 2) (at! c0 3) (at! m 10) (at! m 11) T with
  | none => none
  | some (d1, T) =>
  match refG (at! c2 0) (at! c3 1) (at! c0 2) (at! c1 3) (at! m 12) (at! m 13) T with
  | none => none
  | some (d2, T) =>
  match refG (at! c3 0) (at! c0 1) (at! c1 2) (at! c2 3) (at! m 14) (at! m 15) T with
  | none => none
  | some (d3, T) =>
  some ([at! d0 0, at! d1 0, at! d2 0, at! d3 0,
         at! d3 1, at! d0 1, at! d1 1, at! d2 1,
         at! d2 2, at! d3 2, at! d0 2, at! d1 2,
         at! d1 3, at! d2 3, at! d3 3, at! d0 3], T)

theorem WDen.at {T : Tab} {ins : List Val} {ids : List Nat} {ws : List UInt32}
    (h : WDen T ins ids ws) {i : Nat} (hi : i < ids.length) :
    Den T ins (at! ids i) (wv (ws[i]?.getD 0)) :=
  h.getD (by simp [at!, List.getElem?_eq_getElem hi])

theorem WDen.length {T : Tab} {ins : List Val} {ids : List Nat} {ws : List UInt32}
    (h : WDen T ins ids ws) : ids.length = ws.length := h.length_eq

/-- Six denotations make a `WDen` of the six. -/
theorem wden6 {T : Tab} {ins : List Val} {a b c d e f : Nat} {xa xb xc xd xe xf : UInt32}
    (ha : Den T ins a (wv xa)) (hb : Den T ins b (wv xb)) (hc : Den T ins c (wv xc))
    (hd : Den T ins d (wv xd)) (he : Den T ins e (wv xe)) (hf : Den T ins f (wv xf)) :
    WDen T ins [a, b, c, d, e, f] [xa, xb, xc, xd, xe, xf] :=
  .cons ha (.cons hb (.cons hc (.cons hd (.cons he (.cons hf .nil)))))

theorem refRound_sound {T T' : Tab} {ins : List Val} {s m out : List Nat}
    {sv : State16} {mv : Block16} (h : refRound s m T = some (out, T'))
    (hs : WDen T ins s (sList sv)) (hm : WDen T ins m (bList mv)) :
    Ext T T' ∧ WDen T' ins out (sList (StarkWire.blake3Round sv mv)) := by
  have hsl : s.length = 16 := by rw [hs.length]; rfl
  have hml : m.length = 16 := by rw [hm.length]; rfl
  unfold refRound at h
  split at h; · cases h
  next c0 T1 h0 =>
  split at h; · cases h
  next c1 T2 h1 =>
  split at h; · cases h
  next c2 T3 h2 =>
  split at h; · cases h
  next c3 T4 h3 =>
  split at h; · cases h
  next d0 T5 h4 =>
  split at h; · cases h
  next d1 T6 h5 =>
  split at h; · cases h
  next d2 T7 h6 =>
  split at h; · cases h
  next d3 T8 h7 =>
  cases h
  -- column steps
  obtain ⟨x1, g0⟩ := refG_sound h0 (wden6 (hs.at (by omega)) (hs.at (by omega))
    (hs.at (by omega)) (hs.at (by omega)) (hm.at (by omega)) (hm.at (by omega)))
  have hs1 := hs.ext x1; have hm1 := hm.ext x1
  obtain ⟨x2, g1⟩ := refG_sound h1 (wden6 (hs1.at (by omega)) (hs1.at (by omega))
    (hs1.at (by omega)) (hs1.at (by omega)) (hm1.at (by omega)) (hm1.at (by omega)))
  have hs2 := hs1.ext x2; have hm2 := hm1.ext x2; have g0' := g0.ext x2
  obtain ⟨x3, g2⟩ := refG_sound h2 (wden6 (hs2.at (by omega)) (hs2.at (by omega))
    (hs2.at (by omega)) (hs2.at (by omega)) (hm2.at (by omega)) (hm2.at (by omega)))
  have hs3 := hs2.ext x3; have hm3 := hm2.ext x3
  have g0'' := g0'.ext x3; have g1' := g1.ext x3
  obtain ⟨x4, g3⟩ := refG_sound h3 (wden6 (hs3.at (by omega)) (hs3.at (by omega))
    (hs3.at (by omega)) (hs3.at (by omega)) (hm3.at (by omega)) (hm3.at (by omega)))
  have hm4 := hm3.ext x4
  have e0 := g0''.ext x4; have e1 := g1'.ext x4; have e2 := g2.ext x4
  have l0 := e0.length; have l1 := e1.length; have l2 := e2.length; have l3 := g3.length
  simp only [qList, List.length_cons, List.length_nil] at l0 l1 l2 l3
  -- diagonal steps
  obtain ⟨x5, f0⟩ := refG_sound h4 (wden6 (e0.at (by omega)) (e1.at (by omega))
    (e2.at (by omega)) (g3.at (by omega)) (hm4.at (by omega)) (hm4.at (by omega)))
  have e0 := e0.ext x5; have e1 := e1.ext x5; have e2 := e2.ext x5; have e3 := g3.ext x5
  have hm5 := hm4.ext x5
  obtain ⟨x6, f1⟩ := refG_sound h5 (wden6 (e1.at (by omega)) (e2.at (by omega))
    (e3.at (by omega)) (e0.at (by omega)) (hm5.at (by omega)) (hm5.at (by omega)))
  have e0 := e0.ext x6; have e1 := e1.ext x6; have e2 := e2.ext x6; have e3 := e3.ext x6
  have hm6 := hm5.ext x6; have f0 := f0.ext x6
  obtain ⟨x7, f2⟩ := refG_sound h6 (wden6 (e2.at (by omega)) (e3.at (by omega))
    (e0.at (by omega)) (e1.at (by omega)) (hm6.at (by omega)) (hm6.at (by omega)))
  have e0 := e0.ext x7; have e1 := e1.ext x7; have e2 := e2.ext x7; have e3 := e3.ext x7
  have hm7 := hm6.ext x7; have f0 := f0.ext x7; have f1 := f1.ext x7
  obtain ⟨x8, f3⟩ := refG_sound h7 (wden6 (e3.at (by omega)) (e0.at (by omega))
    (e1.at (by omega)) (e2.at (by omega)) (hm7.at (by omega)) (hm7.at (by omega)))
  have f0 := f0.ext x8; have f1 := f1.ext x8; have f2 := f2.ext x8
  have k0 := f0.length; have k1 := f1.length; have k2 := f2.length; have k3 := f3.length
  simp only [qList, List.length_cons, List.length_nil] at k0 k1 k2 k3
  refine ⟨x1.trans (x2.trans (x3.trans (x4.trans (x5.trans (x6.trans (x7.trans x8)))))), ?_⟩
  refine .cons (f0.at (by omega)) (.cons (f1.at (by omega)) (.cons (f2.at (by omega))
    (.cons (f3.at (by omega)) (.cons (f3.at (by omega)) (.cons (f0.at (by omega))
    (.cons (f1.at (by omega)) (.cons (f2.at (by omega)) (.cons (f2.at (by omega))
    (.cons (f3.at (by omega)) (.cons (f0.at (by omega)) (.cons (f1.at (by omega))
    (.cons (f1.at (by omega)) (.cons (f2.at (by omega)) (.cons (f3.at (by omega))
    (.cons (f0.at (by omega)) .nil)))))))))))))))

/-- The message permutation on node ids (as `StarkWire.blake3Permute`). -/
def permIds (m : List Nat) : List Nat :=
  [at! m 2, at! m 6, at! m 3, at! m 10, at! m 7, at! m 0, at! m 4, at! m 13,
   at! m 1, at! m 11, at! m 12, at! m 5, at! m 9, at! m 14, at! m 15, at! m 8]

theorem permIds_sound {T : Tab} {ins : List Val} {m : List Nat} {mv : Block16}
    (hm : WDen T ins m (bList mv)) : WDen T ins (permIds m) (bList (StarkWire.blake3Permute mv)) := by
  have hml : m.length = 16 := by rw [hm.length]; rfl
  exact .cons (hm.at (by omega)) (.cons (hm.at (by omega)) (.cons (hm.at (by omega))
    (.cons (hm.at (by omega)) (.cons (hm.at (by omega)) (.cons (hm.at (by omega))
    (.cons (hm.at (by omega)) (.cons (hm.at (by omega)) (.cons (hm.at (by omega))
    (.cons (hm.at (by omega)) (.cons (hm.at (by omega)) (.cons (hm.at (by omega))
    (.cons (hm.at (by omega)) (.cons (hm.at (by omega)) (.cons (hm.at (by omega))
    (.cons (hm.at (by omega)) .nil)))))))))))))))

/-- The output words: `xor` of the two halves of the final state. -/
def refFinal (s : List Nat) (T : Tab) : Option (List Nat × Tab) :=
  runB [.w .xor 0 8, .w .xor 1 9, .w .xor 2 10, .w .xor 3 11,
        .w .xor 4 12, .w .xor 5 13, .w .xor 6 14, .w .xor 7 15] s T |>.bind fun (regs, T') =>
    some (regs.drop 16, T')

/-- Seven rounds from state `s` and message `m`, permuting the message between rounds. -/
def refRounds : Nat → List Nat → List Nat → Tab → Option (List Nat × Tab)
  | 0, s, m, T => refRound s m T
  | k + 1, s, m, T =>
    match refRound s m T with
    | some (s', T') => refRounds k s' (permIds m) T'
    | none => none

/-- `StarkWire.blake3Compress` on node ids: `cv` (8), `m` (16), and the four scalar nodes. -/
def refCompress (cv m : List Nat) (lo hi len fl : Nat) (T : Tab) : Option (List Nat × Tab) :=
  match intern T (.lit 0x6A09E667) with
  | (i0, T1) =>
  match intern T1 (.lit 0xBB67AE85) with
  | (i1, T2) =>
  match intern T2 (.lit 0x3C6EF372) with
  | (i2, T3) =>
  match intern T3 (.lit 0xA54FF53A) with
  | (i3, T4) =>
  match refRounds 6 (cv ++ [i0, i1, i2, i3, lo, hi, len, fl]) m T4 with
  | some (s, T') => refFinal s T'
  | none => none

theorem intern_eq_spec {T T' : Tab} {nd : SNode} {i : Nat} (h : intern T nd = (i, T')) :
    T'[i]? = some nd ∧ Ext T T' := by
  have := intern_spec (T := T) (nd := nd)
  rw [h] at this
  exact this

/-- The `UInt32` side of `refRounds`. -/
def pureRounds : Nat → State16 → Block16 → State16
  | 0, s, m => StarkWire.blake3Round s m
  | k + 1, s, m => pureRounds k (StarkWire.blake3Round s m) (StarkWire.blake3Permute m)

theorem refRounds_sound {ins : List Val} :
    ∀ (k : Nat) {T T' : Tab} {s m out : List Nat} {sv : State16} {mv : Block16},
      refRounds k s m T = some (out, T') → WDen T ins s (sList sv) → WDen T ins m (bList mv) →
      Ext T T' ∧ WDen T' ins out (sList (pureRounds k sv mv))
  | 0, T, T', s, m, out, sv, mv, h, hs, hm => refRound_sound h hs hm
  | k + 1, T, T', s, m, out, sv, mv, h, hs, hm => by
    simp only [refRounds] at h
    split at h
    · next s' T1 h1 =>
      obtain ⟨x1, hs'⟩ := refRound_sound h1 hs hm
      obtain ⟨x2, hout⟩ := refRounds_sound k h hs' (permIds_sound (hm.ext x1))
      exact ⟨x1.trans x2, hout⟩
    · cases h

theorem refFinal_sound {T T' : Tab} {ins : List Val} {s out : List Nat} {sv : State16}
    (h : refFinal s T = some (out, T')) (hs : WDen T ins s (sList sv)) :
    Ext T T' ∧ WDen T' ins out
      [UInt32.xor sv.v0 sv.v8, UInt32.xor sv.v1 sv.v9, UInt32.xor sv.v2 sv.v10,
       UInt32.xor sv.v3 sv.v11, UInt32.xor sv.v4 sv.v12, UInt32.xor sv.v5 sv.v13,
       UInt32.xor sv.v6 sv.v14, UInt32.xor sv.v7 sv.v15] := by
  unfold refFinal at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨regs, T1⟩, hrun, rfl, rfl⟩ := h
  obtain ⟨hx, hw⟩ := runB_sound (ins := ins) _ (by decide) hrun hs
  refine ⟨hx, ?_⟩
  have := List.forall₂_drop 16 hw
  simpa [WDen, pureB, sList, opU32] using this

theorem refCompress_sound {T T' : Tab} {ins : List Val} {cv m : List Nat} {lo hi len fl : Nat}
    {out : List Nat} {cvv : Digest32} {mv : Block16} {xlo xhi xlen xfl : UInt32}
    (h : refCompress cv m lo hi len fl T = some (out, T'))
    (hcv : WDen T ins cv (dList cvv)) (hm : WDen T ins m (bList mv))
    (hsc : WDen T ins [lo, hi, len, fl] [xlo, xhi, xlen, xfl]) :
    Ext T T' ∧
      WDen T' ins out (dList (StarkWire.blake3Compress cvv mv xlo xhi xlen xfl)) := by
  unfold refCompress at h
  split at h
  next i0 T1 h0 =>
  split at h
  next i1 T2 h1 =>
  split at h
  next i2 T3 h2 =>
  split at h
  next i3 T4 h3 =>
  obtain ⟨g0, x0⟩ := intern_eq_spec h0
  obtain ⟨g1, x1⟩ := intern_eq_spec h1
  obtain ⟨g2, x2⟩ := intern_eq_spec h2
  obtain ⟨g3, x3⟩ := intern_eq_spec h3
  split at h
  · next s T5 hr =>
    have x03 : Ext T T4 := x0.trans (x1.trans (x2.trans x3))
    have hiv : WDen T4 ins [i0, i1, i2, i3]
        [StarkWire.blake3IV.w0, StarkWire.blake3IV.w1, StarkWire.blake3IV.w2,
         StarkWire.blake3IV.w3] :=
      .cons ((den_lit g0).ext (x1.trans (x2.trans x3)))
        (.cons ((den_lit g1).ext (x2.trans x3)) (.cons ((den_lit g2).ext x3)
          (.cons (den_lit g3) .nil)))
    have hs0 : WDen T4 ins (cv ++ [i0, i1, i2, i3, lo, hi, len, fl])
        (sList { v0 := cvv.w0, v1 := cvv.w1, v2 := cvv.w2, v3 := cvv.w3
                 v4 := cvv.w4, v5 := cvv.w5, v6 := cvv.w6, v7 := cvv.w7
                 v8 := StarkWire.blake3IV.w0, v9 := StarkWire.blake3IV.w1
                 v10 := StarkWire.blake3IV.w2, v11 := StarkWire.blake3IV.w3
                 v12 := xlo, v13 := xhi, v14 := xlen, v15 := xfl }) :=
      (hcv.ext x03).append (hiv.append (hsc.ext x03))
    obtain ⟨x5, hs7⟩ := refRounds_sound 6 hr hs0 (hm.ext x03)
    obtain ⟨x6, hout⟩ := refFinal_sound h hs7
    exact ⟨x03.trans (x5.trans x6), hout⟩
  · cases h

end IxCC.AiurBackend.FirSym
