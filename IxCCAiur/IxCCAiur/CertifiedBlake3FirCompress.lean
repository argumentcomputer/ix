import IxCCAiur.CertifiedBlake3FirRef

/-! # Clocked FIR semantics of a compiled `StarkWire.blake3Compress`

`checkB3CompressFir P g kD kB n S` symbolically executes the compiled function `g` of `P` on
symbolic inputs (a `Digest32` with constructor key `kD`, a `Block16` with key `kB`, and four
words), with call-depth budget `n` and step budget `S`, and compares its result with the
reference graph `refCompress`. On success it returns the output constructor, and
`checkB3CompressFir_sound` gives, for every input,

  `Fir.run P k g [cv, m, lo, hi, len, fl] = .ok (digest of StarkWire.blake3Compress …)`

at every clock `k ≥ n + 1`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IxCC.AiurBackend.FirSym

open IxCC IxCC.Fir
open StarkWire (Digest32 Block16)

/-- The FIR value of a `Digest32` with constructor `c`. -/
def digestVal (c : CtorInfo) (d : Digest32) : Val := .ctor c ((dList d).map wv)

/-- The FIR value of a `Block16` with constructor `c`. -/
def blockVal (c : CtorInfo) (m : Block16) : Val := .ctor c ((bList m).map wv)

/-- Node ids of the chaining-value words, the message words, and the inputs. -/
def b3CvIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
def b3MIds : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def b3ParamIds : List Nat := [24, 25, 26, 27, 28, 29]

/-- Input `j`, a word below `2^32`. -/
abbrev w32In (j : Nat) : SNode := .inp j (2 ^ 32)

/-- The initial table: the 24 words of `cv` and `m` (inputs `6 … 29`), the two structure
parameters (inputs `0`, `1`) and the four scalar parameters (inputs `2 … 5`). -/
def b3InitTab (kD kB : Key.CtorKey) : Tab :=
  [w32In 6, w32In 7, w32In 8, w32In 9, w32In 10, w32In 11, w32In 12, w32In 13,
   w32In 14, w32In 15, w32In 16, w32In 17, w32In 18, w32In 19, w32In 20, w32In 21,
   w32In 22, w32In 23, w32In 24, w32In 25, w32In 26, w32In 27, w32In 28, w32In 29,
   .param 0 kD b3CvIds, .param 1 kB b3MIds, w32In 2, w32In 3, w32In 4, w32In 5]

/-- The inputs: the six parameter values, then the 24 words. -/
def b3Ins (c1 c2 : CtorInfo) (cv : Digest32) (m : Block16) (lo hi len fl : UInt32) : List Val :=
  [digestVal c1 cv, blockVal c2 m, wv lo, wv hi, wv len, wv fl] ++
    (dList cv ++ bList m).map wv

/-- The first replay builds the word reference. If the compiled body lowered those operations
to modular `Nat` primitives, replay against its completed table to reuse the existing nodes. -/
private def matchesOutput (T : Tab) (direct compiled : List Nat) : Bool :=
  direct == compiled ||
    match refCompress b3CvIds b3MIds 26 27 28 29 T with
    | some (ids, _) => ids == compiled
    | none => false

/-- **Checker** for a compiled `blake3Compress`: the output constructor on success. -/
def checkB3CompressFir (P : Program) (g : FunId) (kD kB : Key.CtorKey) (n S : Nat) :
    Option CtorInfo :=
  match P.fun? g with
  | none => none
  | some fd =>
    if fd.params.length = 6 then
      match refCompress b3CvIds b3MIds 26 27 28 29 (b3InitTab kD kB) with
      | none => none
      | some (out, T1) =>
        match symCode P n S (bindIds .leaf (fd.params.map (·.1)) b3ParamIds) fd.body T1 with
        | none => none
        | some (r, T2) =>
          match T2[r]? with
          | some (.ctor c ids) => if matchesOutput T2 out ids = true ∧ c.key = kD then some c else none
          | _ => none
    else none

theorem forall₂_den_func {T : Tab} {ins : List Val} :
    ∀ {ids : List Nat} {vs vs' : List Val},
      List.Forall₂ (Den T ins) ids vs → List.Forall₂ (Den T ins) ids vs' → vs = vs'
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [h1.func h2, forall₂_den_func t1 t2]

theorem WDen.toVals {T : Tab} {ins : List Val} {ids : List Nat} {ws : List UInt32}
    (h : WDen T ins ids ws) : List.Forall₂ (Den T ins) ids (ws.map wv) := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd ih

theorem checkB3CompressFir_sound {P : Program} {g : FunId} {kD kB : Key.CtorKey} {n S : Nat}
    {cOut : CtorInfo} (hchk : checkB3CompressFir P g kD kB n S = some cOut)
    {c1 c2 : CtorInfo} (hk1 : c1.key = kD) (hk2 : c2.key = kB)
    (cv : Digest32) (m : Block16) (lo hi len fl : UInt32) {k : Nat} (hk : n + 1 ≤ k) :
    cOut.key = kD ∧
      Fir.run P k g [digestVal c1 cv, blockVal c2 m, wv lo, wv hi, wv len, wv fl] =
        .ok (digestVal cOut (StarkWire.blake3Compress cv m lo hi len fl)) := by
  unfold checkB3CompressFir at hchk
  generalize hR : refCompress b3CvIds b3MIds 26 27 28 29 (b3InitTab kD kB) = R at hchk
  split at hchk
  · cases hchk
  next fd hfd =>
  split at hchk
  next hps =>
    split at hchk
    · cases hchk
    next _ out T1 =>
    split at hchk
    · cases hchk
    next r T2 hsym =>
    split at hchk
    next c ids hr =>
      split at hchk
      · next hc =>
        cases hchk
        obtain ⟨outputOk, hck⟩ := hc
        refine ⟨hck, ?_⟩
        let ins := b3Ins c1 c2 cv m lo hi len fl
        let T0 := b3InitTab kD kB
        have hw : ∀ (x : UInt32), x.toNat < 2 ^ 32 := fun x => x.toNat_lt
        have hcv : WDen T0 ins b3CvIds (dList cv) :=
          .cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _)) .nil)))))))
        have hm : WDen T0 ins b3MIds (bList m) :=
          .cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
            .nil)))))))))))))))
        have hsc : WDen T0 ins [26, 27, 28, 29] [lo, hi, len, fl] :=
          .cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _))
          (.cons (den_inp rfl rfl (hw _)) (.cons (den_inp rfl rfl (hw _)) .nil)))
        have hp0 : Den T0 ins 24 (digestVal c1 cv) := den_param rfl rfl hk1 hcv.toVals
        have hp1 : Den T0 ins 25 (blockVal c2 m) := den_param rfl rfl hk2 hm.toVals
        obtain ⟨e1, hout⟩ := refCompress_sound (cvv := cv) (mv := m) (xlo := lo) (xhi := hi) (xlen := len)
          (xfl := fl) hR hcv hm hsc
        have hparams : List.Forall₂ (Den T1 ins) b3ParamIds
            [digestVal c1 cv, blockVal c2 m, wv lo, wv hi, wv len, wv fl] := by
          have hsc1 := (hsc.ext e1).toVals
          exact .cons (hp0.ext e1) (.cons (hp1.ext e1) hsc1)
        obtain ⟨kk, rfl⟩ : ∃ kk, k = kk + 1 := ⟨k - 1, by omega⟩
        obtain ⟨e2, v, hv, hdv⟩ := symCode_sound P ins S n _ fd.body T1 T2 r hsym kk
          (Fir.bindAll .leaf (fd.params.map (·.1))
            [digestVal c1 cv, blockVal c2 m, wv lo, wv hi, wv len, wv fl]) [] (by omega)
          (EnvRel.bindAll (EnvRel.empty T1 ins) hparams)
        obtain ⟨vs, rfl, hvs⟩ := den_ctor_inv hr hdv
        have words : vs = (dList (StarkWire.blake3Compress cv m lo hi len fl)).map wv := by
          obtain same | lowered := Bool.or_eq_true_iff.mp outputOk
          · rw [← beq_iff_eq.mp same] at hvs
            exact forall₂_den_func hvs (hout.ext e2).toVals
          · cases hNat : refCompress b3CvIds b3MIds 26 27 28 29 T2 with
            | none => simp [hNat] at lowered
            | some result =>
              rcases result with ⟨ids', T3⟩
              have eq : ids' = ids := by simpa [hNat] using lowered
              obtain ⟨e3, hw⟩ := refCompress_sound hNat (hcv.ext (e1.trans e2))
                (hm.ext (e1.trans e2)) (hsc.ext (e1.trans e2))
              rw [eq] at hw
              exact forall₂_den_func (hvs.imp fun {_ _} hd => hd.ext e3) hw.toVals
        subst vs
        have hlen : [digestVal c1 cv, blockVal c2 m, wv lo, wv hi, wv len, wv fl].length =
            fd.params.length := by rw [hps]; rfl
        unfold Fir.run
        rw [evalCall_unfold hfd hlen]
        unfold digestVal
        exact hv
      · cases hchk
    · cases hchk
  · cases hchk

/-- info: 'IxCC.AiurBackend.FirSym.checkB3CompressFir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkB3CompressFir_sound

end IxCC.AiurBackend.FirSym
