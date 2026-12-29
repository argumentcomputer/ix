import IxCC.Lir.Opt.TraceCodec

/-!
# Round trip of the optimisation-trace codec

`decode_encode`: a trace whose symbolic expressions are nested no deeper than the decoder reads
(`Trace.fits`) decodes from its encoding as itself.

Every encoder appends to its output: `putX x out = out ++ enc putX x`. A decoder `d` reads `a` back
from `e` (`Reads d a e`) when, at the position where `e` starts, it returns `a` and the position
where `e` ends, whatever bytes precede and follow `e`. Reads compose along `>>=` by concatenating
the encodings, so each decoder is shown to read back its encoder's bytes field by field.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.TraceCodec

open IxCC.Lir (VReg Label Word Width Ext Base Addr Arg Cond BinOp Ovf LimbOp Rhs Stmt Edge Term
  Block)

/-! ## Reading back -/

/-- What an encoder appends to the empty output. -/
def enc {α : Type} (p : α → Put) (a : α) : ByteArray := p a .empty

/-- `d` reads `a` from the bytes `e`, wherever they sit. -/
def Reads {α : Type} (d : Dec α) (a : α) (e : ByteArray) : Prop :=
  ∀ out post : ByteArray, d (out ++ e ++ post) out.size = some (a, out.size + e.size)

theorem bind_apply {α β : Type} (d : Dec α) (k : α → Dec β) (bs : ByteArray) (pos : Nat) :
    (d >>= k) bs pos = match d bs pos with
      | some (a, p) => k a bs p
      | none => none := by
  show (do let (a, s) ← d bs pos; k a bs s) = _
  cases d bs pos with
  | none => rfl
  | some p => rfl

theorem Reads.bind {α β : Type} {d : Dec α} {k : α → Dec β} {a : α} {b : β} {e₁ e₂ : ByteArray}
    (h₁ : Reads d a e₁) (h₂ : Reads (k a) b e₂) : Reads (d >>= k) b (e₁ ++ e₂) := by
  intro out post
  have hbuf : out ++ (e₁ ++ e₂) ++ post = out ++ e₁ ++ (e₂ ++ post) := by
    simp only [ByteArray.append_assoc]
  rw [bind_apply, hbuf, h₁ out (e₂ ++ post)]
  have h := h₂ (out ++ e₁) post
  simp only [ByteArray.size_append, ByteArray.append_assoc] at h ⊢
  rw [h, Nat.add_assoc]

theorem Reads.pure {α : Type} (a : α) : Reads (Pure.pure a : Dec α) a .empty := by
  intro out post
  simp [ByteArray.append_empty, ByteArray.size_empty]
  rfl

theorem Reads.congr {α : Type} {d : Dec α} {a : α} {e e' : ByteArray} (h : Reads d a e)
    (he : e = e') : Reads d a e' := he ▸ h

theorem Reads.value {α : Type} {d : Dec α} {a b : α} {e : ByteArray} (h : Reads d a e)
    (hab : a = b) : Reads d b e := hab ▸ h

theorem Reads.map {α β : Type} {d : Dec α} {a : α} {e : ByteArray} (f : α → β)
    (h : Reads d a e) : Reads (f <$> d) (f a) e := by
  intro out post
  have := h out post
  show (d >>= fun x => Pure.pure (f x)) (out ++ e ++ post) out.size = _
  rw [bind_apply, this]
  rfl

/-! ## Bytes and naturals -/

theorem putByte_eq (b : UInt8) (out : ByteArray) : putByte b out = out ++ enc putByte b := by
  simp only [enc, putByte]
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.push]

theorem size_enc_putByte (b : UInt8) : (enc putByte b).size = 1 := rfl

theorem getByte_reads (b : UInt8) : Reads getByte b (enc putByte b) := by
  intro out post
  have hlt : out.size < (out ++ enc putByte b ++ post).size := by
    simp only [ByteArray.size_append, size_enc_putByte]; omega
  have hget : (out ++ enc putByte b ++ post)[out.size]'hlt = b := by
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
    rw [Array.getElem_append_left (by simp [ByteArray.size_data, size_enc_putByte] at hlt ⊢),
      Array.getElem_append_right (by simp)]
    simp [enc, putByte]
  simp only [getByte, hlt, dite_true, hget, size_enc_putByte]

theorem push_eq (out : ByteArray) (b : UInt8) : out.push b = out ++ enc putByte b :=
  putByte_eq b out

theorem putNat_eq (n : Nat) (out : ByteArray) : putNat n out = out ++ enc putNat n := by
  induction n using Nat.strongRecOn generalizing out with
  | _ n ih =>
    unfold enc
    by_cases h : n < 128
    · rw [putNat.eq_1 n out, putNat.eq_1 n .empty]
      simp only [h, ↓reduceDIte]
      rw [push_eq, push_eq, ByteArray.empty_append]
    · rw [putNat.eq_1 n out, putNat.eq_1 n .empty]
      simp only [h, ↓reduceDIte]
      rw [ih _ (by omega), ih _ (by omega), push_eq, push_eq .empty, ByteArray.empty_append,
        ByteArray.append_assoc]

theorem enc_putNat_small {n : Nat} (h : n < 128) : enc putNat n = enc putByte n.toUInt8 := by
  simp only [enc]; rw [putNat.eq_1]; simp only [h, ↓reduceDIte]; rfl

theorem enc_putNat_big {n : Nat} (h : ¬ n < 128) :
    enc putNat n = enc putByte (n % 128 + 128).toUInt8 ++ enc putNat (n / 128) := by
  simp only [enc]; rw [putNat.eq_1]; simp only [h, ↓reduceDIte]; rw [putNat_eq]; rfl

theorem size_enc_putNat_pos (n : Nat) : 0 < (enc putNat n).size := by
  by_cases h : n < 128
  · rw [enc_putNat_small h, size_enc_putByte]; omega
  · rw [enc_putNat_big h, ByteArray.size_append, size_enc_putByte]; omega

private theorem toNat_small {n : Nat} (h : n < 128) : n.toUInt8.toNat = n := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

private theorem toNat_digit (n : Nat) : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

theorem size_enc_putNat_le_of_lt : ∀ {k n : Nat}, 0 < k → n < 128 ^ k → (enc putNat n).size ≤ k
  | 0, _, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, n, _, hn => by
    have hlt : n < 128 := by simpa using hn
    rw [enc_putNat_small hlt, size_enc_putByte]
    exact Nat.le_refl 1
  | k + 2, n, _, hn => by
    by_cases h : n < 128
    · rw [enc_putNat_small h, size_enc_putByte]; omega
    · rw [enc_putNat_big h, ByteArray.size_append, size_enc_putByte]
      have hpow : 128 ^ (k + 2) = 128 * 128 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : n / 128 < 128 ^ (k + 1) := by omega
      have ih := size_enc_putNat_le_of_lt (k := k + 1) (n := n / 128) (by omega) hdiv
      omega

theorem getNatLoop_reads (n : Nat) : ∀ (fuel mul acc : Nat) (out post : ByteArray),
    (enc putNat n).size ≤ fuel → (mul = 1 ∨ n ≠ 0) →
    getNatLoop fuel mul acc (out ++ enc putNat n ++ post) out.size =
      some (acc + n * mul, out.size + (enc putNat n).size) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel mul acc out post hfuel hnz
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by have := size_enc_putNat_pos n; omega⟩
    by_cases h : n < 128
    · rw [enc_putNat_small h] at hfuel ⊢
      simp only [getNatLoop]
      rw [bind_apply, getByte_reads n.toUInt8 out post]
      have hb : n.toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, toNat_small h]; exact h
      have hz : ¬ (n.toUInt8 = 0 ∧ mul ≠ 1) := by
        rintro ⟨h0, h1⟩
        have : n = 0 := by
          have := congrArg UInt8.toNat h0; rw [toNat_small h] at this; simpa using this
        omega
      simp only [hb, hz, ite_true, ite_false, toNat_small h]
      rfl
    · rw [enc_putNat_big h] at hfuel ⊢
      simp only [getNatLoop]
      have hbuf : out ++ (enc putByte (n % 128 + 128).toUInt8 ++ enc putNat (n / 128)) ++ post =
          out ++ enc putByte (n % 128 + 128).toUInt8 ++ (enc putNat (n / 128) ++ post) := by
        simp only [ByteArray.append_assoc]
      rw [bind_apply, hbuf, getByte_reads _ out]
      have hb : ¬ (n % 128 + 128).toUInt8 < 128 := by
        rw [UInt8.lt_iff_toNat_lt, toNat_digit]; simp
      simp only [hb, ite_false, toNat_digit]
      have hsz : out.size + (enc putByte (n % 128 + 128).toUInt8).size =
          (out ++ enc putByte (n % 128 + 128).toUInt8).size := by
        rw [ByteArray.size_append]
      rw [hsz, ← ByteArray.append_assoc (a := out ++ enc putByte (n % 128 + 128).toUInt8)
        (b := enc putNat (n / 128)) (c := post),
        ih (n / 128) (by omega) f (mul * 128) (acc + (n % 128 + 128 - 128) * mul)
        (out ++ enc putByte (n % 128 + 128).toUInt8) post
        (by rw [ByteArray.size_append, size_enc_putByte] at hfuel; omega) (.inr (by omega))]
      simp only [ByteArray.size_append, size_enc_putByte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · have e : n * mul = (n % 128) * mul + (n / 128) * (mul * 128) := by
          calc n * mul = (128 * (n / 128) + n % 128) * mul := by rw [Nat.div_add_mod]
            _ = (n % 128) * mul + (n / 128) * (mul * 128) := by
              rw [Nat.add_mul, Nat.add_comm, Nat.mul_comm 128 (n / 128), Nat.mul_assoc,
                Nat.mul_comm 128 mul]
        rw [e, Nat.add_sub_cancel, Nat.add_assoc]
      · omega

theorem getNat_reads (n : Nat) (hn : natFits n = true) : Reads getNat n (enc putNat n) := by
  intro out post
  show (remaining >>= fun r => getNatLoop (min r (min maxNatBytes maxBigNatBytes)) 1 0) _ _ = _
  rw [bind_apply]
  simp only [remaining]
  have hle : (enc putNat n).size ≤ maxNatBytes :=
    size_enc_putNat_le_of_lt (by decide) (of_decide_eq_true hn)
  have hmin : (enc putNat n).size ≤ min ((out ++ enc putNat n ++ post).size - out.size)
      (min maxNatBytes maxBigNatBytes) := by
    have hcap : min maxNatBytes maxBigNatBytes = maxNatBytes := by decide
    rw [hcap]
    simp only [ByteArray.size_append]
    omega
  rw [getNatLoop_reads n _ 1 0 out post hmin (.inl rfl)]
  simp

theorem getNatBig_reads (n : Nat) (hn : bigNatFits n = true) : Reads getNatBig n (enc putNat n) := by
  intro out post
  show (remaining >>= fun r => getNatLoop (min r (min maxBigNatBytes maxBigNatBytes)) 1 0) _ _ = _
  rw [bind_apply]
  simp only [remaining]
  have hle : (enc putNat n).size ≤ maxBigNatBytes :=
    size_enc_putNat_le_of_lt (by decide) (of_decide_eq_true hn)
  have hmin : (enc putNat n).size ≤ min ((out ++ enc putNat n ++ post).size - out.size)
      (min maxBigNatBytes maxBigNatBytes) := by
    simp only [Nat.min_self, ByteArray.size_append]
    omega
  rw [getNatLoop_reads n _ 1 0 out post hmin (.inl rfl)]
  simp

theorem getNatSpec_reads (n : Nat) : Reads getNatSpec n (enc putNat n) := by
  intro out post
  show (remaining >>= fun r => getNatLoop r 1 0) _ _ = _
  rw [bind_apply]
  simp only [remaining]
  rw [getNatLoop_reads n _ 1 0 out post (by simp [ByteArray.size_append]; omega) (.inl rfl)]
  simp

theorem natFits_of_lt_2_64 {n : Nat} (h : n < 2 ^ 64) : natFits n = true := by
  simp only [natFits, decide_eq_true_eq]
  have h1 : 2 ^ 64 < natBound := by decide
  omega

theorem Reads.bind_pure {α β : Type} {d : Dec α} {f : α → β} {a : α} {e : ByteArray}
    (h : Reads d a e) : Reads (d >>= fun x => Pure.pure (f x)) (f a) e := by
  have := Reads.bind (k := fun x => (Pure.pure (f x) : Dec β)) h (Reads.pure (f a))
  rwa [ByteArray.append_empty] at this

/-- A decoder that reads a tag byte and returns a constant. -/
macro "tag_reads" : tactic => `(tactic|
  exact Reads.congr (Reads.bind (getByte_reads _) (by exact Reads.pure _)) ByteArray.append_empty)

theorem putWidth_eq (w : Width) (out : ByteArray) : putWidth w out = out ++ enc putWidth w := by
  cases w <;> exact putByte_eq _ out

theorem getWidth_reads (w : Width) : Reads getWidth w (enc putWidth w) := by
  cases w <;> tag_reads

theorem putCond_eq (c : Cond) (out : ByteArray) : putCond c out = out ++ enc putCond c :=
  putByte_eq _ out

theorem getCond_reads (c : Cond) : Reads getCond c (enc putCond c) := by
  cases c <;> tag_reads

/-! ## Every encoder appends -/

/-- `p` appends the same bytes to every output. -/
def Appends {α : Type} (p : α → Put) : Prop := ∀ a out, p a out = out ++ enc p a

theorem appends_putByte : Appends putByte := putByte_eq
theorem appends_putNat : Appends putNat := putNat_eq
theorem appends_putWidth : Appends putWidth := putWidth_eq
theorem appends_putCond : Appends putCond := putCond_eq

/-- Rewrites with the encoders' `Appends` facts to a right-nested concatenation. -/
macro "appends_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [ByteArray.empty_append, ByteArray.append_assoc, ByteArray.append_empty, $hs,*])

theorem appends_putInt : Appends putInt := fun _ out => putNat_eq _ out
theorem appends_putWord : Appends putWord := fun _ out => putNat_eq _ out
theorem appends_putBool : Appends putBool := fun _ out => putByte_eq _ out
theorem appends_putBinOp : Appends putBinOp := fun _ out => putByte_eq _ out
theorem appends_putExt : Appends putExt := by
  intro e out; cases e <;> exact putByte_eq _ out
theorem appends_putScale : Appends putScale := by
  intro e out; cases e <;> exact putByte_eq _ out
theorem appends_putOvf : Appends putOvf := by
  intro e out; cases e <;> exact putByte_eq _ out
theorem appends_putResource : Appends putResource := by
  intro e out; cases e <;> exact putByte_eq _ out

theorem appends_putSeq {α : Type} {f : α → Put} (hf : Appends f) : Appends (putSeq f) := by
  intro xs
  induction xs with
  | nil => intro out; simp [enc, putSeq, ByteArray.append_empty]
  | cons x xs ih =>
    intro out
    show putSeq f xs (f x out) = out ++ putSeq f xs (f x .empty)
    rw [ih, ih (f x .empty), hf x out, hf x .empty, ByteArray.empty_append,
      ByteArray.append_assoc]

theorem appends_putList {α : Type} {f : α → Put} (hf : Appends f) : Appends (putList f) := by
  intro xs out
  show putSeq f xs (putNat xs.length out) = out ++ putSeq f xs (putNat xs.length .empty)
  rw [appends_putSeq hf xs (putNat _ out), appends_putSeq hf xs (putNat _ .empty), putNat_eq,
    putNat_eq _ .empty, ByteArray.empty_append, ByteArray.append_assoc]

theorem appends_putOption {α : Type} {f : α → Put} (hf : Appends f) : Appends (putOption f) := by
  intro o out
  cases o with
  | none => exact putByte_eq _ out
  | some a =>
    show f a (putByte 1 out) = out ++ f a (putByte 1 .empty)
    rw [hf a (putByte 1 out), hf a (putByte 1 .empty), putByte_eq, putByte_eq _ .empty,
      ByteArray.empty_append, ByteArray.append_assoc]

theorem appends_putPair {α β : Type} {f : α → Put} {g : β → Put} (hf : Appends f)
    (hg : Appends g) : Appends (putPair f g) := by
  intro p out
  show g p.2 (f p.1 out) = out ++ g p.2 (f p.1 .empty)
  rw [hg _ (f p.1 out), hg _ (f p.1 .empty), hf, hf _ .empty, ByteArray.empty_append,
    ByteArray.append_assoc]

theorem appends_putBitsFrom (bs : Array Bool) (n : Nat) :
    ∀ (i : Nat) (out : ByteArray), putBitsFrom bs n i out = out ++ putBitsFrom bs n i .empty := by
  induction n with
  | zero => intro i out; simp [putBitsFrom, ByteArray.append_empty]
  | succ n ih =>
    intro i out
    simp only [putBitsFrom]
    rw [ih, ih _ (ByteArray.empty.push _), push_eq, push_eq .empty, ByteArray.empty_append,
      ByteArray.append_assoc]

theorem appends_putBits : Appends putBits := by
  intro bs out
  show putBitsFrom bs _ 0 (putNat bs.size out) = out ++ putBitsFrom bs _ 0 (putNat bs.size .empty)
  rw [appends_putBitsFrom, appends_putBitsFrom _ _ _ (putNat _ .empty), putNat_eq,
    putNat_eq _ .empty, ByteArray.empty_append, ByteArray.append_assoc]

theorem appends_putBase : Appends putBase := by
  intro b out
  cases b with
  | v x =>
    show putNat x (putByte 0 out) = out ++ putNat x (putByte 0 .empty)
    appends_simp [putNat_eq, putByte_eq]
  | ctx => exact putByte_eq _ out

theorem appends_putAddr : Appends putAddr := by
  intro m out
  show putInt _ (putOption _ _ (putOption _ _ out)) =
    out ++ putInt _ (putOption _ _ (putOption _ _ .empty))
  appends_simp [appends_putInt _, appends_putOption appends_putBase _,
    appends_putOption (appends_putPair appends_putNat appends_putScale) _]

theorem appends_putArg : Appends putArg := by
  intro a out
  cases a with
  | v x =>
    show putNat x (putByte 0 out) = out ++ putNat x (putByte 0 .empty)
    appends_simp [putNat_eq, putByte_eq]
  | imm w =>
    show putWord w (putByte 1 out) = out ++ putWord w (putByte 1 .empty)
    appends_simp [appends_putWord _, putByte_eq]

theorem appends_putArgs : Appends putArgs := appends_putSeq appends_putArg

theorem appends_putLimbOp : Appends putLimbOp := by
  intro x out
  cases x <;>
  · show putLimbOp _ out = out ++ putLimbOp _ .empty
    simp only [putLimbOp]
    appends_simp [putByte_eq, appends_putArgs _]

theorem appends_putRhs : Appends putRhs := by
  intro x out
  cases x <;>
  · show putRhs _ out = out ++ putRhs _ .empty
    simp only [putRhs]
    appends_simp [putByte_eq, putWidth_eq, putCond_eq, appends_putBinOp _, appends_putArgs _,
      appends_putArg _, appends_putAddr _, appends_putExt _]

theorem appends_putStmt : Appends putStmt := by
  intro x out
  cases x <;>
  · show putStmt _ out = out ++ putStmt _ .empty
    simp only [putStmt]
    appends_simp [putByte_eq, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
      appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
      appends_putList appends_putNat _]

theorem appends_putEdge : Appends putEdge := by
  intro x out
  show putEdge x out = out ++ putEdge x .empty
  simp only [putEdge]
  appends_simp [putNat_eq, appends_putList appends_putArg _]

theorem appends_putTerm : Appends putTerm := by
  intro x out
  cases x <;>
  · show putTerm _ out = out ++ putTerm _ .empty
    simp only [putTerm]
    appends_simp [putByte_eq, putNat_eq, putWidth_eq, putCond_eq, appends_putEdge _,
      appends_putArgs _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]

theorem appends_putBlock : Appends putBlock := by
  intro x out
  show putBlock x out = out ++ putBlock x .empty
  simp only [putBlock]
  appends_simp [appends_putBool _, appends_putTerm _, appends_putList appends_putStmt _,
    appends_putList appends_putNat _]

theorem appends_putSymExpr : Appends putSymExpr := by
  intro e
  induction e <;> intro out <;>
  · show putSymExpr _ out = out ++ putSymExpr _ .empty
    simp only [putSymExpr]
    simp only [*, ByteArray.empty_append, ByteArray.append_assoc, putByte_eq, putNat_eq,
      putWidth_eq, putCond_eq, appends_putBinOp _, appends_putWord _,
      appends_putExt _]

theorem appends_putPFact : Appends putPFact := by
  intro x out
  show putPFact x out = out ++ putPFact x .empty
  simp only [putPFact]
  appends_simp [appends_putBool _, appends_putSymExpr _, putWidth_eq, putCond_eq]

theorem appends_putMemFact : Appends putMemFact := by
  intro x out
  show putMemFact x out = out ++ putMemFact x .empty
  simp only [putMemFact]
  appends_simp [appends_putSymExpr _, putWidth_eq]

theorem appends_putRun {α : Type} {f : α → Put} (hf : Appends f) : Appends (putRun f) := by
  intro x out
  cases x <;>
  · show putRun f _ out = out ++ putRun f _ .empty
    simp only [putRun]
    appends_simp [putByte_eq, putNat_eq, hf _]

theorem appends_putBindRun : Appends putBindRun := by
  intro x out
  rcases x with ⟨s, n⟩ | ⟨y, e⟩
  · show putBindRun _ out = out ++ putBindRun _ .empty
    simp only [putBindRun]
    appends_simp [putByte_eq, putNat_eq]
  · show putBindRun _ out = out ++ putBindRun _ .empty
    simp only [putBindRun]
    split <;> appends_simp [putByte_eq, putNat_eq, appends_putSymExpr _]

theorem appends_putInvCode : Appends putInvCode := by
  intro x out
  show putInvCode x out = out ++ putInvCode x .empty
  simp only [putInvCode]
  appends_simp [appends_putOption appends_putNat _,
    appends_putList (appends_putRun appends_putNat) _, appends_putList appends_putBindRun _,
    appends_putList (appends_putRun appends_putPFact) _,
    appends_putList (appends_putRun appends_putMemFact) _]

theorem appends_putAvailRow : Appends putAvailRow := by
  intro x out
  show putAvailRow x out = out ++ putAvailRow x .empty
  simp only [putAvailRow]
  appends_simp [appends_putOption appends_putNat _,
    appends_putList (appends_putRun appends_putNat) _]

theorem appends_putBlockCode : Appends putBlockCode := by
  intro x out
  show putBlockCode x out = out ++ putBlockCode x .empty
  simp only [putBlockCode]
  appends_simp [putNat_eq, appends_putList appends_putInvCode _]

theorem appends_putPlanCode : Appends putPlanCode := by
  intro x out
  show putPlanCode x out = out ++ putPlanCode x .empty
  simp only [putPlanCode]
  appends_simp [appends_putList (appends_putOption appends_putBlockCode) _,
    appends_putList (appends_putPair appends_putNat appends_putBlockCode) _]

theorem appends_putFuncPatch : Appends putFuncPatch := by
  intro x out
  show putFuncPatch x out = out ++ putFuncPatch x .empty
  simp only [putFuncPatch]
  appends_simp [putNat_eq, appends_putList (appends_putPair appends_putNat appends_putBlock) _]

theorem appends_putStep : Appends putStep := by
  intro x out
  cases x <;>
  · show putStep _ out = out ++ putStep _ .empty
    simp only [putStep]
    appends_simp [putByte_eq, putNat_eq, putWidth_eq, appends_putSeq appends_putNat _,
      appends_putList appends_putNat _, appends_putList appends_putAvailRow _,
      appends_putExt _, appends_putAddr _, appends_putBits _,
      appends_putOption (appends_putPair appends_putNat appends_putNat) _,
      appends_putFuncPatch _, appends_putPlanCode _]

/-! ## Primitive decoders read back -/

theorem getInt_reads (i : Int) (hi : intFits i = true) : Reads getInt i (enc putInt i) := by
  have h := Reads.bind_pure
    (f := fun n => if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2))
    (getNat_reads (if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1) hi)
  have hv : (fun n => if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2))
      (if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1) = i := by
    rcases i with n | n
    · simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
      simp
    · simp only [Int.negSucc_not_nonneg, ite_false]
      have : (-Int.negSucc n).toNat = n + 1 := by omega
      rw [this]
      have h1 : (2 * (n + 1) - 1) % 2 ≠ 0 := by omega
      simp only [h1, ite_false]
      have h2 : (2 * (n + 1) - 1 + 1) / 2 = n + 1 := by omega
      rw [h2]
      rfl
  exact Reads.value h hv

theorem getWord_reads (w : Word) : Reads getWord w (enc putWord w) := by
  have hlt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hk : Reads ((fun n => if n < 2 ^ 64 then (Pure.pure n.toUInt64 : Dec Word) else fail)
      w.toNat) w .empty := by
    simp only [hlt, ite_true, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact Reads.pure w
  have := Reads.bind (k := fun n => if n < 2 ^ 64 then (Pure.pure n.toUInt64 : Dec Word) else fail)
    (getNat_reads w.toNat (natFits_of_lt_2_64 hlt)) hk
  rw [ByteArray.append_empty] at this
  exact this

theorem getBool_reads (b : Bool) : Reads getBool b (enc putBool b) := by
  cases b <;> tag_reads

theorem getExt_reads (x : Ext) : Reads getExt x (enc putExt x) := by cases x <;> tag_reads
theorem getScale_reads (x : X86.Scale) : Reads getScale x (enc putScale x) := by
  cases x <;> tag_reads
theorem getBinOp_reads (x : BinOp) : Reads getBinOp x (enc putBinOp x) := by
  cases x <;> tag_reads
theorem getOvf_reads (x : Ovf) : Reads getOvf x (enc putOvf x) := by cases x <;> tag_reads
theorem getResource_reads (x : Sem.Resource) : Reads getResource x (enc putResource x) := by
  cases x <;> tag_reads

theorem getListN_reads {α : Type} {f : Dec α} {g : α → Put} (hg : Appends g) (xs : List α)
    (hxs : ∀ x ∈ xs, Reads f x (enc g x)) (acc : List α) :
    Reads (getListN f xs.length acc) (acc.reverse ++ xs) (enc (putSeq g) xs) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, getListN, List.append_nil]
    exact Reads.pure _
  | cons x xs ih =>
    have hr := Reads.bind (k := fun a => getListN f xs.length (a :: acc))
      (hxs x List.mem_cons_self) (ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (x :: acc))
    have he : enc (putSeq g) (x :: xs) = enc g x ++ enc (putSeq g) xs := by
      show putSeq g xs (g x .empty) = _
      rw [appends_putSeq hg, hg, ByteArray.empty_append]
    rw [he]
    exact Reads.value hr (by simp)

theorem size_enc_putSeq {α : Type} {g : α → Put} (hg : Appends g) (xs : List α)
    (hne : ∀ x ∈ xs, 0 < (enc g x).size) : xs.length ≤ (enc (putSeq g) xs).size := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have he : enc (putSeq g) (x :: xs) = enc g x ++ enc (putSeq g) xs := by
      show putSeq g xs (g x .empty) = _
      rw [appends_putSeq hg, hg, ByteArray.empty_append]
    rw [he, ByteArray.size_append]
    have := hne x List.mem_cons_self
    have := ih (fun y hy => hne y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons]
    omega

theorem getList_reads {α : Type} {f : Dec α} {g : α → Put} (hg : Appends g) (xs : List α)
    (hlen : natFits xs.length = true)
    (hne : ∀ x ∈ xs, 0 < (enc g x).size) (hxs : ∀ x ∈ xs, Reads f x (enc g x)) :
    Reads (getList f) xs (enc (putList g) xs) := by
  have he : enc (putList g) xs = enc putNat xs.length ++ enc (putSeq g) xs := by
    show putSeq g xs (putNat xs.length .empty) = _
    rw [appends_putSeq hg, putNat_eq, ByteArray.empty_append]
  rw [he]
  intro out post
  have hbuf : out ++ (enc putNat xs.length ++ enc (putSeq g) xs) ++ post =
      out ++ enc putNat xs.length ++ (enc (putSeq g) xs ++ post) := by
    simp only [ByteArray.append_assoc]
  show (getNat >>= fun n => remaining >>= fun r => if n ≤ r then getListN f n [] else fail) _ _ = _
  rw [bind_apply, hbuf, getNat_reads xs.length hlen out]
  simp only [bind_apply, remaining]
  have hle : xs.length ≤ (out ++ enc putNat xs.length ++ (enc (putSeq g) xs ++ post)).size -
      (out.size + (enc putNat xs.length).size) := by
    have := size_enc_putSeq hg xs hne
    simp only [ByteArray.size_append]
    omega
  simp only [hle, ite_true]
  have h := getListN_reads hg xs hxs [] (out ++ enc putNat xs.length) post
  simp only [List.reverse_nil, List.nil_append, ByteArray.size_append,
    ByteArray.append_assoc] at h ⊢
  rw [h, Nat.add_assoc]

theorem getOption_reads {α : Type} {f : Dec α} {g : α → Put} (hg : Appends g) (o : Option α)
    (ho : ∀ a ∈ o, Reads f a (enc g a)) : Reads (getOption f) o (enc (putOption g) o) := by
  cases o with
  | none => tag_reads
  | some a =>
    have he : enc (putOption g) (some a) = enc putByte 1 ++ enc g a := by
      show g a (putByte 1 .empty) = _
      rw [hg, putByte_eq, ByteArray.empty_append]
    rw [he]
    exact Reads.bind (getByte_reads 1) (Reads.map some (ho a rfl))

theorem getPair_reads {α β : Type} {f : Dec α} {f' : Dec β} {g : α → Put} {g' : β → Put}
    (hg : Appends g) (hg' : Appends g') (p : α × β) (h₁ : Reads f p.1 (enc g p.1))
    (h₂ : Reads f' p.2 (enc g' p.2)) :
    Reads (getPair f f') p (enc (putPair g g') p) := by
  have he : enc (putPair g g') p = enc g p.1 ++ enc g' p.2 := by
    show g' p.2 (g p.1 .empty) = _
    rw [hg', hg, ByteArray.empty_append]
  rw [he]
  exact Reads.bind h₁ (Reads.bind_pure (f := fun b => (p.1, b)) h₂)

/-! ## Compound decoders read back, field by field -/

theorem Reads.of_put {α : Type} {d : Dec α} {p : α → Put} {x : α} {e : ByteArray}
    (he : p x .empty = e) (h : Reads d x e) : Reads d x (enc p x) := by
  subst he; exact h

theorem size_enc_pos_of_eq {α : Type} {p : α → Put} {x : α} {k : UInt8} {r : ByteArray}
    (h : p x .empty = enc putByte k ++ r) : 0 < (enc p x).size := by
  show 0 < (p x .empty).size
  rw [h, ByteArray.size_append, size_enc_putByte]; omega

/-- One field: the decoder of a field reads back the bytes its encoder wrote. Each reader lemma
below adds a rule. -/
syntax "read_field" : tactic

macro_rules | `(tactic| read_field) => `(tactic| assumption)
macro_rules | `(tactic| read_field) => `(tactic| exact getNat_reads _ (by assumption))
macro_rules | `(tactic| read_field) => `(tactic| exact getInt_reads _ (by assumption))
macro_rules | `(tactic| read_field) => `(tactic| exact getWord_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getBool_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getWidth_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getExt_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getScale_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getCond_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getBinOp_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getOvf_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getResource_reads _)

/-- A chain of field decoders ending in `pure`, each reading back its field's bytes. -/
macro "read_fields" : tactic => `(tactic| with_reducible repeat (first
  | exact Reads.pure _
  | exact Reads.map _ (by read_field)
  | exact Reads.bind_pure (by read_field)
  | refine Reads.bind (by read_field) ?_))

/-- A constructor's encoding as a concatenation, then its decoder field by field. -/
macro "ctor_reads" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reads.of_put (by simp only [ByteArray.empty_append, ByteArray.append_assoc,
      ByteArray.append_empty, putByte_eq, $hs,*] <;> rfl) ?_
   refine Reads.bind (getByte_reads _) ?_
   split <;> (try (simp_all; done)) <;> read_fields))

/-- A record's encoding as a concatenation, then its decoder field by field. -/
macro "rec_reads" d:ident "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reads.of_put (by simp only [ByteArray.empty_append, ByteArray.append_assoc,
      ByteArray.append_empty, $hs,*] <;> rfl) ?_
   unfold $d
   read_fields))

/-- An encoding writes at least one byte. -/
macro "enc_pos" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (unfold enc
   simp only [ByteArray.empty_append, ByteArray.append_assoc, putByte_eq,
      ByteArray.size_append, size_enc_putByte, $hs,*]
   try omega))

theorem getBase_reads (x : Base) (h : baseFits x = true) : Reads getBase x (enc putBase x) := by
  cases x with
  | v x =>
    have hx : natFits x = true := h
    ctor_reads [putBase, putNat_eq]
  | ctx => tag_reads

theorem getArg_reads (x : Arg) (h : argFits x = true) : Reads getArg x (enc putArg x) := by
  cases x with
  | v x =>
    have hx : natFits x = true := h
    ctor_reads [putArg, putNat_eq, appends_putWord _]
  | imm w =>
    ctor_reads [putArg, putNat_eq, appends_putWord _]
macro_rules | `(tactic| read_field) => `(tactic| exact getArg_reads _ (by assumption))

theorem getLimbOp_reads (x : LimbOp) (h : limbOpFits x = true) :
    Reads getLimbOp x (enc putLimbOp x) := by
  cases x with
  | mulWide64 a b =>
    simp only [limbOpFits, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    ctor_reads [putLimbOp, putArgs, putSeq, appends_putArg _]
  | divWide64 hi lo d =>
    simp only [limbOpFits, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putLimbOp, putArgs, putSeq, appends_putArg _]
  | addCarry64 a b c =>
    simp only [limbOpFits, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putLimbOp, putArgs, putSeq, appends_putArg _]
  | subBorrow64 a b c =>
    simp only [limbOpFits, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putLimbOp, putArgs, putSeq, appends_putArg _]
  | mulAddCarry64 a b acc carry =>
    simp only [limbOpFits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    ctor_reads [putLimbOp, putArgs, putSeq, appends_putArg _]
macro_rules | `(tactic| read_field) => `(tactic| exact getLimbOp_reads _ (by assumption))

theorem size_enc_putArg_pos (x : Arg) : 0 < (enc putArg x).size := by
  cases x <;> enc_pos [putArg, putNat_eq, appends_putWord _]

theorem getOptionBase_reads (o : Option Base) (h : optFits baseFits o = true) :
    Reads (getOption getBase) o (enc (putOption putBase) o) :=
  getOption_reads appends_putBase o fun a ha => by
    subst ha; exact getBase_reads a h
macro_rules | `(tactic| read_field) => `(tactic| exact getOptionBase_reads _ (by assumption))

theorem getOptionIndex_reads (o : Option (Nat × X86.Scale))
    (h : optFits (fun p => natFits p.1) o = true) :
    Reads (getOption (getPair getNat getScale)) o (enc (putOption (putPair putNat putScale)) o) :=
  getOption_reads (appends_putPair appends_putNat appends_putScale) o fun a ha => by
    subst ha
    exact getPair_reads appends_putNat appends_putScale a (getNat_reads _ h) (getScale_reads _)
macro_rules | `(tactic| read_field) => `(tactic| exact getOptionIndex_reads _ (by assumption))

theorem getOptionNat_reads (o : Option Nat) (h : optFits natFits o = true) :
    Reads (getOption getNat) o (enc (putOption putNat) o) :=
  getOption_reads appends_putNat o fun a ha => by
    subst ha; exact getNat_reads a h
macro_rules | `(tactic| read_field) => `(tactic| exact getOptionNat_reads _ (by assumption))

theorem getOptionNatNat_reads (o : Option (Nat × Nat))
    (h : optFits (fun p => natFits p.1 && natFits p.2) o = true) :
    Reads (getOption (getPair getNat getNat)) o (enc (putOption (putPair putNat putNat)) o) :=
  getOption_reads (appends_putPair appends_putNat appends_putNat) o fun a ha => by
    subst ha
    simp only [optFits, Bool.and_eq_true] at h
    exact getPair_reads appends_putNat appends_putNat a (getNat_reads _ h.1) (getNat_reads _ h.2)
macro_rules | `(tactic| read_field) => `(tactic| exact getOptionNatNat_reads _ (by assumption))

theorem getListNat_reads (xs : List Nat) (h : listFits natFits xs = true) :
    Reads (getList getNat) xs (enc (putList putNat) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads appends_putNat xs h.1 (fun x _ => size_enc_putNat_pos x) fun x hx =>
    getNat_reads x (List.all_eq_true.1 h.2 x hx)
macro_rules | `(tactic| read_field) => `(tactic| exact getListNat_reads _ (by assumption))

theorem getListArg_reads (xs : List Arg) (h : listFits argFits xs = true) :
    Reads (getList getArg) xs (enc (putList putArg) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads appends_putArg xs h.1 (fun x _ => size_enc_putArg_pos x) fun x hx =>
    getArg_reads x (List.all_eq_true.1 h.2 x hx)
macro_rules | `(tactic| read_field) => `(tactic| exact getListArg_reads _ (by assumption))

theorem getAddr_reads (x : Addr) (h : addrFits x = true) : Reads getAddr x (enc putAddr x) := by
  obtain ⟨base, index, disp⟩ := x
  simp only [addrFits, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rec_reads getAddr [putAddr, appends_putInt _, appends_putOption appends_putBase _,
    appends_putOption (appends_putPair appends_putNat appends_putScale) _]
macro_rules | `(tactic| read_field) => `(tactic| exact getAddr_reads _ (by assumption))

theorem getRhs_reads (x : Rhs) (h : rhsFits x = true) : Reads getRhs x (enc putRhs x) := by
  cases x with
  | arg a =>
    have h1 : argFits a = true := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | bin o w a b =>
    simp only [rhsFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | load w e m =>
    have h1 : addrFits m = true := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | addr m =>
    have h1 : addrFits m = true := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | select c w a b t f =>
    simp only [rhsFits, Bool.and_eq_true] at h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | test c w a b =>
    simp only [rhsFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
  | bsr64 a =>
    have h1 : argFits a = true := h
    ctor_reads [putRhs, putArgs, putSeq, appends_putArg _, putWidth_eq, putCond_eq,
      appends_putBinOp _, appends_putAddr _, appends_putExt _]
macro_rules | `(tactic| read_field) => `(tactic| exact getRhs_reads _ (by assumption))

theorem getStmt_reads (x : Stmt) (h : stmtFits x = true) : Reads getStmt x (enc putStmt x) := by
  cases x with
  | assign r rhs =>
    simp only [stmtFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putStmt, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
      appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
      appends_putList appends_putNat _]
  | limb r1 r2 op =>
    simp only [stmtFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStmt, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
      appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
      appends_putList appends_putNat _]
  | store w m a =>
    simp only [stmtFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putStmt, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
      appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
      appends_putList appends_putNat _]
  | call rs f as =>
    simp only [stmtFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStmt, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
      appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
      appends_putList appends_putNat _]
macro_rules | `(tactic| read_field) => `(tactic| exact getStmt_reads _ (by assumption))

theorem size_enc_putStmt_pos (x : Stmt) : 0 < (enc putStmt x).size := by
  cases x <;> enc_pos [putStmt, putNat_eq, putWidth_eq, appends_putRhs _, appends_putLimbOp _,
    appends_putAddr _, appends_putArg _, appends_putList appends_putArg _,
    appends_putList appends_putNat _]

theorem getListStmt_reads (xs : List Stmt) (h : listFits stmtFits xs = true) :
    Reads (getList getStmt) xs (enc (putList putStmt) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads appends_putStmt xs h.1 (fun x _ => size_enc_putStmt_pos x) fun x hx =>
    getStmt_reads x (List.all_eq_true.1 h.2 x hx)
macro_rules | `(tactic| read_field) => `(tactic| exact getListStmt_reads _ (by assumption))

theorem getEdge_reads (x : Edge) (h : edgeFits x = true) : Reads getEdge x (enc putEdge x) := by
  obtain ⟨target, args⟩ := x
  simp only [edgeFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
  rec_reads getEdge [putEdge, putNat_eq, appends_putList appends_putArg _]
macro_rules | `(tactic| read_field) => `(tactic| exact getEdge_reads _ (by assumption))

theorem getTerm_reads (x : Term) (h : termFits x = true) : Reads getTerm x (enc putTerm x) := by
  cases x with
  | trap => tag_reads
  | fail r =>
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
  | jump e =>
    have h1 : edgeFits e = true := h
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
  | br c w a b t f =>
    simp only [termFits, Bool.and_eq_true] at h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
  | brOvf o r a b ok ovf =>
    simp only [termFits, Bool.and_eq_true] at h; obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
  | ret as =>
    have h1 : listFits argFits as = true := h
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
  | tail f as =>
    simp only [termFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putTerm, putArgs, putSeq, putNat_eq, putWidth_eq, putCond_eq,
      appends_putEdge _, appends_putArg _, appends_putOvf _, appends_putList appends_putArg _,
      appends_putResource _]
macro_rules | `(tactic| read_field) => `(tactic| exact getTerm_reads _ (by assumption))

theorem getBlock_reads (x : Block) (h : blockFits x = true) : Reads getBlock x (enc putBlock x) := by
  obtain ⟨params, body, term, cold⟩ := x
  simp only [blockFits, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h' : Reads getBlock { params, body := body.toList.toArray, term, cold }
      (enc putBlock { params, body, term, cold }) := by
    rec_reads getBlock [putBlock, appends_putBool _, appends_putTerm _,
      appends_putList appends_putStmt _, appends_putList appends_putNat _]
  simp only [Array.toArray_toList] at h'
  exact h'
macro_rules | `(tactic| read_field) => `(tactic| exact getBlock_reads _ (by assumption))

theorem size_enc_putOption_pos {α : Type} {g : α → Put} (hg : Appends g) (o : Option α) :
    0 < (enc (putOption g) o).size := by
  cases o with
  | none => exact Nat.zero_lt_one
  | some a =>
    show 0 < (g a (putByte 1 .empty)).size
    rw [hg, ByteArray.size_append, putByte_eq, ByteArray.empty_append, size_enc_putByte]; omega

theorem size_enc_putPair_pos {α β : Type} {f : α → Put} {g : β → Put} (hg : Appends g)
    (p : α × β) (h : 0 < (enc f p.1).size) : 0 < (enc (putPair f g) p).size := by
  show 0 < (g p.2 (f p.1 .empty)).size
  rw [hg, ByteArray.size_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

def runFits {α : Type} (p : α → Bool) : Run α → Bool
  | .copy s n => natFits s && natFits n
  | .lit a => p a

theorem getRun_reads {α : Type} {f : Dec α} {g : α → Put} (hg : Appends g) {p : α → Bool}
    (x : Run α) (hx : runFits p x = true)
    (h : ∀ a, x = .lit a → p a = true → Reads f a (enc g a)) :
    Reads (getRun f) x (enc (putRun g) x) := by
  cases x with
  | copy s n =>
    simp only [runFits, Bool.and_eq_true] at hx; obtain ⟨h1, h2⟩ := hx
    ctor_reads [putRun, putNat_eq]
  | lit a =>
    have := h a rfl hx
    ctor_reads [putRun, hg _]

theorem size_enc_putRun_pos {α : Type} {g : α → Put} (hg : Appends g) (x : Run α) :
    0 < (enc (putRun g) x).size := by
  cases x <;> enc_pos [putRun, putNat_eq, hg _]

theorem getListRunNat_reads (xs : List (Run Nat)) (h : listFits (runFits natFits) xs = true) :
    Reads (getList (getRun getNat)) xs (enc (putList (putRun putNat)) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads (appends_putRun appends_putNat) xs h.1
    (fun x _ => size_enc_putRun_pos appends_putNat x)
    fun x hx => getRun_reads appends_putNat x (List.all_eq_true.1 h.2 x hx)
      fun a _ ha => getNat_reads a ha
macro_rules | `(tactic| read_field) => `(tactic| exact getListRunNat_reads _ (by assumption))

/-! ## Symbolic expressions, under the decoder's depth & LEB128 bounds -/

/-- Nesting depth of a symbolic expression; a leaf has depth one. -/
def symDepth : SymExpr → Nat
  | .reg _ | .imm _ | .ctx => 1
  | .bin _ _ a b | .test _ _ a b | .mulHi a b => max (symDepth a) (symDepth b) + 1
  | .select _ _ a b t f => max (max (symDepth a) (symDepth b)) (max (symDepth t) (symDepth f)) + 1
  | .bsr64 a | .load _ _ _ a => symDepth a + 1
  | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c | .subBLo a b c | .subBHi a b c =>
    max (symDepth a) (max (symDepth b) (symDepth c)) + 1

/-- Every natural index embedded in `e` fits within `getNat`'s byte cap. -/
def symNatsFit : SymExpr → Bool
  | .reg x => natFits x
  | .imm _ | .ctx => true
  | .bin _ _ a b | .test _ _ a b | .mulHi a b => symNatsFit a && symNatsFit b
  | .select _ _ a b t f => symNatsFit a && symNatsFit b && symNatsFit t && symNatsFit f
  | .bsr64 a => symNatsFit a
  | .load snap _ _ a => natFits snap && symNatsFit a
  | .divQ a b c | .divR a b c | .addCLo a b c | .addCHi a b c | .subBLo a b c | .subBHi a b c =>
    symNatsFit a && symNatsFit b && symNatsFit c

macro_rules | `(tactic| read_field) => `(tactic|
  (refine (‹∀ e, symDepth e ≤ _ → symNatsFit e = true → Reads _ e _›) _ (by omega) (by assumption)))

theorem getSymExprF_reads (fuel : Nat) :
    ∀ e, symDepth e ≤ fuel → symNatsFit e = true → Reads (getSymExprF fuel) e (enc putSymExpr e) := by
  induction fuel with
  | zero => intro e hd _; cases e <;> simp only [symDepth] at hd <;> omega
  | succ f ih =>
    intro e hd hn
    unfold getSymExprF
    cases e with
    | ctx => tag_reads
    | reg x =>
      have hx : natFits x = true := hn
      simp only [symDepth] at hd
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | imm w =>
      simp only [symDepth] at hd
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | bin o w a b =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨h1, h2⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | select c w a b t fl =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | test c w a b =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨h1, h2⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | bsr64 a =>
      simp only [symDepth] at hd; have h1 : symNatsFit a = true := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | mulHi a b =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨h1, h2⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | divQ a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | divR a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | addCLo a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | addCHi a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | subBLo a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | subBHi a b c =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]
    | load snap w ext a =>
      simp only [symDepth] at hd; simp only [symNatsFit, Bool.and_eq_true] at hn; obtain ⟨h1, h2⟩ := hn
      ctor_reads [putSymExpr, putNat_eq, putWidth_eq, putCond_eq, appends_putBinOp _,
        appends_putWord _, appends_putExt _, appends_putSymExpr _]

/-- Every symbolic expression nests within the decoder's depth & LEB128 bounds. -/
def symFits (e : SymExpr) : Bool := decide (symDepth e ≤ maxSymExprDepth) && symNatsFit e

theorem getSymExpr_reads (e : SymExpr) (h : symFits e = true) :
    Reads getSymExpr e (enc putSymExpr e) := by
  simp only [symFits, Bool.and_eq_true] at h
  exact getSymExprF_reads _ e (of_decide_eq_true h.1) h.2

theorem getPFact_reads (x : PFact) (h : symFits x.lhs && symFits x.rhs) :
    Reads getPFact x (enc putPFact x) := by
  obtain ⟨cond, width, lhs, rhs, result⟩ := x
  simp only [Bool.and_eq_true] at h
  have hl := getSymExpr_reads lhs h.1
  have hr := getSymExpr_reads rhs h.2
  rec_reads getPFact [putPFact, appends_putBool _, appends_putSymExpr _, putWidth_eq, putCond_eq]

theorem getMemFact_reads (x : MemFact) (h : symFits x.addr && symFits x.val) :
    Reads getMemFact x (enc putMemFact x) := by
  obtain ⟨width, addr, val⟩ := x
  simp only [Bool.and_eq_true] at h
  have hl := getSymExpr_reads addr h.1
  have hr := getSymExpr_reads val h.2
  rec_reads getMemFact [putMemFact, appends_putSymExpr _, putWidth_eq]

/-! ## Trace records -/

/-- A binding run's expression and indices fit within the decoder's bounds. -/
def bindRunFits : Run (VReg × SymExpr) → Bool
  | .copy s n => natFits s && natFits n
  | .lit (y, e) => natFits y && symFits e

/-- A fact run's expressions and indices fit within the decoder's bounds. -/
def pfactRunFits : Run PFact → Bool :=
  runFits fun f => symFits f.lhs && symFits f.rhs

/-- A memory-fact run's expressions and indices fit within the decoder's bounds. -/
def memRunFits : Run MemFact → Bool :=
  runFits fun m => symFits m.addr && symFits m.val

/-- An invariant code fits within the decoder's bounds. -/
def invCodeFits (c : InvCode) : Bool :=
  optFits natFits c.parent && listFits (runFits natFits) c.srcDef &&
    listFits bindRunFits c.tgtOf && listFits bindRunFits c.srcEq &&
    listFits pfactRunFits c.facts && listFits memRunFits c.memEq

/-- An availability row fits within the decoder's bounds. -/
def availRowFits (r : AvailRow) : Bool :=
  optFits natFits r.parent && listFits (runFits natFits) r.runs

/-- A block code fits within the decoder's bounds. -/
def blockCodeFits (bc : BlockCode) : Bool :=
  natFits bc.target && listFits invCodeFits bc.invs

/-- A plan code fits within the decoder's bounds. -/
def planCodeFits (pc : PlanCode) : Bool :=
  listFits (optFits blockCodeFits) pc.blocks.toList &&
    listFits (fun p => natFits p.1 && blockCodeFits p.2) pc.extra

/-- A function patch fits within the decoder's bounds. -/
def funcPatchFits (pt : FuncPatch) : Bool :=
  natFits pt.size && listFits (fun p => natFits p.1 && blockFits p.2) pt.blocks

/-- A step fits within the decoder's depth and LEB128 bounds. -/
def stepFits : Step → Bool
  | .inlineCall fi blk pos => natFits fi && natFits blk && natFits pos
  | .inlineTail fi blk => natFits fi && natFits blk
  | .versionOddFunc fi odd => natFits fi && listFits natFits odd
  | .versionOddLoop fi h idxs outers =>
      natFits fi && natFits h && listFits natFits idxs && listFits natFits outers
  | .ifConv fi b avail => natFits fi && natFits b && listFits availRowFits avail
  | .unroll fi h u => natFits fi && natFits h && natFits u
  | .stripMine fi ph h b iv st =>
      natFits fi && natFits ph && natFits h && natFits b && natFits iv && natFits st
  | .mergeJump fi a b => natFits fi && natFits a && natFits b
  | .splitEdges fi => natFits fi
  | .sinkLoad fi b pos x _ _ addr t1 in1 t2? in2 =>
      natFits fi && natFits b && natFits pos && natFits x && addrFits addr && natFits t1 &&
        natFits in1.size && optFits (fun p => natFits p.1 && natFits p.2) t2? && natFits in2.size
  | .check fi pt pl => natFits fi && funcPatchFits pt && planCodeFits pl

theorem getBindRun_reads (x : Run (VReg × SymExpr)) (h : bindRunFits x = true) :
    Reads getBindRun x (enc putBindRun x) := by
  rcases x with ⟨s, n⟩ | ⟨y, e⟩
  · simp only [bindRunFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putBindRun, putNat_eq]
  · simp only [bindRunFits, Bool.and_eq_true] at h; obtain ⟨hy, heF⟩ := h
    by_cases he : e = .reg y
    · subst he
      ctor_reads [putBindRun, putNat_eq, ite_true]
    · have := getSymExpr_reads e heF
      ctor_reads [putBindRun, putNat_eq, he, ite_false, appends_putSymExpr _]

theorem size_enc_putBindRun_pos (x : Run (VReg × SymExpr)) : 0 < (enc putBindRun x).size := by
  rcases x with ⟨s, n⟩ | ⟨y, e⟩
  · enc_pos [putBindRun, putNat_eq]
  · show 0 < (putBindRun (.lit (y, e)) .empty).size
    simp only [putBindRun]
    split <;> simp only [ByteArray.empty_append, ByteArray.append_assoc, putByte_eq,
      ByteArray.size_append, size_enc_putByte, putNat_eq, appends_putSymExpr _] <;> omega

theorem getListBindRun_reads (xs : List (Run (VReg × SymExpr))) (h : listFits bindRunFits xs = true) :
    Reads (getList getBindRun) xs (enc (putList putBindRun) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads appends_putBindRun xs h.1 (fun x _ => size_enc_putBindRun_pos x) fun x hx =>
    getBindRun_reads x (List.all_eq_true.1 h.2 x hx)

theorem getListRunPFact_reads (xs : List (Run PFact)) (h : listFits pfactRunFits xs = true) :
    Reads (getList (getRun getPFact)) xs (enc (putList (putRun putPFact)) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads (appends_putRun appends_putPFact) xs h.1
    (fun x _ => size_enc_putRun_pos appends_putPFact x) fun x hx =>
    getRun_reads appends_putPFact x (List.all_eq_true.1 h.2 x hx) fun a _ ha =>
      getPFact_reads a ha

theorem getListRunMemFact_reads (xs : List (Run MemFact)) (h : listFits memRunFits xs = true) :
    Reads (getList (getRun getMemFact)) xs (enc (putList (putRun putMemFact)) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads (appends_putRun appends_putMemFact) xs h.1
    (fun x _ => size_enc_putRun_pos appends_putMemFact x) fun x hx =>
    getRun_reads appends_putMemFact x (List.all_eq_true.1 h.2 x hx) fun a _ ha =>
      getMemFact_reads a ha

theorem getInvCode_reads (x : InvCode) (h : invCodeFits x = true) :
    Reads getInvCode x (enc putInvCode x) := by
  obtain ⟨parent, srcDef, tgtOf, srcEq, facts, memEq⟩ := x
  simp only [invCodeFits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp, hsd⟩, h1f⟩, h2f⟩, h3f⟩, h4f⟩ := h
  have h1 := getListBindRun_reads tgtOf h1f
  have h2 := getListBindRun_reads srcEq h2f
  have h3 := getListRunPFact_reads facts h3f
  have h4 := getListRunMemFact_reads memEq h4f
  rec_reads getInvCode [putInvCode, appends_putOption appends_putNat _,
    appends_putList (appends_putRun appends_putNat) _, appends_putList appends_putBindRun _,
    appends_putList (appends_putRun appends_putPFact) _,
    appends_putList (appends_putRun appends_putMemFact) _]

theorem getAvailRow_reads (x : AvailRow) (h : availRowFits x = true) :
    Reads getAvailRow x (enc putAvailRow x) := by
  obtain ⟨parent, runs⟩ := x
  simp only [availRowFits, Bool.and_eq_true] at h; obtain ⟨hp, hr⟩ := h
  rec_reads getAvailRow [putAvailRow, appends_putOption appends_putNat _,
    appends_putList (appends_putRun appends_putNat) _]

theorem getListAvailRow_reads (xs : List AvailRow) (h : listFits availRowFits xs = true) :
    Reads (getList getAvailRow) xs (enc (putList putAvailRow) xs) := by
  simp only [listFits, Bool.and_eq_true] at h
  exact getList_reads appends_putAvailRow xs h.1
    (fun x _ => by
      show 0 < (putAvailRow x .empty).size
      simp only [putAvailRow, appends_putList (appends_putRun appends_putNat) _,
        ByteArray.size_append]
      have := size_enc_putOption_pos appends_putNat x.parent
      simp only [enc] at this
      omega)
    fun x hx => getAvailRow_reads x (List.all_eq_true.1 h.2 x hx)
macro_rules | `(tactic| read_field) => `(tactic| exact getListAvailRow_reads _ (by assumption))

theorem getBlockCode_reads (x : BlockCode) (h : blockCodeFits x = true) :
    Reads getBlockCode x (enc putBlockCode x) := by
  obtain ⟨target, invs⟩ := x
  simp only [blockCodeFits, listFits, Bool.and_eq_true] at h
  obtain ⟨ht, hlen, hall⟩ := h
  have hl : Reads (getList getInvCode) invs (enc (putList putInvCode) invs) :=
    getList_reads appends_putInvCode invs hlen
      (fun c _ => by
        show 0 < (putInvCode c .empty).size
        simp only [putInvCode, appends_putList (appends_putRun appends_putMemFact) _,
          appends_putList (appends_putRun appends_putPFact) _,
          appends_putList appends_putBindRun _, appends_putList (appends_putRun appends_putNat) _,
          ByteArray.size_append]
        have := size_enc_putOption_pos appends_putNat c.parent
        simp only [enc] at this
        omega)
      fun c hc => getInvCode_reads c (List.all_eq_true.1 hall c hc)
  rec_reads getBlockCode [putBlockCode, putNat_eq, appends_putList appends_putInvCode _]

theorem getPlanCode_reads (x : PlanCode) (h : planCodeFits x = true) :
    Reads getPlanCode x (enc putPlanCode x) := by
  obtain ⟨blocks, extra⟩ := x
  simp only [planCodeFits, listFits, Bool.and_eq_true] at h
  obtain ⟨⟨hblen, hball⟩, ⟨helen, heall⟩⟩ := h
  have hb : Reads (getList (getOption getBlockCode)) blocks.toList
      (enc (putList (putOption putBlockCode)) blocks.toList) :=
    getList_reads (appends_putOption appends_putBlockCode) _ hblen
      (fun o _ => size_enc_putOption_pos appends_putBlockCode o) fun o ho =>
      getOption_reads appends_putBlockCode o fun a ha => by
        have := List.all_eq_true.1 hball o ho
        subst ha
        exact getBlockCode_reads a this
  have he : Reads (getList (getPair getNat getBlockCode)) extra
      (enc (putList (putPair putNat putBlockCode)) extra) :=
    getList_reads (appends_putPair appends_putNat appends_putBlockCode) _ helen
      (fun p _ => size_enc_putPair_pos appends_putBlockCode p (size_enc_putNat_pos _))
      fun p hp => by
        have hpf := List.all_eq_true.1 heall p hp
        simp only [Bool.and_eq_true] at hpf
        exact getPair_reads appends_putNat appends_putBlockCode p
          (getNat_reads _ hpf.1) (getBlockCode_reads _ hpf.2)
  have h' : Reads getPlanCode { blocks := blocks.toList.toArray, extra }
      (enc putPlanCode { blocks, extra }) := by
    rec_reads getPlanCode [putPlanCode, appends_putList (appends_putOption appends_putBlockCode) _,
      appends_putList (appends_putPair appends_putNat appends_putBlockCode) _]
  simp only [Array.toArray_toList] at h'
  exact h'

theorem getFuncPatch_reads (x : FuncPatch) (h : funcPatchFits x = true) :
    Reads getFuncPatch x (enc putFuncPatch x) := by
  obtain ⟨size, blocks⟩ := x
  simp only [funcPatchFits, listFits, Bool.and_eq_true] at h
  obtain ⟨hsz, hblen, hball⟩ := h
  have hl : Reads (getList (getPair getNat getBlock)) blocks
      (enc (putList (putPair putNat putBlock)) blocks) :=
    getList_reads (appends_putPair appends_putNat appends_putBlock) _ hblen
      (fun p _ => size_enc_putPair_pos appends_putBlock p (size_enc_putNat_pos _))
      fun p hp => by
        have hpf := List.all_eq_true.1 hball p hp
        simp only [Bool.and_eq_true] at hpf
        exact getPair_reads appends_putNat appends_putBlock p
          (getNat_reads _ hpf.1) (getBlock_reads _ hpf.2)
  rec_reads getFuncPatch [putFuncPatch, putNat_eq,
    appends_putList (appends_putPair appends_putNat appends_putBlock) _]

theorem getElem_mid (out e post : ByteArray) (j : Nat) (hj : j < e.size) :
    ∃ h : out.size + j < (out ++ e ++ post).size, (out ++ e ++ post)[out.size + j] = e[j] := by
  refine ⟨by simp only [ByteArray.size_append]; omega, ?_⟩
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  rw [Array.getElem_append_left (by simp only [Array.size_append, ByteArray.size_data]; omega),
    Array.getElem_append_right (by simp only [ByteArray.size_data]; omega)]
  simp only [ByteArray.size_data, Nat.add_sub_cancel_left]

/-- The byte `putBitsFrom` writes for the eight bits `f 0, …, f 7`. -/
def pack8 (f : Nat → Bool) : UInt8 :=
  (List.range 8).foldl (fun acc k => if f k then acc ||| ((1 : UInt8) <<< k.toUInt8) else acc) 0

/-- `pack8` of eight given bits. -/
def or8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  pack8 fun k => [b0, b1, b2, b3, b4, b5, b6, b7].getD k false

theorem pack8_eq (f : Nat → Bool) : pack8 f = or8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) :=
  rfl

theorem or8_bit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ k : Fin 8,
    decide ((or8 b0 b1 b2 b3 b4 b5 b6 b7 >>> k.val.toUInt8) &&& 1 = 1) =
      [b0, b1, b2, b3, b4, b5, b6, b7].getD k false := by
  decide

theorem or8_high : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ k : Fin 7,
    (∀ j : Fin 8, k.val < j.val → [b0, b1, b2, b3, b4, b5, b6, b7].getD j false = false) →
      or8 b0 b1 b2 b3 b4 b5 b6 b7 >>> (k.val + 1).toUInt8 = 0 := by
  decide

theorem getD8 (f : Nat → Bool) (k : Nat) (hk : k < 8) :
    [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7].getD k false = f k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

theorem pack8_bit (f : Nat → Bool) (k : Nat) (hk : k < 8) :
    decide ((pack8 f >>> k.toUInt8) &&& 1 = 1) = f k := by
  rw [pack8_eq]
  have := or8_bit (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ⟨k, hk⟩
  rw [getD8 f k hk] at this
  exact this

theorem pack8_high (f : Nat → Bool) (k : Nat) (hk : k < 7)
    (hf : ∀ j, k < j → j < 8 → f j = false) : pack8 f >>> (k + 1).toUInt8 = 0 := by
  rw [pack8_eq]
  exact or8_high (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) ⟨k, hk⟩ fun j hj => by
    rw [getD8 f j j.isLt]
    exact hf j hj j.isLt

theorem getElem?_mid (out e post : ByteArray) (j : Nat) (hj : j < e.size) :
    (out ++ e ++ post)[out.size + j]? = e[j]? := by
  obtain ⟨h1, h2⟩ := getElem_mid out e post j hj
  rw [getElem?_pos (out ++ e ++ post) (out.size + j) h1, getElem?_pos e j hj, h2]

theorem putBitsFrom_spec (bs : Array Bool) (m : Nat) :
    ∀ i, (putBitsFrom bs m i .empty).size = m ∧
      ∀ q, q < m → (putBitsFrom bs m i .empty)[q]? =
        some (pack8 fun k => bs.getD (i + 8 * q + k) false) := by
  induction m with
  | zero => intro i; exact ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | succ m ih =>
    intro i
    have he : putBitsFrom bs (m + 1) i .empty =
        enc putByte (pack8 fun k => bs.getD (i + k) false) ++ putBitsFrom bs m (i + 8) .empty := by
      simp only [putBitsFrom]
      rw [appends_putBitsFrom, push_eq, ByteArray.empty_append]
      rfl
    obtain ⟨hs, hq⟩ := ih (i + 8)
    rw [he, ByteArray.size_append, size_enc_putByte, hs]
    refine ⟨Nat.add_comm _ _, fun q hlt => ?_⟩
    rcases q with _ | q
    · have := getElem?_mid .empty (enc putByte (pack8 fun k => bs.getD (i + k) false))
        (putBitsFrom bs m (i + 8) .empty) 0 (by rw [size_enc_putByte]; omega)
      simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.add_zero] at this
      rw [this]
      rfl
    · have := getElem?_mid (enc putByte (pack8 fun k => bs.getD (i + k) false))
        (putBitsFrom bs m (i + 8) .empty) .empty q (by rw [hs]; omega)
      simp only [ByteArray.append_empty, size_enc_putByte] at this
      rw [Nat.add_comm q 1, this, hq q (by omega)]
      congr 2
      funext k
      congr 1
      omega

theorem getBitsN_spec (bs : Array Bool) (buf : ByteArray) (pos : Nat)
    (hbuf : ∀ q, q < (bs.size + 7) / 8 →
      buf[pos + q]? = some (pack8 fun k => bs.getD (8 * q + k) false)) (m : Nat) :
    ∀ i acc, i + m = bs.size →
      (getBitsN buf pos m i acc).map Array.toList =
        some (acc.toList ++ (List.range' i m).map fun j => bs.getD j false) := by
  induction m with
  | zero => intro i acc _; simp [getBitsN]
  | succ m ih =>
    intro i acc hi
    have hq : i / 8 < (bs.size + 7) / 8 := by omega
    have hbyte := hbuf (i / 8) hq
    have hmod : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
    have hbit :=
      pack8_bit (fun k => bs.getD (8 * (i / 8) + k) false) (i % 8) (Nat.mod_lt _ (by omega))
    simp only [hmod] at hbit
    have hpad : ¬ (m = 0 ∧ i % 8 < 7 ∧
        (pack8 fun k => bs.getD (8 * (i / 8) + k) false) >>> ((i % 8) + 1).toUInt8 ≠ 0) := by
      rintro ⟨hm, h7, hne⟩
      apply hne
      refine pack8_high _ (i % 8) (by omega) fun j hj _ => ?_
      simp only [Array.getD_eq_getD_getElem?]
      rw [getElem?_neg _ _ (by omega)]
      rfl
    simp only [getBitsN, hbyte, Option.getD_some]
    simp only [hpad, ite_false]
    rw [ih (i + 1) _ (by omega), List.range'_succ]
    simp only [Array.toList_push, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, hbit]

theorem getBits_reads (bs : Array Bool) (hlen : natFits bs.size = true) :
    Reads getBits bs (enc putBits bs) := by
  obtain ⟨hs, hq⟩ := putBitsFrom_spec bs ((bs.size + 7) / 8) 0
  have he : enc putBits bs =
      enc putNat bs.size ++ putBitsFrom bs ((bs.size + 7) / 8) 0 .empty := by
    show putBitsFrom bs _ 0 (putNat bs.size .empty) = _
    rw [appends_putBitsFrom, putNat_eq, ByteArray.empty_append]
  rw [he]
  intro out post
  have hbuf : out ++ (enc putNat bs.size ++ putBitsFrom bs ((bs.size + 7) / 8) 0 .empty) ++ post =
      out ++ enc putNat bs.size ++ (putBitsFrom bs ((bs.size + 7) / 8) 0 .empty ++ post) := by
    simp only [ByteArray.append_assoc]
  unfold getBits
  rw [bind_apply, hbuf, getNat_reads bs.size hlen out]
  simp only [bind_apply, remaining]
  have hle : (bs.size + 7) / 8 ≤
      (out ++ enc putNat bs.size ++ (putBitsFrom bs ((bs.size + 7) / 8) 0 .empty ++ post)).size -
        (out.size + (enc putNat bs.size).size) := by
    simp only [ByteArray.size_append, hs]; omega
  simp only [hle, ite_true]
  have hget := getBitsN_spec bs
    (out ++ enc putNat bs.size ++ putBitsFrom bs ((bs.size + 7) / 8) 0 .empty ++ post)
    (out ++ enc putNat bs.size).size (fun q hq' => by
      rw [getElem?_mid _ _ _ q (by rw [hs]; exact hq'), hq q hq']
      simp only [Nat.zero_add])
    bs.size 0 (Array.emptyWithCapacity bs.size) (Nat.zero_add _)
  have hl : (List.range' 0 bs.size).map (fun j => bs.getD j false) = bs.toList := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      Array.getD_eq_getD_getElem?,
      Array.getElem_toList]
    rw [getElem?_pos bs j (by simpa using h2)]
    rfl
  rw [hl] at hget
  simp only [ByteArray.append_assoc, ByteArray.size_append] at hget ⊢
  cases hr : getBitsN (out ++ (enc putNat bs.size ++
      (putBitsFrom bs ((bs.size + 7) / 8) 0 .empty ++ post))) (out.size + (enc putNat bs.size).size)
      bs.size 0 (Array.emptyWithCapacity bs.size) with
  | none => rw [hr] at hget; cases hget
  | some a =>
    rw [hr] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    have ha : a = bs := Array.ext' (by simpa using hget)
    subst ha
    simp only [Option.map_some, hs, Nat.add_assoc]
macro_rules | `(tactic| read_field) => `(tactic| exact getBits_reads _ (by assumption))

theorem getStep_reads (x : Step) (h : stepFits x = true) : Reads getStep x (enc putStep x) := by
  cases x with
  | inlineCall fi blk pos =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | inlineTail fi blk =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | versionOddFunc fi odd =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨h1, h2⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | versionOddLoop fi hd idxs outers =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | ifConv fi b avail =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | unroll fi hd u =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | stripMine fi ph hd b iv st =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | mergeJump fi a b =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | splitEdges fi =>
    have h1 : natFits fi = true := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | sinkLoad fi b pos r w ext addr t1 in1 t2? in2 =>
    simp only [stepFits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    ctor_reads [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _]
  | check fi pt pl =>
    simp only [stepFits, Bool.and_eq_true] at h; obtain ⟨⟨h0, h1f⟩, h2f⟩ := h
    have h1 := getFuncPatch_reads pt h1f
    have h2 := getPlanCode_reads pl h2f
    ctor_reads [putStep, putNat_eq, appends_putFuncPatch _, appends_putPlanCode _]

theorem size_enc_putStep_pos (x : Step) : 0 < (enc putStep x).size := by
  cases x <;> enc_pos [putStep, putSeq, putNat_eq, putWidth_eq, appends_putList appends_putNat _,
      appends_putList appends_putAvailRow _, appends_putExt _, appends_putAddr _,
      appends_putBits _, appends_putOption (appends_putPair appends_putNat appends_putNat) _,
      appends_putFuncPatch _, appends_putPlanCode _]

/-! ## The whole trace -/

theorem expectBytesN_eq (tag : ByteArray) (n : Nat) :
    ∀ (i p : Nat) (buf : ByteArray) (_ : i + n = tag.size),
      (∀ j (hj : j < n), ∃ hb : p + j < buf.size, buf[p + j] = tag[i + j]'(by omega)) →
      expectBytesN tag n i buf p = some ((), p + n) := by
  induction n with
  | zero => intro i p buf _ _; rfl
  | succ n ih =>
    intro i p buf hi hb
    obtain ⟨hp, he⟩ := hb 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero] at hp he
    have hi' : i < tag.size := by omega
    unfold expectBytesN
    rw [bind_apply]
    simp only [getByte, hp, dite_true, he, getElem?_pos tag i hi', ite_true]
    rw [ih (i + 1) (p + 1) buf (by omega) fun j hj => by
      obtain ⟨h1, h2⟩ := hb (j + 1) (by omega)
      exact ⟨by omega, by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h2⟩]
    rw [Nat.add_assoc, Nat.add_comm 1 n]

theorem expectBytes_reads (tag : ByteArray) : Reads (expectBytesN tag tag.size 0) () tag := by
  intro out post
  exact expectBytesN_eq tag tag.size 0 out.size _ (Nat.zero_add _) fun j hj => by
    obtain ⟨h1, h2⟩ := getElem_mid out tag post j hj
    exact ⟨h1, by simpa only [Nat.zero_add] using h2⟩

/-- Every symbolic expression and natural field in the trace fits within the decoder's bounds. -/
def _root_.IxCC.Lir.Opt.Trace.fits (t : Trace) : Bool := listFits stepFits t

theorem getTrace_reads (t : Trace) (h : t.fits = true) :
    Reads getTrace t
      (enc putNat formatTag.toUTF8.size ++ formatTag.toUTF8 ++ enc (putList putStep) t) := by
  simp only [Lir.Opt.Trace.fits, listFits, Bool.and_eq_true] at h
  unfold getTrace
  dsimp only
  rw [ByteArray.append_assoc]
  refine Reads.bind (getNat_reads formatTag.toUTF8.size (by decide)) ?_
  simp only [ite_true]
  refine Reads.bind (expectBytes_reads _) ?_
  exact getList_reads appends_putStep t h.1 (fun s _ => size_enc_putStep_pos s) fun s hs =>
    getStep_reads s (List.all_eq_true.1 h.2 s hs)

theorem encode_eq (t : Trace) :
    encode t = enc putNat formatTag.toUTF8.size ++ formatTag.toUTF8 ++ enc (putList putStep) t := by
  unfold encode
  rw [appends_putList appends_putStep, putNat_eq]
  rfl

/-- The trace codec round-trips every trace whose symbolic expressions nest within the
decoder's depth bound. -/
theorem decode_encode (t : Trace) (h : t.fits = true) : decode (encode t) = some t := by
  have hr := getTrace_reads t h ByteArray.empty ByteArray.empty
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty,
    Nat.zero_add] at hr
  unfold decode
  rw [encode_eq, hr]
  simp

end IxCC.Lir.Opt.TraceCodec
