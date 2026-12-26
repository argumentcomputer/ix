import IxOS.Util.Common

/-!
# `IxOS.Util.Grepv` — Pure-Ix Chunk-Invariant Streaming Inverted Pattern Filter (`ix-grepv`)

Provides the 1-arg `StreamIn + StreamConfig.pattern <needle> → StreamOut` transform
(`capStreamXformDyn`), implementing the exact boolean complement of `IxOS.Stream.grepStepChunk` /
`IxOS.Stream.grepAll` (`grep -v`):

- Pure tail-recursive O(1)-stack streaming primitives (`grepvStepChunk`, `grepvFlushCarry`,
  `grepvAll`) using `IxOS.Stream.listContains`, `IxOS.Fs.isNewlineByte`, and `IxOS.Util.revAcc`
  with zero `NatLib` dependencies.
- Machine-checked soundness & duality theorems directly on the executed functions (standard Lean
  axioms only):
  - `grepvFlushCarry_nil`, `grepvFlushCarry_empty_needle`, `grepvAll_nil`,
    `grepvAll_empty_needle`, `grepAll_empty_needle`
  - `grepvStepChunk_append` & `grepvAll_append` (exact chunk-boundary invariance across any `c1 ++ c2`)
  - Exact line-partition duality with `IxOS.Stream.grepStepChunk` / `IxOS.Stream.grepAll`:
    - `grepStepChunk_grepvStepChunk_carry` (identical trailing carry on every chunk)
    - `grepStepChunk_grepvStepChunk_length` (step-level byte conservation)
    - `grepFlushCarry_grepvFlushCarry_partition` & `grepFlushCarry_grepvFlushCarry_length`
    - `grepAll_grepvAll_length` (`(grepAll needle bs).length + (grepvAll needle bs).length = bs.length`)
    - `grepvAll_length_le`
    - `grepvAll_single_line`, `grepAll_single_line`, `grepAll_grepvAll_single_line_partition`
    - `grepvAll_no_newline`, `grepAll_grepvAll_no_newline_partition`
  - `grepvAll_idem` (idempotence), `grepAll_grepvAll_eq_nil` & `grepvAll_grepAll_eq_nil`
    (exact mutual orthogonality with `IxOS.Stream.grepAll`)
  - Fail-closed startup theorems on `runStreamGrepvDyn` (`runStreamGrepvDyn_invalid_cfg`,
    `runStreamGrepvDyn_unexpected_init`).
- `GrepvState` / `runStreamGrepvDyn`: pure-Ix `StreamActorEvent → StreamActorStep GrepvState`
  actor driver (`init` at nullary constructor tag 0) that splits emitted bytes via `splitChunks`
  (`≤ 4,093B` slabs), logs `tag=707 (outBytes, outChunks)` on clean `eof`, `tag=709 (errno, 0)`
  on upstream `StreamMsg.err`, and exits `32` (`EPIPE`) on downstream close.
-/

set_option autoImplicit false

namespace IxOS.Util.Grepv

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Tail-Recursive O(1)-Stack Streaming `grep -v` Core -/

private def grepvStepRev (needle : List UInt8) (outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (revAcc [] outRev, revAcc [] lineRev)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := revAcc [] lineRev'
      let outRev' := if !listContains needle line then revAcc outRev line else outRev
      grepvStepRev needle outRev' [] rest
    else
      grepvStepRev needle outRev lineRev' rest

/-- Tail-recursive O(1)-stack streaming inverted line splitter & substring filter (`ix-grepv`):
processes `chunk` continuing from partial line `carry`, returning `(emittedBytes, newCarry)`
where every `\n`-terminated line is emitted iff `!listContains needle line` (the exact boolean
negation of `IxOS.Stream.grepStepChunk`) and any trailing partial line without `\n` is held in
`newCarry` for the next chunk. -/
def grepvStepChunk (needle carry chunk : List UInt8) : List UInt8 × List UInt8 :=
  grepvStepRev needle [] (revAcc [] carry) chunk

/-- Flush any trailing partial line remaining in `carry` at `eof`: emits `carry` iff it is
non-empty and does not match `needle` (`!listContains needle carry`), otherwise `[]`. -/
def grepvFlushCarry (needle carry : List UInt8) : List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ => if !listContains needle carry then carry else []

/-- Single-pass full-file streaming inverted grep (runs `grepvStepChunk` from empty carry then
flushes trailing carry). -/
def grepvAll (needle bs : List UInt8) : List UInt8 :=
  let (out, carry) := grepvStepChunk needle [] bs
  listApp out (grepvFlushCarry needle carry)

/-! ## 2. Unified Proof Bridge & Formal Soundness / Duality Theorems -/

private def lineFilterStepRev (keep : List UInt8 → Bool) (outRev lineRev : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (revAcc [] outRev, revAcc [] lineRev)
  | b :: rest =>
    let lineRev' := b :: lineRev
    if isNewlineByte b then
      let line := revAcc [] lineRev'
      let outRev' := if keep line then revAcc outRev line else outRev
      lineFilterStepRev keep outRev' [] rest
    else
      lineFilterStepRev keep outRev lineRev' rest

private def lineFilterStepChunk (keep : List UInt8 → Bool) (carry chunk : List UInt8) :
    List UInt8 × List UInt8 :=
  lineFilterStepRev keep [] (revAcc [] carry) chunk

private def lineFilterFlushCarry (keep : List UInt8 → Bool) (carry : List UInt8) : List UInt8 :=
  match carry with
  | [] => []
  | _ :: _ => if keep carry then carry else []

private def lineFilterAll (keep : List UInt8 → Bool) (bs : List UInt8) : List UInt8 :=
  let (out, carry) := lineFilterStepChunk keep [] bs
  out ++ lineFilterFlushCarry keep carry

/-- Exact bridge equating the executed `IxOS.Stream.grepStepChunk` with
`lineFilterStepChunk (listContains needle)` (proving equality directly against the compiled
`IxOS.Stream` implementation without modifying `IxOS/IxOS/Stream.lean`). -/
private theorem stream_grepStepChunk_eq_lineFilter (needle carry chunk : List UInt8) :
    IxOS.Stream.grepStepChunk needle carry chunk =
      lineFilterStepChunk (listContains needle) carry chunk := by
  unfold IxOS.Stream.grepStepChunk lineFilterStepChunk
  conv =>
    lhs; arg 3
    tactic =>
      show _ = revAcc [] carry
      generalize ([] : List UInt8) = acc
      induction carry generalizing acc with
      | nil => rfl
      | cons b rest ih =>
        conv => lhs; whnf
        exact ih (b :: acc)
  generalize (revAcc [] carry) = lineRev
  generalize ([] : List UInt8) = outRev
  induction chunk generalizing outRev lineRev with
  | nil =>
    conv => lhs; whnf
    unfold lineFilterStepRev
    apply Prod.ext
    · generalize ([] : List UInt8) = acc
      induction outRev generalizing acc with
      | nil => rfl
      | cons b rest ih =>
        conv => lhs; whnf
        exact ih (b :: acc)
    · generalize ([] : List UInt8) = acc
      induction lineRev generalizing acc with
      | nil => rfl
      | cons b rest ih =>
        conv => lhs; whnf
        exact ih (b :: acc)
  | cons b rest ih =>
    unfold lineFilterStepRev
    cases hnl : isNewlineByte b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv => lhs; whnf
      rw [hnl]
      conv => lhs; whnf
      exact ih (b :: lineRev) outRev
    | true =>
      simp only [↓reduceIte]
      conv => lhs; whnf
      rw [hnl]
      conv => lhs; whnf
      conv =>
        lhs; arg 2
        tactic =>
          show _ = (if listContains needle (revAcc [] (b :: lineRev)) = true then
                      revAcc outRev (revAcc [] (b :: lineRev))
                    else outRev)
          conv =>
            lhs; arg 1; arg 1; arg 2
            tactic =>
              show _ = revAcc [] (b :: lineRev)
              generalize (b :: lineRev) = xs
              generalize ([] : List UInt8) = acc
              induction xs generalizing acc with
              | nil => rfl
              | cons x r ihx =>
                conv => lhs; whnf
                exact ihx (x :: acc)
          cases hm : listContains needle (revAcc [] (b :: lineRev)) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            conv =>
              lhs; arg 2
              tactic =>
                show _ = revAcc [] (b :: lineRev)
                generalize (b :: lineRev) = xs
                generalize ([] : List UInt8) = acc
                induction xs generalizing acc with
                | nil => rfl
                | cons x r ihx =>
                  conv => lhs; whnf
                  exact ihx (x :: acc)
            generalize (revAcc [] (b :: lineRev)) = line
            induction line generalizing outRev with
            | nil => rfl
            | cons x r ihx =>
              conv => lhs; whnf
              exact ihx (x :: outRev)
      exact ih [] _

private theorem grepvStepRev_eq_lineFilter (needle outRev lineRev chunk : List UInt8) :
    grepvStepRev needle outRev lineRev chunk =
      lineFilterStepRev (fun l => !listContains needle l) outRev lineRev chunk := by
  induction chunk generalizing outRev lineRev with
  | nil => rfl
  | cons b rest ih =>
    unfold grepvStepRev lineFilterStepRev
    cases hnl : isNewlineByte b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)
    | true =>
      simp only [↓reduceIte]
      exact ih _ []

private theorem grepvStepChunk_eq_lineFilter (needle carry chunk : List UInt8) :
    grepvStepChunk needle carry chunk =
      lineFilterStepChunk (fun l => !listContains needle l) carry chunk :=
  grepvStepRev_eq_lineFilter needle [] (revAcc [] carry) chunk

private theorem stream_grepAll_eq_lineFilter (needle bs : List UInt8) :
    IxOS.Stream.grepAll needle bs = lineFilterAll (listContains needle) bs := by
  unfold IxOS.Stream.grepAll lineFilterAll
  rw [stream_grepStepChunk_eq_lineFilter]
  rfl

private theorem grepvAll_eq_lineFilter (needle bs : List UInt8) :
    grepvAll needle bs = lineFilterAll (fun l => !listContains needle l) bs := by
  unfold grepvAll lineFilterAll
  dsimp only
  rw [listApp_eq, grepvStepChunk_eq_lineFilter]
  rfl

private theorem lineFilterStepRev_outRev (keep : List UInt8 → Bool)
    (outRev lineRev chunk : List UInt8) :
    (let r := lineFilterStepRev keep [] lineRev chunk
     (outRev.reverse ++ r.1, r.2)) =
      lineFilterStepRev keep outRev lineRev chunk := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    simp [lineFilterStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold lineFilterStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hk : keep (revAcc [] (b :: lineRev)) = true
      · simp only [hk, ↓reduceIte]
        rw [← ih (revAcc outRev (revAcc [] (b :: lineRev))) []]
        rw [← ih (revAcc [] (revAcc [] (b :: lineRev))) []]
        simp [revAcc_eq, List.append_assoc]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ih outRev []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

private theorem lineFilterStepRev_append (keep : List UInt8 → Bool)
    (outRev lineRev c1 c2 : List UInt8) :
    let r1 := lineFilterStepRev keep outRev lineRev c1
    let r2 := lineFilterStepRev keep [] (revAcc [] r1.2) c2
    (r1.1 ++ r2.1, r2.2) = lineFilterStepRev keep outRev lineRev (c1 ++ c2) := by
  induction c1 generalizing outRev lineRev with
  | nil =>
    simp only [List.nil_append, lineFilterStepRev, revAcc_eq, List.append_nil, List.reverse_reverse]
    exact lineFilterStepRev_outRev keep outRev lineRev c2
  | cons b rest ih =>
    simp only [List.cons_append, lineFilterStepRev]
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      by_cases hk : keep (revAcc [] (b :: lineRev)) = true
      · simp only [hk, ↓reduceIte]
        exact ih (revAcc outRev (revAcc [] (b :: lineRev))) []
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ih outRev []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

private theorem lineFilterStepChunk_append (keep : List UInt8 → Bool)
    (carry c1 c2 : List UInt8) :
    let (out1, carry1) := lineFilterStepChunk keep carry c1
    let (out2, carry2) := lineFilterStepChunk keep carry1 c2
    (out1 ++ out2, carry2) = lineFilterStepChunk keep carry (c1 ++ c2) := by
  simpa [lineFilterStepChunk] using lineFilterStepRev_append keep [] (revAcc [] carry) c1 c2

private theorem lineFilterStepRev_carry_indep (p q : List UInt8 → Bool)
    (out1 out2 lineRev chunk : List UInt8) :
    (lineFilterStepRev p out1 lineRev chunk).2 =
      (lineFilterStepRev q out2 lineRev chunk).2 := by
  induction chunk generalizing out1 out2 lineRev with
  | nil => rfl
  | cons b rest ih =>
    unfold lineFilterStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      exact ih _ _ []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih out1 out2 (b :: lineRev)

private theorem lineFilterStepRev_const_false (outRev lineRev chunk : List UInt8) :
    (lineFilterStepRev (fun _ => false) outRev lineRev chunk).1 = outRev.reverse := by
  induction chunk generalizing outRev lineRev with
  | nil => simp [lineFilterStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold lineFilterStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte, Bool.false_eq_true]
      exact ih outRev []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact ih outRev (b :: lineRev)

private theorem lineFilterStepRev_const_true (outRev lineRev chunk : List UInt8) :
    let r := lineFilterStepRev (fun _ => true) outRev lineRev chunk
    r.1 ++ r.2 = outRev.reverse ++ lineRev.reverse ++ chunk := by
  induction chunk generalizing outRev lineRev with
  | nil => simp [lineFilterStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold lineFilterStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      simpa [revAcc_eq, List.reverse_cons, List.append_assoc] using
        ih (revAcc outRev (revAcc [] (b :: lineRev))) []
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, List.append_assoc] using ih outRev (b :: lineRev)

private theorem lineFilterStepRev_complement_length (p : List UInt8 → Bool)
    (out1 out2 lineRev chunk : List UInt8) :
    let r1 := lineFilterStepRev p out1 lineRev chunk
    let r2 := lineFilterStepRev (fun l => !p l) out2 lineRev chunk
    r1.1.length + r2.1.length + r2.2.length =
      out1.length + out2.length + lineRev.length + chunk.length := by
  induction chunk generalizing out1 out2 lineRev with
  | nil =>
    simp [lineFilterStepRev, revAcc_eq]
  | cons b rest ih =>
    unfold lineFilterStepRev
    by_cases hnl : isNewlineByte b = true
    · simp only [hnl, ↓reduceIte]
      cases hp : p (revAcc [] (b :: lineRev)) with
      | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have h := ih (revAcc out1 (revAcc [] (b :: lineRev))) out2 []
        simp only [revAcc_eq, List.append_nil, List.length_append, List.length_reverse,
          List.length_cons, List.length_nil] at h ⊢
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        have h := ih out1 (revAcc out2 (revAcc [] (b :: lineRev))) []
        simp only [revAcc_eq, List.append_nil, List.length_append, List.length_reverse,
          List.length_cons, List.length_nil] at h ⊢
        omega
    · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      have h := ih out1 out2 (b :: lineRev)
      simp only [List.length_cons] at h ⊢
      omega

private theorem lineFilterStepRev_no_newline (keep : List UInt8 → Bool)
    (outRev lineRev chunk : List UInt8) (h : ∀ b ∈ chunk, isNewlineByte b = false) :
    lineFilterStepRev keep outRev lineRev chunk =
      (outRev.reverse, lineRev.reverse ++ chunk) := by
  induction chunk generalizing lineRev with
  | nil => simp [lineFilterStepRev, revAcc_eq]
  | cons b rest ih =>
    have hb : isNewlineByte b = false := h b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, isNewlineByte x = false :=
      fun x hx => h x (List.mem_cons_of_mem b hx)
    unfold lineFilterStepRev
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: lineRev) hrest

private theorem lineFilterStepChunk_no_newline (keep : List UInt8 → Bool)
    (line : List UInt8) (h : ∀ b ∈ line, isNewlineByte b = false) :
    lineFilterStepChunk keep [] line = ([], line) := by
  simpa [lineFilterStepChunk, revAcc_eq] using lineFilterStepRev_no_newline keep [] [] line h

private theorem lineFilterStepChunk_single_line (keep : List UInt8 → Bool)
    (body : List UInt8) (nl : UInt8)
    (hbody : ∀ b ∈ body, isNewlineByte b = false) (hnl : isNewlineByte nl = true) :
    lineFilterStepChunk keep [] (body ++ [nl]) =
      (if keep (body ++ [nl]) then body ++ [nl] else [], []) := by
  have h1 := lineFilterStepChunk_append keep [] body [nl]
  rw [lineFilterStepChunk_no_newline keep body hbody] at h1
  dsimp only at h1
  rw [← h1]
  unfold lineFilterStepChunk lineFilterStepRev
  simp only [hnl, ↓reduceIte, revAcc_eq, List.append_nil, List.reverse_cons, List.reverse_reverse,
    List.nil_append]
  cases keep (body ++ [nl]) <;> simp [lineFilterStepRev, revAcc_eq]

private theorem lineFilterStepRev_carry_no_newline (keep : List UInt8 → Bool)
    (outRev lineRev chunk : List UInt8) (hLine : ∀ b ∈ lineRev, isNewlineByte b = false) :
    ∀ b ∈ (lineFilterStepRev keep outRev lineRev chunk).2, isNewlineByte b = false := by
  induction chunk generalizing outRev lineRev with
  | nil =>
    intro b hb
    simp only [lineFilterStepRev, revAcc_eq, List.append_nil, List.mem_reverse] at hb
    exact hLine b hb
  | cons b rest ih =>
    unfold lineFilterStepRev
    cases hnl : isNewlineByte b with
    | true =>
      simp only [↓reduceIte]
      exact ih _ [] (fun _ hx => nomatch hx)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih outRev (b :: lineRev) fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnl
      · exact hLine x hx'

private theorem lineFilterStepRev_comp (p q : List UInt8 → Bool)
    (lineRev chunk : List UInt8) (hLine : ∀ b ∈ lineRev, isNewlineByte b = false) :
    let (outQ, carryQ) := lineFilterStepRev q [] lineRev chunk
    let (outPQ, carryPQ) := lineFilterStepRev (fun l => p l && q l) [] lineRev chunk
    lineFilterStepChunk p [] outQ = (outPQ, []) ∧ carryQ = carryPQ := by
  induction chunk generalizing lineRev with
  | nil =>
    simp [lineFilterStepRev, lineFilterStepChunk, revAcc_eq]
  | cons b rest ih =>
    unfold lineFilterStepRev
    cases hnl : isNewlineByte b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih (b :: lineRev) fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnl
      · exact hLine x hx'
    | true =>
      simp only [↓reduceIte]
      have hsub := ih [] (fun _ hx => nomatch hx)
      dsimp only at hsub ⊢
      have hbody : ∀ x ∈ lineRev.reverse, isNewlineByte x = false := by
        intro x hx
        exact hLine x (List.mem_reverse.mp hx)
      have hlineRev : revAcc [] (b :: lineRev) = lineRev.reverse ++ [b] := by
        simp [revAcc_eq, List.reverse_cons]
      have hsingle := lineFilterStepChunk_single_line p lineRev.reverse b hbody hnl
      rw [← hlineRev] at hsingle
      cases hq : q (revAcc [] (b :: lineRev)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        exact hsub
      | true =>
        simp only [↓reduceIte, Bool.and_true]
        rw [← lineFilterStepRev_outRev q (revAcc [] (revAcc [] (b :: lineRev))) [] rest]
        have hrr : (revAcc [] (revAcc [] (b :: lineRev))).reverse = revAcc [] (b :: lineRev) := by
          simp [revAcc_eq]
        rw [hrr]
        have happ := lineFilterStepChunk_append p [] (revAcc [] (b :: lineRev))
          (lineFilterStepRev q [] [] rest).1
        rw [hsingle] at happ
        dsimp only at happ
        rw [← happ, hsub.1]
        cases hp : p (revAcc [] (b :: lineRev)) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact ⟨trivial, hsub.2⟩
        | true =>
          simp only [↓reduceIte]
          rw [← lineFilterStepRev_outRev (fun l => p l && q l)
            (revAcc [] (revAcc [] (b :: lineRev))) [] rest]
          rw [hrr]
          exact ⟨rfl, hsub.2⟩

private theorem lineFilterAll_comp (p q : List UInt8 → Bool) (bs : List UInt8) :
    lineFilterAll p (lineFilterAll q bs) = lineFilterAll (fun l => p l && q l) bs := by
  unfold lineFilterAll lineFilterStepChunk
  dsimp only
  have hcomp := lineFilterStepRev_comp p q [] bs (fun _ hx => nomatch hx)
  have hcarryNoNl : ∀ b ∈ (lineFilterStepRev q [] [] bs).2, isNewlineByte b = false :=
    lineFilterStepRev_carry_no_newline q [] [] bs (fun _ hx => nomatch hx)
  dsimp only at hcomp
  simp only [revAcc_eq, List.reverse_nil, List.append_nil] at hcomp ⊢
  rcases hcomp with ⟨hout, hcarry⟩
  have happ := lineFilterStepChunk_append p [] (lineFilterStepRev q [] [] bs).1
    (lineFilterFlushCarry q (lineFilterStepRev q [] [] bs).2)
  rw [hout] at happ
  dsimp only at happ
  have hflushNoNl : ∀ b ∈ lineFilterFlushCarry q (lineFilterStepRev q [] [] bs).2,
      isNewlineByte b = false := by
    intro b hb
    unfold lineFilterFlushCarry at hb
    cases hc : (lineFilterStepRev q [] [] bs).2 with
    | nil => rw [hc] at hb; nomatch hb
    | cons c cs =>
      rw [hc] at hb hcarryNoNl
      cases hq : q (c :: cs) with
      | false => simp [hq] at hb
      | true =>
        simp only [hq, ↓reduceIte] at hb
        exact hcarryNoNl b hb
  rw [lineFilterStepChunk_no_newline p _ hflushNoNl] at happ
  dsimp only at happ
  simp only [List.append_nil] at happ
  unfold lineFilterStepChunk at happ
  simp only [revAcc_eq, List.reverse_nil, List.append_nil] at happ
  rw [← happ, ← hcarry]
  congr 1
  unfold lineFilterFlushCarry
  cases hc : (lineFilterStepRev q [] [] bs).2 with
  | nil => rfl
  | cons c cs =>
    cases hq : q (c :: cs) with
    | false => simp [hq]
    | true =>
      cases hp : p (c :: cs) <;> simp [hq, hp]

/-- Flushing an empty trailing carry always emits `[]`. -/
theorem grepvFlushCarry_nil (needle : List UInt8) :
    grepvFlushCarry needle [] = [] := rfl

/-- When `needle = []`, `listContains [] carry = true`, so flushing any carry emits `[]`. -/
theorem grepvFlushCarry_empty_needle (carry : List UInt8) :
    grepvFlushCarry [] carry = [] := by
  cases carry with
  | nil => rfl
  | cons b rest => simp [grepvFlushCarry, listContains_nil]

/-- Empty input always emits `[]` for any `needle`. -/
theorem grepvAll_nil (needle : List UInt8) :
    grepvAll needle [] = [] := rfl

/-- **Chunk-boundary invariance of streaming `ix-grepv`:** splitting a byte stream across
arbitrary chunk boundaries `c1 ++ c2` (such as 4,093-byte `PF_R` slabs) produces the exact
same emitted bytes and trailing carry as filtering `c1 ++ c2` at once. -/
theorem grepvStepChunk_append (needle carry c1 c2 : List UInt8) :
    let (out1, carry1) := grepvStepChunk needle carry c1
    let (out2, carry2) := grepvStepChunk needle carry1 c2
    (out1 ++ out2, carry2) = grepvStepChunk needle carry (c1 ++ c2) := by
  simpa [grepvStepChunk_eq_lineFilter] using
    lineFilterStepChunk_append (fun l => !listContains needle l) carry c1 c2

/-- **End-to-end 2-chunk streaming `ix-grepv` equivalence:** streaming `c1` then `c2` and
flushing the final carry yields the exact same output bytes as `grepvAll needle (c1 ++ c2)`. -/
theorem grepvAll_append (needle c1 c2 : List UInt8) :
    let (out1, carry1) := grepvStepChunk needle [] c1
    let (out2, carry2) := grepvStepChunk needle carry1 c2
    out1 ++ out2 ++ grepvFlushCarry needle carry2 = grepvAll needle (c1 ++ c2) := by
  have h := grepvStepChunk_append needle [] c1 c2
  dsimp only [grepvAll] at h ⊢
  rw [listApp_eq, ← h]

/-- **Empty-needle annihilation (`ix-grepv`):** since `listContains [] line = true` for every
line, `grepvAll [] bs = []` for every byte stream `bs`. -/
theorem grepvAll_empty_needle (bs : List UInt8) :
    grepvAll [] bs = [] := by
  rw [grepvAll_eq_lineFilter]
  unfold lineFilterAll lineFilterStepChunk
  dsimp only
  have hpred : (fun l => !listContains [] l) = (fun _ => false) := by
    funext l; simp [listContains_nil]
  rw [hpred]
  have hout := lineFilterStepRev_const_false [] (revAcc [] []) bs
  have hflush : ∀ c, lineFilterFlushCarry (fun _ => false) c = [] := fun c => by
    cases c <;> rfl
  rw [hout, hflush]
  rfl

/-- **Empty-needle identity (`ix-grep` duality counterpart):** since `listContains [] line = true`
for every line, `IxOS.Stream.grepAll [] bs = bs` for every byte stream `bs`. -/
theorem grepAll_empty_needle (bs : List UInt8) :
    IxOS.Stream.grepAll [] bs = bs := by
  rw [stream_grepAll_eq_lineFilter]
  unfold lineFilterAll lineFilterStepChunk
  dsimp only
  have hpred : listContains [] = (fun _ => true) := by
    funext l; exact listContains_nil l
  rw [hpred]
  have htot := lineFilterStepRev_const_true [] (revAcc [] []) bs
  have hflush : ∀ c, lineFilterFlushCarry (fun _ => true) c = c := fun c => by
    cases c <;> rfl
  rw [hflush]
  simpa [revAcc_eq] using htot

/-- **Carry identity between `ix-grep` and `ix-grepv`:** both streaming filters always leave
the exact same trailing partial-line carry after any chunk. -/
theorem grepStepChunk_grepvStepChunk_carry (needle carry chunk : List UInt8) :
    (IxOS.Stream.grepStepChunk needle carry chunk).2 =
      (grepvStepChunk needle carry chunk).2 := by
  rw [stream_grepStepChunk_eq_lineFilter, grepvStepChunk_eq_lineFilter]
  exact lineFilterStepRev_carry_indep (listContains needle) (fun l => !listContains needle l)
    [] [] (revAcc [] carry) chunk

/-- **Step-level byte conservation between `ix-grep` and `ix-grepv`:** across any `carry` and
`chunk`, the bytes emitted by `grepStepChunk`, the bytes emitted by `grepvStepChunk`, and the
shared trailing carry sum to `carry.length + chunk.length`. -/
theorem grepStepChunk_grepvStepChunk_length (needle carry chunk : List UInt8) :
    (IxOS.Stream.grepStepChunk needle carry chunk).1.length +
    (grepvStepChunk needle carry chunk).1.length +
    (grepvStepChunk needle carry chunk).2.length =
    carry.length + chunk.length := by
  rw [stream_grepStepChunk_eq_lineFilter, grepvStepChunk_eq_lineFilter]
  have h := lineFilterStepRev_complement_length (listContains needle)
    [] [] (revAcc [] carry) chunk
  simpa [lineFilterStepChunk, revAcc_eq] using h

/-- **Trailing carry partition between `ix-grep` and `ix-grepv`:** on any `carry`, one of
`grepFlushCarry` / `grepvFlushCarry` emits `carry` and the other emits `[]`. -/
theorem grepFlushCarry_grepvFlushCarry_partition (needle carry : List UInt8) :
    (IxOS.Stream.grepFlushCarry needle carry = carry ∧ grepvFlushCarry needle carry = []) ∨
    (IxOS.Stream.grepFlushCarry needle carry = [] ∧ grepvFlushCarry needle carry = carry) := by
  cases carry with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons b rest =>
    unfold IxOS.Stream.grepFlushCarry grepvFlushCarry
    cases h : listContains needle (b :: rest) with
    | true => exact Or.inl ⟨by simp, by simp⟩
    | false => exact Or.inr ⟨by simp, by simp⟩

/-- **Trailing carry length conservation:** `grepFlushCarry` and `grepvFlushCarry` partition
the carry's byte length exactly. -/
theorem grepFlushCarry_grepvFlushCarry_length (needle carry : List UInt8) :
    (IxOS.Stream.grepFlushCarry needle carry).length +
    (grepvFlushCarry needle carry).length = carry.length := by
  rcases grepFlushCarry_grepvFlushCarry_partition needle carry with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2]

/-- **Global line-partition duality theorem (`ix-grep` + `ix-grepv`):** for every `needle`
and every byte stream `bs`, `IxOS.Stream.grepAll` and `grepvAll` partition the total byte
length of `bs` with zero loss and zero duplication. -/
theorem grepAll_grepvAll_length (needle bs : List UInt8) :
    (IxOS.Stream.grepAll needle bs).length + (grepvAll needle bs).length = bs.length := by
  unfold IxOS.Stream.grepAll grepvAll
  dsimp only
  rw [listApp_eq, List.length_append, List.length_append]
  have hcarry := grepStepChunk_grepvStepChunk_carry needle [] bs
  have hstep := grepStepChunk_grepvStepChunk_length needle [] bs
  have hflush := grepFlushCarry_grepvFlushCarry_length needle (grepvStepChunk needle [] bs).2
  rw [hcarry]
  simp only [List.length_nil, Nat.zero_add] at hstep
  omega

/-- **Length bound:** `grepvAll needle bs` never exceeds the input stream length. -/
theorem grepvAll_length_le (needle bs : List UInt8) :
    (grepvAll needle bs).length ≤ bs.length := by
  have h := grepAll_grepvAll_length needle bs
  omega

/-- **Exact single-line specification (`ix-grepv`):** on any `\n`-terminated single line
`body ++ [nl]` (no `\n` inside `body`), `grepvAll` emits the line iff `!listContains needle line`. -/
theorem grepvAll_single_line (needle body : List UInt8) (nl : UInt8)
    (hbody : ∀ b ∈ body, isNewlineByte b = false) (hnl : isNewlineByte nl = true) :
    grepvAll needle (body ++ [nl]) =
      if !listContains needle (body ++ [nl]) then body ++ [nl] else [] := by
  rw [grepvAll_eq_lineFilter]
  unfold lineFilterAll
  rw [lineFilterStepChunk_single_line (fun l => !listContains needle l) body nl hbody hnl]
  simp [lineFilterFlushCarry]

/-- **Exact single-line specification (`ix-grep`):** on any `\n`-terminated single line
`body ++ [nl]` (no `\n` inside `body`), `IxOS.Stream.grepAll` emits the line iff
`listContains needle line`. -/
theorem grepAll_single_line (needle body : List UInt8) (nl : UInt8)
    (hbody : ∀ b ∈ body, isNewlineByte b = false) (hnl : isNewlineByte nl = true) :
    IxOS.Stream.grepAll needle (body ++ [nl]) =
      if listContains needle (body ++ [nl]) then body ++ [nl] else [] := by
  rw [stream_grepAll_eq_lineFilter]
  unfold lineFilterAll
  rw [lineFilterStepChunk_single_line (listContains needle) body nl hbody hnl]
  simp [lineFilterFlushCarry]

/-- **Exact single-line partition duality (`\n`-terminated line):** on any single `\n`-terminated
line `body ++ [nl]` (no `\n` inside `body`, `isNewlineByte nl = true`), `IxOS.Stream.grepAll`
and `grepvAll` partition it cleanly — one emits the entire line and the other emits `[]`. -/
theorem grepAll_grepvAll_single_line_partition (needle body : List UInt8) (nl : UInt8)
    (hbody : ∀ b ∈ body, isNewlineByte b = false) (hnl : isNewlineByte nl = true) :
    (IxOS.Stream.grepAll needle (body ++ [nl]) = body ++ [nl] ∧
      grepvAll needle (body ++ [nl]) = []) ∨
    (IxOS.Stream.grepAll needle (body ++ [nl]) = [] ∧
      grepvAll needle (body ++ [nl]) = body ++ [nl]) := by
  rw [grepAll_single_line needle body nl hbody hnl,
      grepvAll_single_line needle body nl hbody hnl]
  cases listContains needle (body ++ [nl]) with
  | true => exact Or.inl ⟨by simp, by simp⟩
  | false => exact Or.inr ⟨by simp, by simp⟩

/-- **Exact partial-line specification (`ix-grepv`):** on any byte sequence `line` containing no
`\n` bytes, `grepvAll` equals `grepvFlushCarry needle line`. -/
theorem grepvAll_no_newline (needle line : List UInt8)
    (hline : ∀ b ∈ line, isNewlineByte b = false) :
    grepvAll needle line = grepvFlushCarry needle line := by
  rw [grepvAll_eq_lineFilter]
  unfold lineFilterAll
  rw [lineFilterStepChunk_no_newline (fun l => !listContains needle l) line hline]
  rfl

/-- **Exact partial-line partition duality (no `\n`):** on any byte sequence `line` containing
no `\n` bytes, `IxOS.Stream.grepAll` and `grepvAll` partition it cleanly — one emits `line`
and the other emits `[]`. -/
theorem grepAll_grepvAll_no_newline_partition (needle line : List UInt8)
    (hline : ∀ b ∈ line, isNewlineByte b = false) :
    (IxOS.Stream.grepAll needle line = line ∧ grepvAll needle line = []) ∨
    (IxOS.Stream.grepAll needle line = [] ∧ grepvAll needle line = line) := by
  rw [stream_grepAll_eq_lineFilter, grepvAll_eq_lineFilter]
  unfold lineFilterAll
  rw [lineFilterStepChunk_no_newline (listContains needle) line hline,
      lineFilterStepChunk_no_newline (fun l => !listContains needle l) line hline]
  dsimp only
  simp only [List.nil_append]
  exact grepFlushCarry_grepvFlushCarry_partition needle line

/-- **Idempotence theorem:** filtering out `needle` twice yields the exact same bytes as
filtering out `needle` once. -/
theorem grepvAll_idem (needle bs : List UInt8) :
    grepvAll needle (grepvAll needle bs) = grepvAll needle bs := by
  rw [grepvAll_eq_lineFilter, grepvAll_eq_lineFilter, lineFilterAll_comp]
  have hpred : (fun l => (!listContains needle l) && (!listContains needle l)) =
      (fun l => !listContains needle l) := by
    funext l; cases listContains needle l <;> rfl
  rw [hpred]

/-- **Mutual orthogonality (`grep ∘ grepv = ∅`):** running `IxOS.Stream.grepAll needle` on the
output of `grepvAll needle` always emits `[]` (no surviving line contains `needle`). -/
theorem grepAll_grepvAll_eq_nil (needle bs : List UInt8) :
    IxOS.Stream.grepAll needle (grepvAll needle bs) = [] := by
  rw [stream_grepAll_eq_lineFilter, grepvAll_eq_lineFilter, lineFilterAll_comp]
  have hpred : (fun l => listContains needle l && !listContains needle l) = (fun _ => false) := by
    funext l; cases listContains needle l <;> rfl
  rw [hpred]
  unfold lineFilterAll lineFilterStepChunk
  dsimp only
  have hout := lineFilterStepRev_const_false [] (revAcc [] []) bs
  have hflush : ∀ c, lineFilterFlushCarry (fun _ => false) c = [] := fun c => by
    cases c <;> rfl
  rw [hout, hflush]
  rfl

/-- **Symmetric mutual orthogonality (`grepv ∘ grep = ∅`):** running `grepvAll needle` on the
output of `IxOS.Stream.grepAll needle` always emits `[]`. -/
theorem grepvAll_grepAll_eq_nil (needle bs : List UInt8) :
    grepvAll needle (IxOS.Stream.grepAll needle bs) = [] := by
  rw [grepvAll_eq_lineFilter, stream_grepAll_eq_lineFilter, lineFilterAll_comp]
  have hpred : (fun l => !listContains needle l && listContains needle l) = (fun _ => false) := by
    funext l; cases listContains needle l <;> rfl
  rw [hpred]
  unfold lineFilterAll lineFilterStepChunk
  dsimp only
  have hout := lineFilterStepRev_const_false [] (revAcc [] []) bs
  have hflush : ∀ c, lineFilterFlushCarry (fun _ => false) c = [] := fun c => by
    cases c <;> rfl
  rw [hout, hflush]
  rfl

/-! ## 3. Pure-Ix Actor State Machine & Driver (`runStreamGrepvDyn`) -/

/-- State machine for `runStreamGrepvDyn` (`init` is nullary constructor tag 0). -/
inductive GrepvState where
  | init
  | waitIn      (needle carry : List UInt8) (outBytes outChunks : UInt64)
  | sendPending (needle carry : List UInt8) (pending : List ByteArray)
                (outBytes outChunks : UInt64)
  | sendFlush   (pending : List ByteArray) (outBytes outChunks : UInt64)
  | afterEof    (outBytes outChunks : UInt64)
  | afterErr    (errno : UInt64)
  | done        (code : UInt64)

/-- Reusable pure-Ix **Parameterized Chunk-Invariant Streaming Inverted Line Grep** actor driver
(`ix-grepv`, `capStreamXformDyn`):
- Starts on `okCfg (StreamConfig.pattern needleStr) _`, converts `needleStr` once to `List UInt8`,
  and maintains the cross-chunk partial-line `carry : List UInt8`. Fails closed with `errInval`
  (`22`) on non-`.pattern` config or unexpected startup event.
- `ch0` = `StreamIn` (`StreamMsg`), `ch1` = `StreamOut` (`StreamMsg`).
- Runs `grepvStepChunk` on every incoming chunk, splits emitted bytes via `splitChunks`
  (`≤ maxChunkBytes` = 4,093B slabs), flushes `grepvFlushCarry` on `eof`, logs
  `tag=707 (outBytes, outChunks)` on clean `eof`, logs `tag=709 (errno, 0)` on upstream
  `StreamMsg.err`, and exits `32` (`EPIPE`) on downstream close. -/
def runStreamGrepvDyn (st : GrepvState) (ev : StreamActorEvent) :
    StreamActorStep GrepvState :=
  match st with
  | GrepvState.init =>
    match ev with
    | StreamActorEvent.okCfg (StreamConfig.pattern needleStr) _ =>
      StreamActorStep.recv 0 (GrepvState.waitIn needleStr.toByteArray.data.toList [] 0 0)
    | _ => StreamActorStep.exit errInval
  | GrepvState.waitIn needle carry outBytes outChunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let (outList, carry') := grepvStepChunk needle carry data.data.toList
        match splitChunks outList maxChunkBytes 4096 with
        | [] =>
          StreamActorStep.recv 0 (GrepvState.waitIn needle carry' outBytes outChunks)
        | first :: rest =>
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (GrepvState.sendPending needle carry' rest (outBytes + n) (outChunks + 1))
      | StreamMsg.eof _ _ =>
        let flushed := grepvFlushCarry needle carry
        match splitChunks flushed maxChunkBytes 4096 with
        | [] =>
          StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
            (GrepvState.afterEof outBytes outChunks)
        | first :: rest =>
          let n := byteArrayLenU64 first
          StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks first)
            (GrepvState.sendFlush rest (outBytes + n) (outChunks + 1))
      | StreamMsg.err e =>
        StreamActorStep.sendFrozen 1 (StreamMsg.err e) (GrepvState.afterErr e)
    | _ => StreamActorStep.exit 32
  | GrepvState.sendPending needle carry pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.recv 0 (GrepvState.waitIn needle carry outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepvState.sendPending needle carry rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | GrepvState.sendFlush pending outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      match pending with
      | [] =>
        StreamActorStep.sendFrozen 1 (StreamMsg.eof outBytes outChunks)
          (GrepvState.afterEof outBytes outChunks)
      | nextChunk :: rest =>
        let n := byteArrayLenU64 nextChunk
        StreamActorStep.sendFrozen 1 (StreamMsg.chunk outChunks nextChunk)
          (GrepvState.sendFlush rest (outBytes + n) (outChunks + 1))
    | _ => StreamActorStep.exit 32
  | GrepvState.afterEof outBytes outChunks =>
    match ev with
    | StreamActorEvent.okWord _ =>
      StreamActorStep.log 707 outBytes outChunks (GrepvState.done 0)
    | _ => StreamActorStep.exit 32
  | GrepvState.afterErr e =>
    StreamActorStep.log 709 e 0 (GrepvState.done e)
  | GrepvState.done code =>
    StreamActorStep.exit code

/-- Fail-closed startup: non-`.pattern` `StreamConfig` variants cause `runStreamGrepvDyn` to
exit immediately with `errInval` (`22`). -/
theorem runStreamGrepvDyn_invalid_cfg (cfg : StreamConfig) (info : UInt64)
    (h : ∀ s, cfg ≠ StreamConfig.pattern s) :
    runStreamGrepvDyn GrepvState.init (StreamActorEvent.okCfg cfg info) =
    StreamActorStep.exit errInval := by
  cases cfg with
  | file _ => rfl
  | pattern s => exact absurd rfl (h s)
  | pair _ _ => rfl

/-- Fail-closed startup: bare `StreamActorEvent.init` (missing `StreamConfig`) causes
`runStreamGrepvDyn` to exit immediately with `errInval` (`22`). -/
theorem runStreamGrepvDyn_unexpected_init :
    runStreamGrepvDyn GrepvState.init StreamActorEvent.init =
    StreamActorStep.exit errInval := rfl

end IxOS.Util.Grepv
