import IxCC.Lam.Erase.Term
import IxCC.Lam.Proof.Spine
import IxCC.Lam.Proof.Mono

/-! # Erasure's array conversions, in Lam

The two conversion loops erasure emits (`Erase.ofListBody`, `Erase.toListBody`), on their inputs:
`ofListLoop` turns a `List` value under the conversion's keys into the array value of its elements
(`ofList_call_eval`), and `toListLoop` an array value into the `List` value of its elements
(`toList_call_eval`). Each needs a clock above the length (one closure entry per element) and is
otherwise exact: it neither traps nor sticks on such an input. -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Sem (Result ClockMono)

/-- A `List` value of Lam: `cons` cells under `consK` ending in `nil` under `nilK`, with its
elements. -/
inductive LamSpine (nilK consK : Key.CtorKey) : Val → List Val → Prop
  | nil : LamSpine nilK consK (.con nilK []) []
  | cons {x t : Val} {xs : List Val} : LamSpine nilK consK t xs →
      LamSpine nilK consK (.con consK [x, t]) (x :: xs)

section Prims

variable (K : Known)

theorem primResult_push (xs : List Val) (x : Val) :
    primResult K (.arr .push) [.con .arr xs, x] = .ok (.con .arr (xs ++ [x])) := rfl

theorem primResult_empty :
    primResult K (.arr .empty) [.lit (.nat 0)] = .ok (.con .arr []) := rfl

theorem primResult_size (xs : List Val) :
    primResult K (.arr .size) [.con .arr xs] = .ok (.lit (.nat xs.length)) := rfl

theorem primResult_get {xs : List Val} {j : Nat} {x : Val} (h : xs[j]? = some x) :
    primResult K (.arr .get) [.con .arr xs, .lit (.nat j)] = .ok x := by
  simp [primResult, natArgs, arrResult, Src.ArrOp.eval, model, Val.asArr, Val.asNat, h]

end Prims

section Loops

variable {P : Program} {g : GlobalId}

/-- A closed λ-telescope evaluates to its closure at every clock. -/
theorem eval_lam2 (k : Nat) (ρ : Env) (b : Term) :
    Lam.eval P k ρ (Term.lams [.strict, .strict] b) = .ok (.clos ρ (.lam .strict .many b)) := by
  show Lam.eval P k ρ (.lam .strict .many (.lam .strict .many b)) = _
  rw [Lam.eval_lam]

theorem eval_lam3 (k : Nat) (ρ : Env) (b : Term) :
    Lam.eval P k ρ (Term.lams [.strict, .strict, .strict] b) =
      .ok (.clos ρ (.lam .strict .many (.lam .strict .many b))) := by
  show Lam.eval P k ρ (.lam .strict .many (.lam .strict .many (.lam .strict .many b))) = _
  rw [Lam.eval_lam]

/-- `glob g` at clock `k + 1` is the closure of its closed body. -/
theorem eval_glob_body {gl : Global} (hgl : P.global? g = some gl) (k : Nat) (ρ : Env) :
    Lam.eval P (k + 1) ρ (.glob g) = Lam.eval P k [] gl.body := by
  rw [Lam.eval_glob, hgl]

variable {nilK consK : Key.CtorKey}

/-- **`ofListLoop`'s body**: on a `List` value `l` of `xs` and the array of `ys`, the array of
`ys ++ xs`, at every clock at least the length of `xs`. -/
theorem ofList_case_eval {gl : Global} (hgl : P.global? g = some gl)
    (hbody : gl.body = ofListBody g nilK consK) (hne : nilK ≠ consK) :
    ∀ {l : Val} {xs : List Val}, LamSpine nilK consK l xs → ∀ (ys : List Val) (k : Nat),
      xs.length ≤ k →
      Lam.eval P k [.val (.con .arr ys), .val l] (ofListCase g nilK consK) =
        .ok (.con .arr (ys ++ xs))
  | _, _, .nil, ys, k, _ => by
    rw [ofListCase, Lam.eval_case, Lam.eval_var_of P k _ (s := .val (.con nilK [])) rfl,
      Lam.force_val, Sem.Result.bind_ok]
    show Lam.evalAlts P k _ nilK [] _ none = _
    rw [Lam.evalAlts_cons, if_pos ⟨rfl, rfl⟩]
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.append_nil]
    rw [Lam.eval_var_of P k _ (s := .val (.con .arr ys)) rfl, Lam.force_val]
  | _, _, .cons (x := x) (t := t) (xs := xs) ht, ys, k, hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [ofListCase, Lam.eval_case, Lam.eval_var_of P _ _ (s := .val (.con consK [x, t])) rfl,
      Lam.force_val, Sem.Result.bind_ok]
    show Lam.evalAlts P (k' + 1) _ consK [x, t] _ none = _
    rw [Lam.evalAlts_cons, if_neg (fun h => hne h.1), Lam.evalAlts_cons, if_pos ⟨rfl, rfl⟩]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, List.singleton_append]
    rw [Lam.eval_apps, eval_glob_body hgl, hbody, ofListBody, eval_lam2, Sem.Result.bind_ok]
    simp only [Lam.applyArgs_cons, Lam.applyArgs_nil, Lam.argSlot]
    rw [Lam.eval_var_of P _ _ (s := .val t) rfl, Lam.force_val, Sem.Result.bind_ok,
      Sem.Result.bind_ok, Lam.apply_clos]
    show (Lam.eval P k' [.val t] (.lam .strict .many (ofListCase g nilK consK))).bind _ = _
    rw [Lam.eval_lam, Sem.Result.bind_ok]
    simp only [Lam.eval_prim, Lam.evalList_cons, Lam.evalList_nil, Lam.eval_var,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Lam.force_val, Sem.Result.bind_ok,
      primResult_push]
    rw [Lam.apply_clos]
    show (Lam.eval P k' [.val (.con .arr (ys ++ [x])), .val t] (ofListCase g nilK consK)).bind _
      = _
    rw [ofList_case_eval hgl hbody hne ht (ys ++ [x]) k' (by simp at hk; omega),
      Sem.Result.bind_ok, List.append_assoc, List.singleton_append]

/-- **`Array.mk`'s conversion**: on a variable holding a `List` value of `xs`, the array of `xs`,
at every clock above the length. -/
theorem ofList_call_eval {gl : Global} (hgl : P.global? g = some gl)
    (hbody : gl.body = ofListBody g nilK consK) (hne : nilK ≠ consK) {ρ : Env} {i : Nat}
    {l : Val} (hx : ρ[i]? = some (.val l)) {xs : List Val} (hs : LamSpine nilK consK l xs)
    (k : Nat) (hk : xs.length + 1 ≤ k) :
    Lam.eval P k ρ (ofListCall g (.var i)) = .ok (.con .arr xs) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ofListCall, Lam.eval_apps, eval_glob_body hgl, hbody, ofListBody, eval_lam2,
    Sem.Result.bind_ok]
  simp only [Lam.applyArgs_cons, Lam.applyArgs_nil, Lam.argSlot]
  rw [Lam.eval_var_of P _ _ hx, Lam.force_val, Sem.Result.bind_ok, Sem.Result.bind_ok,
    Lam.apply_clos]
  show (Lam.eval P k' [.val l] (.lam .strict .many (ofListCase g nilK consK))).bind _ = _
  rw [Lam.eval_lam, Sem.Result.bind_ok]
  simp only [Lam.eval_prim, Lam.evalList_cons, Lam.evalList_nil, Lam.eval_lit,
    Sem.Result.bind_ok, primResult_empty]
  rw [Lam.apply_clos]
  show (Lam.eval P k' [.val (.con .arr []), .val l] (ofListCase g nilK consK)).bind _ = _
  rw [ofList_case_eval hgl hbody hne hs [] k' (by omega), Sem.Result.bind_ok, List.nil_append]

theorem take_succ_append {α : Type} : ∀ (xs : List α) {j : Nat} (h : j < xs.length) (zs : List α),
    xs.take (j + 1) ++ zs = xs.take j ++ xs[j] :: zs
  | [], _, h, _ => by simp at h
  | a :: as, 0, _, zs => by simp
  | a :: as, j + 1, h, zs => by
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
    rw [take_succ_append as (by simp at h; omega) zs]

variable {zeroK succK : Key.CtorKey}

/-- **`toListLoop`'s body**: on the array of `xs`, an index `i ≤ |xs|` and a `List` value of `zs`,
a `List` value of `take i xs ++ zs`, at every clock at least `i`. -/
theorem toList_case_eval {gl : Global} (hgl : P.global? g = some gl)
    (hbody : gl.body = toListBody g zeroK succK consK)
    (hz : P.known.natZero = some zeroK) (hs : P.known.natSucc = some succK) (hne : zeroK ≠ succK)
    (xs : List Val) :
    ∀ (i : Nat), i ≤ xs.length → ∀ {acc : Val} {zs : List Val}, LamSpine nilK consK acc zs →
      ∀ (k : Nat), i ≤ k →
      ∃ l, Lam.eval P k [.val acc, .val (.lit (.nat i)), .val (.con .arr xs)]
          (toListCase g zeroK succK consK) = .ok l ∧
        LamSpine nilK consK l (xs.take i ++ zs)
  | 0, _, acc, zs, hacc, k, _ => by
    refine ⟨acc, ?_, by simpa using hacc⟩
    rw [toListCase, Lam.eval_case, Lam.eval_var_of P k _ (s := .val (.lit (.nat 0))) rfl,
      Lam.force_val, Sem.Result.bind_ok]
    simp only [Val.asCtor, hz, Option.map_some]
    rw [Lam.evalAlts_cons, if_pos ⟨rfl, rfl⟩]
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    rw [Lam.eval_var_of P k _ (s := .val acc) rfl, Lam.force_val]
  | j + 1, hj, acc, zs, hacc, k, hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hjl : j < xs.length := by omega
    obtain ⟨l, hl, hsp⟩ := toList_case_eval hgl hbody hz hs hne xs j (by omega)
      (LamSpine.cons (x := xs[j]) hacc) k' (by omega)
    refine ⟨l, ?_, ?_⟩
    · rw [toListCase, Lam.eval_case, Lam.eval_var_of P _ _ (s := .val (.lit (.nat (j + 1)))) rfl,
        Lam.force_val, Sem.Result.bind_ok]
      simp only [Val.asCtor, hs, Option.map_some]
      rw [Lam.evalAlts_cons, if_neg (fun h => hne h.1), Lam.evalAlts_cons, if_pos ⟨rfl, rfl⟩]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, List.cons_append]
      rw [Lam.eval_apps, eval_glob_body hgl, hbody, toListBody, eval_lam3, Sem.Result.bind_ok]
      simp only [Lam.applyArgs_cons, Lam.applyArgs_nil, Lam.argSlot]
      rw [Lam.eval_var_of P _ _ (s := .val (.con .arr xs)) rfl, Lam.force_val,
        Sem.Result.bind_ok, Sem.Result.bind_ok, Lam.apply_clos]
      show (Lam.eval P k' [.val (.con .arr xs)]
        (.lam .strict .many (.lam .strict .many (toListCase g zeroK succK consK)))).bind _ = _
      rw [Lam.eval_lam, Sem.Result.bind_ok, Lam.eval_var_of P _ _ (s := .val (.lit (.nat j))) rfl,
        Lam.force_val, Sem.Result.bind_ok, Sem.Result.bind_ok, Lam.apply_clos]
      show (Lam.eval P k' [.val (.lit (.nat j)), .val (.con .arr xs)]
        (.lam .strict .many (toListCase g zeroK succK consK))).bind _ = _
      rw [Lam.eval_lam, Sem.Result.bind_ok]
      simp only [Lam.eval_con, Lam.eval_prim, Lam.evalList_cons, Lam.evalList_nil, Lam.eval_var,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Lam.force_val, Sem.Result.bind_ok,
        primResult_get _ (List.getElem?_eq_getElem hjl)]
      rw [Lam.apply_clos]
      show (Lam.eval P k' _ (toListCase g zeroK succK consK)).bind _ = _
      rw [hl, Sem.Result.bind_ok]
    · rw [take_succ_append xs hjl zs]; exact hsp

/-- **`Array.toList`'s conversion**: on a variable holding the array of `xs`, a `List` value of
`xs`, at every clock above the length. -/
theorem toList_call_eval {gl : Global} (hgl : P.global? g = some gl)
    (hbody : gl.body = toListBody g zeroK succK consK)
    (hz : P.known.natZero = some zeroK) (hs : P.known.natSucc = some succK) (hne : zeroK ≠ succK)
    {ρ : Env} {i : Nat} {xs : List Val} (hx : ρ[i]? = some (.val (.con .arr xs)))
    (k : Nat) (hk : xs.length + 1 ≤ k) :
    ∃ l, Lam.eval P k ρ (toListCall g nilK (.var i)) = .ok l ∧ LamSpine nilK consK l xs := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl, hsp⟩ := toList_case_eval (nilK := nilK) hgl hbody hz hs hne xs xs.length
    (Nat.le_refl _) LamSpine.nil k' (by omega)
  refine ⟨l, ?_, by simpa using hsp⟩
  rw [toListCall, Lam.eval_apps, eval_glob_body hgl, hbody, toListBody, eval_lam3,
    Sem.Result.bind_ok]
  simp only [Lam.applyArgs_cons, Lam.applyArgs_nil, Lam.argSlot]
  rw [Lam.eval_var_of P _ _ hx, Lam.force_val, Sem.Result.bind_ok, Sem.Result.bind_ok,
    Lam.apply_clos]
  show (Lam.eval P k' [.val (.con .arr xs)]
    (.lam .strict .many (.lam .strict .many (toListCase g zeroK succK consK)))).bind _ = _
  rw [Lam.eval_lam, Sem.Result.bind_ok]
  simp only [Lam.eval_prim, Lam.evalList_cons, Lam.evalList_nil, Lam.eval_var_of P _ _ hx,
    Lam.force_val, Sem.Result.bind_ok, primResult_size]
  rw [Lam.apply_clos]
  show (Lam.eval P k' [.val (.lit (.nat xs.length)), .val (.con .arr xs)]
    (.lam .strict .many (toListCase g zeroK succK consK))).bind _ = _
  rw [Lam.eval_lam, Sem.Result.bind_ok]
  simp only [Lam.eval_con, Lam.evalList_nil, Sem.Result.bind_ok]
  rw [Lam.apply_clos]
  show (Lam.eval P k' _ (toListCase g zeroK succK consK)).bind _ = _
  rw [hl, Sem.Result.bind_ok]

end Loops

end IxCC.Lam.Erase.Proof
