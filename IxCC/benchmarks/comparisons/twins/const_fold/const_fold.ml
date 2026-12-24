(* IxCC benchmark twin, OCaml: fixture `const_fold` (rung K3).

   Ports IxCC/benchmarks/fixtures/const_fold/ConstFold.lean (Lean's
   tests/compile_bench/const_fold.lean, upstream variant): `Expr`,
   `mkExpr`, `appendAdd`, `appendMul`, `reassoc`, `constFolding`, `eval`,
   `entry` and `main`. The same expression variant and the same
   recursions: `reassoc` and `constFolding` fold both subterms first and
   then match, with the match cases in Lean's order. (`size` and
   `toStringAux` are not reachable from `entry` and are left out.)

   Numeric domain: OCaml int (63-bit signed). `mkExpr` builds only `Add`,
   `Val` and `Var` nodes (no `Mul`), so every value is a sum of at most 2^n
   leaves each at most n + 1; test n = 15 ("93011 93011"), bench n = 23
   ("29607646 29607646"). Lean's `v - 1` on Nat truncates at 0, and so does
   [pred0] (`mkExpr` does reach v = 0).

   Stack: `appendAdd` and `constFolding` recurse along the reassociated
   right spine, about 2^n frames deep (some 8 * 10^6 at bench size; Lean
   needs LEAN_STACK_SIZE_KB=4194304 here). OCaml 5 code runs on its own
   growable stack (OCAMLRUNPARAM l=, default 128M words = 1 GiB); see
   STATUS.md for what the bench size needs.

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 const_fold.ml -o const_fold *)

type expr = Var of int | Val of int | Add of expr * expr | Mul of expr * expr

(* Nat subtraction of 1, truncated at zero. *)
let pred0 v = if v = 0 then 0 else v - 1

let rec mk_expr n v =
  if n = 0 then if v = 0 then Var 1 else Val v
  else Add (mk_expr (n - 1) (v + 1), mk_expr (n - 1) (pred0 v))

let rec append_add e1 e3 =
  match e1 with Add (e1, e2) -> Add (e1, append_add e2 e3) | e1 -> Add (e1, e3)

let rec append_mul e1 e3 =
  match e1 with Mul (e1, e2) -> Mul (e1, append_mul e2 e3) | e1 -> Mul (e1, e3)

let rec reassoc = function
  | Add (e1, e2) ->
      let e1' = reassoc e1 in
      let e2' = reassoc e2 in
      append_add e1' e2'
  | Mul (e1, e2) ->
      let e1' = reassoc e1 in
      let e2' = reassoc e2 in
      append_mul e1' e2'
  | e -> e

let rec const_folding = function
  | Add (e1, e2) -> (
      let e1 = const_folding e1 in
      let e2 = const_folding e2 in
      match (e1, e2) with
      | Val a, Val b -> Val (a + b)
      | Val a, Add (e, Val b) -> Add (Val (a + b), e)
      | Val a, Add (Val b, e) -> Add (Val (a + b), e)
      | _, _ -> Add (e1, e2))
  | Mul (e1, e2) -> (
      let e1 = const_folding e1 in
      let e2 = const_folding e2 in
      match (e1, e2) with
      | Val a, Val b -> Val (a * b)
      | Val a, Mul (e, Val b) -> Mul (Val (a * b), e)
      | Val a, Mul (Val b, e) -> Mul (Val (a * b), e)
      | _, _ -> Mul (e1, e2))
  | e -> e

let rec eval = function
  | Var _ -> 0
  | Val v -> v
  | Add (l, r) -> eval l + eval r
  | Mul (l, r) -> eval l * eval r

let entry n =
  let e = mk_expr n 1 in
  let v1 = eval e in
  let v2 = eval (const_folding (reassoc e)) in
  (v1, v2)

let usage () =
  prerr_endline "usage: const_fold N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] ->
      let v1, v2 = entry (nat_arg n) in
      Printf.printf "%d %d\n" v1 v2
  | _ -> usage ()
