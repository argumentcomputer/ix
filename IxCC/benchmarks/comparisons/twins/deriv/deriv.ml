(* IxCC benchmark twin, OCaml: fixture `deriv` (rung K3).

   Ports IxCC/benchmarks/fixtures/deriv/Deriv.lean: `Expr`, `mkAdd`, `mkMul`,
   `mkPow`, `mkLn`, `mkInv`, `deriv`, `count`, `nestDeriv`, `entry` and `main`.

   Numeric domain: OCaml int (63-bit signed); all constants and node counts
   stay far below 2^50; test n = 6 (12847), bench n = 9 (3783890).

   Build: ocamlfind ocamlopt -O3 deriv.ml -o deriv *)

type expr =
  | Val of int
  | Var
  | Add of expr * expr
  | Mul of expr * expr
  | Pow of expr * expr
  | Ln of expr
  | Inv of expr

let mk_add a b =
  match (a, b) with
  | Val 0, b -> b
  | a, Val 0 -> a
  | Val x, Val y -> Val (x + y)
  | a, b -> Add (a, b)

let mk_mul a b =
  match (a, b) with
  | Val 0, _ -> Val 0
  | _, Val 0 -> Val 0
  | Val 1, b -> b
  | a, Val 1 -> a
  | Val x, Val y -> Val (x * y)
  | a, b -> Mul (a, b)

let mk_pow a b =
  match (a, b) with
  | _, Val 0 -> Val 1
  | e, Val 1 -> e
  | Val 0, _ -> Val 0
  | Val 1, _ -> Val 1
  | a, b -> Pow (a, b)

let mk_ln = function Val 1 -> Val 0 | e -> Ln e

let mk_inv = function Val 1 -> Val 1 | e -> Inv e

let rec deriv = function
  | Val _ -> Val 0
  | Var -> Val 1
  | Add (f, g) -> mk_add (deriv f) (deriv g)
  | Mul (f, g) -> mk_add (mk_mul f (deriv g)) (mk_mul g (deriv f))
  | Pow (f, g) ->
      mk_mul (mk_pow f g)
        (mk_add (mk_mul (mk_mul g (deriv f)) (mk_inv f)) (mk_mul (mk_ln f) (deriv g)))
  | Ln f -> mk_mul (deriv f) (mk_inv f)
  | Inv f -> mk_mul (deriv f) (mk_inv (mk_mul f f))

let rec count = function
  | Val _ | Var -> 1
  | Add (f, g) | Mul (f, g) | Pow (f, g) -> 1 + count f + count g
  | Ln f | Inv f -> 1 + count f

let rec nest_deriv n e = if n = 0 then e else nest_deriv (n - 1) (deriv e)

let entry n = count (nest_deriv n (Pow (Var, Var)))

let usage () =
  prerr_endline "usage: deriv N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
