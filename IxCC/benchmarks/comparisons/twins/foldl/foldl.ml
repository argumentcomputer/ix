(* IxCC benchmark twin, OCaml: fixture `foldl` (rung K2).

   Ports IxCC/benchmarks/fixtures/foldl/Foldl.lean (the Lean port of
   CakeML's foldl.cml): `foldl`, `repeat`, `test`, `entry` and `main`. The
   same higher-order tail-recursive `foldl` (the twin's own, not
   List.fold_left), the same structural `repeat`, and the same nested fold
   over n copies of one shared list of n ones.

   Numeric domain: OCaml int (63-bit signed); the result n * n is the
   largest value; test n = 1000 (1000000), bench n = 40000 (1600000000).
   `repeat` recurses n deep (4 * 10^4), inside OCaml 5's default stack
   limit.

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 foldl.ml -o foldl *)

let rec foldl f e = function [] -> e | x :: xs -> foldl f (f e x) xs

let rec repeat x n = if n = 0 then [] else x :: repeat x (n - 1)

let test n =
  foldl (fun x y -> x + foldl (fun x y -> x + y) 0 y) 0 (repeat (repeat 1 n) n)

let entry n = test n

let usage () =
  prerr_endline "usage: foldl N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
