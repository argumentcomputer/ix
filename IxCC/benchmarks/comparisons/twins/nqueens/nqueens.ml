(* IxCC benchmark twin, OCaml: fixture `nqueens` (rung K2).

   Ports IxCC/benchmarks/fixtures/nqueens/NQueens.lean (the Lean port of
   Koka's nqueens.kk): `safe`, `appendSafe`, `extend`, `findSolutions`,
   `queens`, `entry` and `main`. Solutions are OCaml lists of int lists, as
   Lean's `List (List Nat)`; the same recursion (structural `safe` with
   short-circuit `&&`, tail-recursive `appendSafe` and `extend`, structural
   `findSolutions`) and `List.length` at the end.

   Numeric domain: OCaml int (63-bit signed); queens and diagonals are at
   most n + 1; test n = 8 (92), bench n = 13 (73712).

   Deviations: Lean's `q - diag` on Nat truncates at 0 and OCaml's goes
   negative; both differ from every queen (queens are >= 1), so `safe`
   computes the same answer (NQueens VARIANT.md makes the same argument for
   Koka's int32). `appendSafe`'s argument `queen + 1` is the OCaml
   [queen] (counting down from n to 1).

   Build: ocamlfind ocamlopt -O3 nqueens.ml -o nqueens *)

let rec safe queen diag = function
  | q :: qs ->
      queen <> q && queen <> q + diag && queen <> q - diag
      && safe queen (diag + 1) qs
  | [] -> true

let rec append_safe queen xs xss =
  if queen = 0 then xss
  else if safe queen 1 xs then append_safe (queen - 1) xs ((queen :: xs) :: xss)
  else append_safe (queen - 1) xs xss

let rec extend queen acc = function
  | xs :: rest -> extend queen (append_safe queen xs acc) rest
  | [] -> acc

let rec find_solutions n queen =
  if queen = 0 then [ [] ] else extend n [] (find_solutions n (queen - 1))

let queens n = List.length (find_solutions n n)

let entry n = queens n

let usage () =
  prerr_endline "usage: nqueens N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
