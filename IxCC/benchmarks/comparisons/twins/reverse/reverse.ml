(* IxCC benchmark twin, OCaml: fixture `reverse` (rung K2).

   Ports IxCC/benchmarks/fixtures/reverse/Reverse.lean (the Lean port of
   CakeML's reverse.cml): `reverse` with its local `append` and `rev`
   (naive quadratic reverse), `mkList`, `checksum`, `entry` and `main`.
   OCaml lists; `append`, `rev` and `mkList` are the same structural,
   non-tail recursions, `checksum` the same tail recursion, and the length
   is `List.length`.

   Numeric domain: OCaml int (63-bit signed); list elements are at most n
   and the checksum step h * 31 + x is below 31 * (10^9 + 7) + n; test
   n = 1000 (1000 436778830), bench n = 50000 (50000 417490897). Recursion
   depth is n (5 * 10^4), inside OCaml 5's default stack limit.

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 reverse.ml -o reverse *)

let reverse xs =
  let rec append l ys = match l with [] -> ys | x :: xs -> x :: append xs ys in
  let rec rev = function [] -> [] | x :: xs -> append (rev xs) [ x ] in
  rev xs

let rec mk_list n = if n = 0 then [] else n :: mk_list (n - 1)

let rec checksum h = function
  | [] -> h
  | x :: xs -> checksum (((h * 31) + x) mod 1000000007) xs

let entry n =
  let r = reverse (mk_list n) in
  (List.length r, checksum 0 r)

let usage () =
  prerr_endline "usage: reverse N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] ->
      let len, sum = entry (nat_arg n) in
      Printf.printf "%d %d\n" len sum
  | _ -> usage ()
