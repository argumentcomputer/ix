(* IxCC benchmark twin, OCaml: fixture `list-qsort` (rung K2).

   Ports IxCC/benchmarks/fixtures/list-qsort/ListQsort.lean (the Lean port
   of CakeML's qsort.cml): `part`, `partition`, `append`, `qsort`, `mkList`,
   `useQsort`, `checksum`, `entry` and `main`. OCaml lists; `part` keeps
   its tupled accumulator `(l1, l2)` and tail recursion, `append` and
   `mkList` the same structural recursion, `qsort` the same head-pivot
   recursion with comparator `fun x y -> x <= y` (Lean's well-founded
   recursion on the length is plain recursion here), and the length is
   `List.length`. (The termination lemma `part_length` has no runtime
   content.)

   Numeric domain: OCaml int (63-bit signed); elements are at most n and
   the checksum step is below 31 * (10^9 + 7) + n; test n = 500
   (1000 110629505), bench n = 10^4 (20000 392040664). The input (two
   descending runs) is quadratic for a head pivot, as in CakeML and Lean;
   recursion depth is about 2n, inside OCaml 5's default stack limit.

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 list_qsort.ml -o list_qsort *)

let rec part p l (l1, l2) =
  match l with
  | [] -> (l1, l2)
  | h :: rst -> if p h then part p rst (h :: l1, l2) else part p rst (l1, h :: l2)

let partition p l = part p l ([], [])

let rec append l l2 = match l with [] -> l2 | x :: xs -> x :: append xs l2

let rec qsort r = function
  | [] -> []
  | h :: t ->
      let l1, l2 = partition (fun y -> r y h) t in
      append (qsort r l1) (append [ h ] (qsort r l2))

let rec mk_list n = if n = 0 then [] else n :: mk_list (n - 1)

let use_qsort n = qsort (fun (x : int) y -> x <= y) (append (mk_list n) (mk_list n))

let rec checksum h = function
  | [] -> h
  | x :: xs -> checksum (((h * 31) + x) mod 1000000007) xs

let entry n =
  let r = use_qsort n in
  (List.length r, checksum 0 r)

let usage () =
  prerr_endline "usage: list-qsort N";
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
