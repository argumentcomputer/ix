(* IxCC benchmark twin, OCaml: fixture `binarytrees` (rung K3).

   Ports IxCC/benchmarks/fixtures/binarytrees/BinaryTrees.lean (the total,
   single-threaded variant of Lean's tests/compile_bench/binarytrees.lean):
   `Tree`, `make'` (with its extra CSE-defeating argument), `make`,
   `check`, `minN`, `sumT`, `depth`, `entry`, `out` and `main`. The same
   structural `make'` on a Nat depth, the same `check`, the same
   tail-recursive `sumT` and the same `depth` list of
   (iterations, depth, check) rows; the long-lived tree is built before the
   rows and checked after them, as in `entry`.

   Numeric domain: OCaml int (63-bit signed) for Nat; UInt32 values (the
   `make'` tag, `check`, `sumT`'s total) are ints masked to 32 bits after
   each Lean UInt32 addition, so they wrap as Lean's do (no check result
   reaches 2^32 at these sizes). Test n = 14, bench n = 21 (the outputs of
   expected.txt and the manifest's bench_expected).

   Deviations: none. Lean's `2 ^ (m - d + minN)` is [1 lsl (m - d + min_n)]
   (computed once per row).

   Build: ocamlfind ocamlopt -O3 binarytrees.ml -o binarytrees *)

type tree = Nil | Node of tree * tree

let mask32 = 0xFFFF_FFFF

(* [n] is unused except to defeat common-subexpression elimination, as in
   Lean's `make'`. *)
let rec make' n d =
  if d = 0 then Node (Nil, Nil)
  else Node (make' n (d - 1), make' ((n + 1) land mask32) (d - 1))

let make d = make' d d

let rec check = function
  | Nil -> 0
  | Node (l, r) -> (1 + check l + check r) land mask32

let min_n = 4

let rec sum_t d i t =
  if i = 0 then t
  else
    let a = check (make d) in
    sum_t d (i - 1) ((t + a) land mask32)

let rec depth d m =
  if d <= m then
    let n = 1 lsl (m - d + min_n) in
    (n, d, sum_t (d land mask32) n 0) :: depth (d + 2) m
  else []

let entry n =
  let max_n = max (min_n + 2) n in
  let stretch_n = max_n + 1 in
  (* stretch memory tree *)
  let c = check (make (stretch_n land mask32)) in
  (* allocate a long lived tree *)
  let long = make (max_n land mask32) in
  (* allocate, walk, and deallocate many bottom-up binary trees *)
  let vs = depth min_n max_n in
  (* confirm the long-lived binary tree still exists *)
  (c, vs, check long)

let out s n t = Printf.printf "%s of depth %d\t check: %d\n" s n t

let usage () =
  prerr_endline "usage: binarytrees N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; s |] ->
      let n = nat_arg s in
      let max_n = max (min_n + 2) n in
      let stretch_n = max_n + 1 in
      let c, vs, long = entry n in
      out "stretch tree" stretch_n c;
      List.iter (fun (m, d, i) -> out (Printf.sprintf "%d\t trees" m) d i) vs;
      out "long lived tree" max_n long
  | _ -> usage ()
