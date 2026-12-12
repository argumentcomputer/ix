(* IxCC benchmark twin, OCaml: fixture `rbmap_fbip` (rung K3).

   Ports IxCC/benchmarks/fixtures/rbmap_fbip/RbmapFbip.lean (Lean's
   tests/compile_bench/rbmap_fbip.lean, upstream variant, after Lorenzen
   and Leijen's frame-limited-reuse paper): `Color`, `Tree`, `fold`,
   `Tree.Zipper`, `rebuild`, `balance`, `ins`, `insert`, `mkMapAux`,
   `mkMap`, `entry` and `main`. The same zipper-based (FBIP) insertion:
   `ins` walks down building the zipper, `balance` and `rebuild` walk back
   up, all three tail-recursive as in Lean. OCaml has no in-place reuse, so
   each step allocates fresh cells where Lean may reuse them; that is the
   comparison this fixture makes.

   Numeric domain: OCaml int (63-bit signed); keys are below n; test
   n = 2000 (200), bench n = 2 * 10^6 (200000).

   Deviations: none.

   Build: ocamlfind ocamlopt -O3 rbmap_fbip.ml -o rbmap_fbip *)

type color = Red | Black

type tree = Leaf | Node of color * tree * int * bool * tree

let rec fold f t b =
  match t with Leaf -> b | Node (_, l, k, v, r) -> fold f r (f k v (fold f l b))

type zipper =
  | NodeR of color * tree * int * bool * zipper
  | NodeL of color * zipper * int * bool * tree
  | Done

let rec rebuild t = function
  | NodeR (c, l, k, v, z) -> rebuild (Node (c, l, k, v, t)) z
  | NodeL (c, z, k, v, r) -> rebuild (Node (c, t, k, v, r)) z
  | Done -> t

let rec balance l k v r = function
  | NodeR (Black, l1, k1, v1, z1) ->
      rebuild (Node (Black, l1, k1, v1, Node (Red, l, k, v, r))) z1
  | NodeL (Black, z1, k1, v1, r1) ->
      rebuild (Node (Black, Node (Red, l, k, v, r), k1, v1, r1)) z1
  | NodeR (Red, l1, k1, v1, z1) -> (
      match z1 with
      | NodeR (_, l2, k2, v2, z2) ->
          balance (Node (Black, l2, k2, v2, l1)) k1 v1 (Node (Black, l, k, v, r)) z2
      | NodeL (_, z2, k2, v2, r2) ->
          balance (Node (Black, l1, k1, v1, l)) k v (Node (Black, r, k2, v2, r2)) z2
      | Done -> Node (Black, l1, k1, v1, Node (Red, l, k, v, r)))
  | NodeL (Red, z1, k1, v1, r1) -> (
      match z1 with
      | NodeR (_, l2, k2, v2, z2) ->
          balance (Node (Black, l2, k2, v2, l)) k v (Node (Black, r, k1, v1, r1)) z2
      | NodeL (_, z2, k2, v2, r2) ->
          balance (Node (Black, l, k, v, r)) k1 v1 (Node (Black, r1, k2, v2, r2)) z2
      | Done -> Node (Black, Node (Red, l, k, v, r), k1, v1, r1))
  | Done -> Node (Black, l, k, v, r)

let rec ins (kx : int) vx z = function
  | Leaf -> balance Leaf kx vx Leaf z
  | Node (c, a, ky, vy, b) ->
      if kx < ky then ins kx vx (NodeL (c, z, ky, vy, b)) a
      else if kx > ky then ins kx vx (NodeR (c, a, ky, vy, z)) b
      else rebuild (Node (c, a, kx, vx, b)) z

let insert k v t = ins k v Done t

let rec mk_map_aux n m =
  if n = 0 then m
  else
    let n = n - 1 in
    mk_map_aux n (insert n (n mod 10 = 0) m)

let mk_map n = mk_map_aux n Leaf

let entry n = fold (fun _ v r -> if v then r + 1 else r) (mk_map n) 0

let usage () =
  prerr_endline "usage: rbmap_fbip N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

(* Lean's `main` reads the head of its argument list. *)
let () =
  if Array.length Sys.argv < 2 then usage ()
  else Printf.printf "%d\n" (entry (nat_arg Sys.argv.(1)))
