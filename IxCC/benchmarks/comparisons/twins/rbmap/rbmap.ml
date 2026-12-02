(* IxCC benchmark twin, OCaml: fixture `rbmap` (rung K3).

   Ports IxCC/benchmarks/fixtures/rbmap/Rbmap.lean (Lean's
   tests/compile_bench/rbmap.lean, upstream variant): `Color`, `Tree`,
   `fold`, `balance1`, `balance2` (both `@[inline]` in Lean, [@inline]
   here), `isRed`, `ins`, `setBlack`, `insert`, `mkMapAux`, `mkMap`,
   `entry` and `main`. The same Okasaki-style red-black tree as an OCaml
   variant, the same match cases in the same order, the same tail-recursive
   `mkMapAux` and the same `fold` (recursive on the left, tail call on the
   right).

   Numeric domain: OCaml int (63-bit signed); keys are below n and the
   count is at most n; test n = 10^5 (10000), bench n = 2 * 10^6 (200000).

   Deviations: none. Lean's `kx = ky` on Nat is int equality.

   Build: ocamlfind ocamlopt -O3 rbmap.ml -o rbmap *)

type color = Red | Black

type tree = Leaf | Node of color * tree * int * bool * tree

let rec fold f t b =
  match t with Leaf -> b | Node (_, l, k, v, r) -> fold f r (f k v (fold f l b))

let[@inline] balance1 kv vv t = function
  | Node (_, Node (Red, l, kx, vx, r1), ky, vy, r2) ->
      Node (Red, Node (Black, l, kx, vx, r1), ky, vy, Node (Black, r2, kv, vv, t))
  | Node (_, l1, ky, vy, Node (Red, l2, kx, vx, r)) ->
      Node (Red, Node (Black, l1, ky, vy, l2), kx, vx, Node (Black, r, kv, vv, t))
  | Node (_, l, ky, vy, r) -> Node (Black, Node (Red, l, ky, vy, r), kv, vv, t)
  | Leaf -> Leaf

let[@inline] balance2 t kv vv = function
  | Node (_, Node (Red, l, kx1, vx1, r1), ky, vy, r2) ->
      Node (Red, Node (Black, t, kv, vv, l), kx1, vx1, Node (Black, r1, ky, vy, r2))
  | Node (_, l1, ky, vy, Node (Red, l2, kx2, vx2, r2)) ->
      Node (Red, Node (Black, t, kv, vv, l1), ky, vy, Node (Black, l2, kx2, vx2, r2))
  | Node (_, l, ky, vy, r) -> Node (Black, t, kv, vv, Node (Red, l, ky, vy, r))
  | Leaf -> Leaf

let is_red = function Node (Red, _, _, _, _) -> true | _ -> false

let rec ins (kx : int) vx = function
  | Leaf -> Node (Red, Leaf, kx, vx, Leaf)
  | Node (Red, a, ky, vy, b) ->
      if kx < ky then Node (Red, ins kx vx a, ky, vy, b)
      else if kx = ky then Node (Red, a, kx, vx, b)
      else Node (Red, a, ky, vy, ins kx vx b)
  | Node (Black, a, ky, vy, b) ->
      if kx < ky then
        if is_red a then balance1 ky vy b (ins kx vx a)
        else Node (Black, ins kx vx a, ky, vy, b)
      else if kx = ky then Node (Black, a, kx, vx, b)
      else if is_red b then balance2 a ky vy (ins kx vx b)
      else Node (Black, a, ky, vy, ins kx vx b)

let set_black = function Node (_, l, k, v, r) -> Node (Black, l, k, v, r) | e -> e

let insert k v t = if is_red t then set_black (ins k v t) else ins k v t

let rec mk_map_aux n m =
  if n = 0 then m
  else
    let n = n - 1 in
    mk_map_aux n (insert n (n mod 10 = 0) m)

let mk_map n = mk_map_aux n Leaf

let entry n = fold (fun _ v r -> if v then r + 1 else r) (mk_map n) 0

let usage () =
  prerr_endline "usage: rbmap N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

(* Lean's `main` reads the head of its argument list. *)
let () =
  if Array.length Sys.argv < 2 then usage ()
  else Printf.printf "%d\n" (entry (nat_arg Sys.argv.(1)))
