(* IxCC benchmark twin, OCaml: fixture `rbmap_checkpoint` (rung K3).

   Ports IxCC/benchmarks/fixtures/rbmap_checkpoint/RbmapCheckpoint.lean
   (Lean's tests/compile_bench/rbmap_checkpoint.lean, upstream variant):
   `Color`, `Tree`, `fold`, `balance1`, `balance2` (`@[inline]` in Lean,
   [@inline] here), `isRed`, `ins`, `setBlack`, `insert`, `mkMapAux` (with
   checkpoints), `mkMap`, `myLen`, `entry` and `main`. The same persistent
   red-black tree as an OCaml variant; every `freq`-th version is kept in a
   list, so old versions share structure with new ones, as in Lean.

   Numeric domain: OCaml int (63-bit signed); keys are below n; test
   (10^5, 10) = "10001 10000", bench (2 * 10^6, 1) = "2000001 200000"
   (2 * 10^6 + 1 live tree versions at bench size).

   Deviations: none. `mList.head!` is [List.hd] (the list is never empty).

   Build: ocamlfind ocamlopt -O3 rbmap_checkpoint.ml -o rbmap_checkpoint *)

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

let rec mk_map_aux freq n m r =
  if n = 0 then m :: r
  else
    let n = n - 1 in
    let m = insert n (n mod 10 = 0) m in
    let r = if n mod freq = 0 then m :: r else r in
    mk_map_aux freq n m r

let mk_map n freq = mk_map_aux freq n Leaf []

let rec my_len l r =
  match l with
  | Node _ :: xs -> my_len xs (r + 1)
  | _ :: xs -> my_len xs r
  | [] -> r

let entry n freq =
  let freq = if freq = 0 then 1 else freq in
  let m_list = mk_map n freq in
  let v = fold (fun _ v r -> if v then r + 1 else r) (List.hd m_list) 0 in
  (my_len m_list 0, v)

let usage () =
  prerr_endline "usage: rbmap_checkpoint N FREQ";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n; freq |] ->
      let len, v = entry (nat_arg n) (nat_arg freq) in
      Printf.printf "%d %d\n" len v
  | _ -> usage ()
