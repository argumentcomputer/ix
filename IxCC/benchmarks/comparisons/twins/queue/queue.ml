(* IxCC benchmark twin, OCaml: fixture `queue` (rung K2).

   Ports IxCC/benchmarks/fixtures/queue/Queue.lean (the Lean port of
   CakeML's queue.cml): `Q`, `empty`, `reverseAux`, `reverse`, `checkf`,
   `snoc`, `head`, `tail`, `useQueue`, `runQueue`, `entry` and `main`. The
   same two-list functional queue over OCaml lists, the same tail-recursive
   `reverseAux` and `useQueue`. (`isEmpty` is not reachable from `entry` and
   is left out.)

   Numeric domain: OCaml int (63-bit signed); elements are below n; test
   n = 1000 (499), bench n = 5 * 10^6 (2499999).

   Deviations: none. Lean's `head` returns `default` (0 for Nat) on an
   empty front list, unreachable for n > 0; [head] takes that default.

   Build: ocamlfind ocamlopt -O3 queue.ml -o queue *)

type 'a q = Queue of 'a list * 'a list

let empty = Queue ([], [])

let rec reverse_aux l acc =
  match l with [] -> acc | x :: xs -> reverse_aux xs (x :: acc)

let reverse xs = reverse_aux xs []

let checkf = function Queue ([], xs) -> Queue (reverse xs, []) | q -> q

let snoc (Queue (f, r)) x = checkf (Queue (f, x :: r))

let head default = function Queue (x :: _, _) -> x | _ -> default

let tail = function Queue (_ :: f, r) -> checkf (Queue (f, r)) | q -> q

let rec use_queue n q =
  if n = 0 then q
  else
    let n = n - 1 in
    use_queue n (tail (snoc (snoc q n) n))

let run_queue n = head 0 (use_queue n empty)

let entry n = run_queue n

let usage () =
  prerr_endline "usage: queue N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
