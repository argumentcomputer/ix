type tree =
  | Nil
  | Node of tree * tree

let rec make_tree n d =
  if d = 0 then Node (Nil, Nil)
  else Node (make_tree n (d - 1), make_tree (n + 1) (d - 1))

let rec check_tree = function
  | Nil -> 0
  | Node (l, r) -> 1 + check_tree l + check_tree r

let min_n = 4

let worker n_threads tid arg =
  let max_n = if arg < min_n + 2 then min_n + 2 else arg in
  let stretch_n = max_n + 1 in
  let acc = ref 0 in
  if tid = 0 then begin
    let stretch = make_tree stretch_n stretch_n in
    acc := !acc + check_tree stretch
  end;
  let has_long = (n_threads = 1 && tid = 0) || (n_threads > 1 && tid = 1) in
  let long_lived = if has_long then make_tree max_n max_n else Nil in
  let d = ref min_n in
  while !d <= max_n do
    let dd = !d in
    let iters = 1 lsl (max_n - dd + min_n) in
    let lo = (iters * tid) / n_threads in
    let hi = (iters * (tid + 1)) / n_threads in
    for _ = lo to hi - 1 do
      let t = make_tree dd dd in
      acc := !acc + check_tree t
    done;
    d := dd + 2
  done;
  if has_long then
    acc := !acc + check_tree long_lived;
  !acc

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-binarytrees T N"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
