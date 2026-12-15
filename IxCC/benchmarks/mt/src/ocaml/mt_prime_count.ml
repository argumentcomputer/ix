let is_prime n =
  if n < 2 then 0
  else
    let rec go d =
      if d * d > n then 1
      else if n mod d = 0 then 0
      else go (d + 1)
    in
    go 2

let block_size = 1024

let worker n_threads tid n =
  let num_blocks = n / block_size + 1 in
  let acc = ref 0 in
  let b = ref tid in
  while !b < num_blocks do
    let lo0 = !b * block_size in
    let lo = if lo0 < 2 then 2 else lo0 in
    let hi0 = (!b + 1) * block_size - 1 in
    let hi = if hi0 > n then n else hi0 in
    for i = lo to hi do
      acc := !acc + is_prime i
    done;
    b := !b + n_threads
  done;
  !acc

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-prime-count T N"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
