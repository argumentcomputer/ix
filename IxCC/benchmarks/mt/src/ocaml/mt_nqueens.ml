let rec safe queen diag = function
  | [] -> true
  | q :: qs ->
    queen <> q && queen <> q + diag && queen <> q - diag && safe queen (diag + 1) qs

let rec append_safe queen xs xss =
  if queen = 0 then xss
  else if safe queen 1 xs then
    append_safe (queen - 1) xs ((queen :: xs) :: xss)
  else
    append_safe (queen - 1) xs xss

let rec extend n acc = function
  | [] -> acc
  | xs :: rest -> extend n (append_safe n xs acc) rest

let rec find_from n steps solns =
  if steps = 0 then solns
  else find_from n (steps - 1) (extend n [] solns)

let worker n_threads tid arg =
  let n = arg in
  if n <= 1 then (if tid = 0 then 1 else 0)
  else begin
    let acc = ref 0 in
    let task_idx = ref 0 in
    for r0 = 1 to n do
      for r1 = 1 to n do
        if r1 <> r0 && r1 <> r0 + 1 && r1 <> r0 - 1 then begin
          if !task_idx mod n_threads = tid then begin
            let solns = find_from n (n - 2) [[r1; r0]] in
            acc := !acc + List.length solns
          end;
          incr task_idx
        end
      done
    done;
    !acc
  end

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-nqueens T N"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
