let s_val = 16777216
let half3 = 25165824
let limit = 4 * s_val
let div23 = 1 lsl 23

let mandel_iter cr ci =
  let rec go k zr zi =
    if k = 0 then 1
    else
      let zr2 = (zr * zr) asr 24 in
      let zi2 = (zi * zi) asr 24 in
      if zr2 + zi2 > limit then 0
      else
        let nzi = (zr * zi) / div23 + ci in
        let nzr = zr2 - zi2 + cr in
        go (k - 1) nzr nzi
  in
  go 50 0 0

let worker n_threads tid n =
  let acc = ref 0 in
  let row = ref tid in
  while !row < n do
    let ci = (2 * !row * s_val) / n - s_val in
    let row_count = ref 0 in
    for col = 0 to n - 1 do
      let cr = (2 * col * s_val) / n - half3 in
      row_count := !row_count + mandel_iter cr ci
    done;
    acc := !acc + !row_count;
    row := !row + n_threads
  done;
  !acc

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-mandelbrot T N"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
