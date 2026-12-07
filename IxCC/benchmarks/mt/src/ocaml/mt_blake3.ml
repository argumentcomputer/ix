let mask32 = 0xFFFF_FFFF

let iv =
  [| 0x6A09E667; 0xBB67AE85; 0x3C6EF372; 0xA54FF53A;
     0x510E527F; 0x9B05688C; 0x1F83D9AB; 0x5BE0CD19 |]

let sched0 = [| 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15 |]
let sched1 = [| 2; 6; 3; 10; 7; 0; 4; 13; 1; 11; 12; 5; 9; 14; 15; 8 |]
let sched2 = [| 3; 4; 10; 12; 13; 2; 7; 14; 6; 5; 9; 0; 11; 15; 8; 1 |]
let sched3 = [| 10; 7; 12; 9; 14; 3; 13; 15; 4; 0; 11; 2; 5; 8; 1; 6 |]
let sched4 = [| 12; 13; 9; 11; 15; 10; 14; 8; 7; 2; 5; 3; 0; 1; 6; 4 |]
let sched5 = [| 9; 14; 11; 5; 8; 12; 15; 1; 13; 3; 0; 10; 2; 6; 4; 7 |]
let sched6 = [| 11; 15; 5; 0; 1; 9; 8; 6; 14; 10; 2; 12; 3; 4; 7; 13 |]

let[@inline always] rotr32 w c = (w lsr c) lor ((w lsl (32 - c)) land mask32)

let[@inline always] g (st : int array) a b c d mx my =
  let va = Array.unsafe_get st a in
  let vb = Array.unsafe_get st b in
  let vc = Array.unsafe_get st c in
  let vd = Array.unsafe_get st d in
  let va = (va + vb + mx) land mask32 in
  let vd = rotr32 (vd lxor va) 16 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 12 in
  let va = (va + vb + my) land mask32 in
  let vd = rotr32 (vd lxor va) 8 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 7 in
  Array.unsafe_set st a va;
  Array.unsafe_set st b vb;
  Array.unsafe_set st c vc;
  Array.unsafe_set st d vd

let[@inline always] round st (msg : int array) (s : int array) =
  g st 0 4 8 12 (Array.unsafe_get msg (Array.unsafe_get s 0)) (Array.unsafe_get msg (Array.unsafe_get s 1));
  g st 1 5 9 13 (Array.unsafe_get msg (Array.unsafe_get s 2)) (Array.unsafe_get msg (Array.unsafe_get s 3));
  g st 2 6 10 14 (Array.unsafe_get msg (Array.unsafe_get s 4)) (Array.unsafe_get msg (Array.unsafe_get s 5));
  g st 3 7 11 15 (Array.unsafe_get msg (Array.unsafe_get s 6)) (Array.unsafe_get msg (Array.unsafe_get s 7));
  g st 0 5 10 15 (Array.unsafe_get msg (Array.unsafe_get s 8)) (Array.unsafe_get msg (Array.unsafe_get s 9));
  g st 1 6 11 12 (Array.unsafe_get msg (Array.unsafe_get s 10)) (Array.unsafe_get msg (Array.unsafe_get s 11));
  g st 2 7 8 13 (Array.unsafe_get msg (Array.unsafe_get s 12)) (Array.unsafe_get msg (Array.unsafe_get s 13));
  g st 3 4 9 14 (Array.unsafe_get msg (Array.unsafe_get s 14)) (Array.unsafe_get msg (Array.unsafe_get s 15))

let compress (cv : int array) msg counter block_len flags =
  let st =
    [| cv.(0); cv.(1); cv.(2); cv.(3); cv.(4); cv.(5); cv.(6); cv.(7);
       iv.(0); iv.(1); iv.(2); iv.(3);
       counter land mask32; (counter lsr 32) land mask32; block_len; flags |]
  in
  round st msg sched0;
  round st msg sched1;
  round st msg sched2;
  round st msg sched3;
  round st msg sched4;
  round st msg sched5;
  round st msg sched6;
  [| st.(0) lxor st.(8); st.(1) lxor st.(9); st.(2) lxor st.(10);
     st.(3) lxor st.(11); st.(4) lxor st.(12); st.(5) lxor st.(13);
     st.(6) lxor st.(14); st.(7) lxor st.(15) |]

let block_words buf offset len =
  let out = Array.make 16 0 in
  for w = 0 to 15 do
    let base = w * 4 in
    let b0 = if base < len then Char.code (Bytes.unsafe_get buf (offset + base)) else 0 in
    let b1 = if base + 1 < len then Char.code (Bytes.unsafe_get buf (offset + base + 1)) else 0 in
    let b2 = if base + 2 < len then Char.code (Bytes.unsafe_get buf (offset + base + 2)) else 0 in
    let b3 = if base + 3 < len then Char.code (Bytes.unsafe_get buf (offset + base + 3)) else 0 in
    Array.unsafe_set out w (b0 lor (b1 lsl 8) lor (b2 lsl 16) lor (b3 lsl 24))
  done;
  out

type output = {
  cv : int array;
  block : int array;
  block_len : int;
  counter : int;
  flags : int;
}

let chaining_value o =
  compress o.cv o.block o.counter o.block_len o.flags

let chunk_output buf offset len counter =
  let rec go off rem cv is_start =
    if rem <= 64 then
      { cv; block = block_words buf off rem; block_len = rem;
        counter; flags = (if is_start then 1 else 0) lor 2 }
    else
      let next = compress cv (block_words buf off 64) counter 64 (if is_start then 1 else 0) in
      go (off + 64) (rem - 64) next false
  in
  go offset len iv true

let largest_pow2_lt n =
  let p = ref 1 in
  while !p * 2 < n do p := !p * 2 done;
  !p

let rec subtree buf offset len counter =
  if len <= 1024 then chunk_output buf offset len counter
  else
    let split = largest_pow2_lt len in
    let left = subtree buf offset split counter in
    let right = subtree buf (offset + split) (len - split) (counter + split / 1024) in
    let lcv = chaining_value left in
    let rcv = chaining_value right in
    let block = Array.append lcv rcv in
    { cv = iv; block; block_len = 64; counter = 0; flags = 4 }

let subtree_bytes = 65536
let subtree_chunks = 64

let worker n_threads tid n_subtrees =
  let lo = (n_subtrees * tid) / n_threads in
  let hi = (n_subtrees * (tid + 1)) / n_threads in
  let buf = Bytes.create subtree_bytes in
  let acc = ref 0 in
  for s = lo to hi - 1 do
    let base_byte = s * subtree_bytes in
    for j = 0 to subtree_bytes - 1 do
      Bytes.unsafe_set buf j (Char.unsafe_chr ((base_byte + j) mod 251))
    done;
    let out = subtree buf 0 subtree_bytes (s * subtree_chunks) in
    let cv = chaining_value out in
    let fold =
      cv.(0) lxor cv.(1) lxor cv.(2) lxor cv.(3)
      lxor cv.(4) lxor cv.(5) lxor cv.(6) lxor cv.(7)
    in
    acc := !acc + fold
  done;
  !acc

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-blake3 T SUBTREES_64K"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
