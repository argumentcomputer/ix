let mask32 = 0xffffffff

let[@inline always] rotl32 x c =
  (((x lsl c) land mask32) lor (x lsr (32 - c)))

let[@inline always] qr st a b c d =
  let va = Array.unsafe_get st a in
  let vb = Array.unsafe_get st b in
  let vc = Array.unsafe_get st c in
  let vd = Array.unsafe_get st d in
  let va = (va + vb) land mask32 in
  let vd = rotl32 (vd lxor va) 16 in
  let vc = (vc + vd) land mask32 in
  let vb = rotl32 (vb lxor vc) 12 in
  let va = (va + vb) land mask32 in
  let vd = rotl32 (vd lxor va) 8 in
  let vc = (vc + vd) land mask32 in
  let vb = rotl32 (vb lxor vc) 7 in
  Array.unsafe_set st a va;
  Array.unsafe_set st b vb;
  Array.unsafe_set st c vc;
  Array.unsafe_set st d vd

let init_vals = [|
  0x61707865; 0x3320646e; 0x79622d32; 0x6b206574;
  0x03020100; 0x07060504; 0x0b0a0908; 0x0f0e0d0c;
  0x13121110; 0x17161514; 0x1b1a1918; 0x1f1e1d1c;
  0;          0x00000000; 0x4a000000; 0x00000000
|]

let chacha_block st counter =
  for i = 0 to 15 do
    Array.unsafe_set st i (Array.unsafe_get init_vals i)
  done;
  Array.unsafe_set st 12 (counter land mask32);
  for _ = 0 to 9 do
    qr st 0 4 8 12;
    qr st 1 5 9 13;
    qr st 2 6 10 14;
    qr st 3 7 11 15;
    qr st 0 5 10 15;
    qr st 1 6 11 12;
    qr st 2 7 8 13;
    qr st 3 4 9 14
  done;
  for i = 0 to 15 do
    let iv = if i = 12 then counter land mask32 else Array.unsafe_get init_vals i in
    Array.unsafe_set st i (((Array.unsafe_get st i) + iv) land mask32)
  done

let chunk_bytes = 65536
let chunk_blocks = 1024

let worker n_threads tid n_chunks =
  let lo = (n_chunks * tid) / n_threads in
  let hi = (n_chunks * (tid + 1)) / n_threads in
  let buf = Bytes.create chunk_bytes in
  let ks = Array.make 16 0 in
  let acc = ref 0 in
  for c = lo to hi - 1 do
    let base_byte = c * chunk_bytes in
    for j = 0 to chunk_bytes - 1 do
      Bytes.unsafe_set buf j (Char.unsafe_chr (((base_byte + j) * 31 + 17) land 0xff))
    done;
    let base_block = c * chunk_blocks in
    for b = 0 to chunk_blocks - 1 do
      chacha_block ks (base_block + b + 1);
      let off = b * 64 in
      for w = 0 to 15 do
        let word = Array.unsafe_get ks w in
        let base = off + w * 4 in
        Bytes.unsafe_set buf base (Char.unsafe_chr ((Char.code (Bytes.unsafe_get buf base)) lxor (word land 0xff)));
        Bytes.unsafe_set buf (base + 1) (Char.unsafe_chr ((Char.code (Bytes.unsafe_get buf (base + 1))) lxor ((word lsr 8) land 0xff)));
        Bytes.unsafe_set buf (base + 2) (Char.unsafe_chr ((Char.code (Bytes.unsafe_get buf (base + 2))) lxor ((word lsr 16) land 0xff)));
        Bytes.unsafe_set buf (base + 3) (Char.unsafe_chr ((Char.code (Bytes.unsafe_get buf (base + 3))) lxor ((word lsr 24) land 0xff)))
      done
    done;
    let h = ref 0 in
    for j = 0 to chunk_bytes - 1 do
      h := (!h * 131 + Char.code (Bytes.unsafe_get buf j)) mod 1000000007
    done;
    acc := !acc + !h
  done;
  !acc

let () =
  if Array.length Sys.argv <> 3 then (prerr_endline "usage: mt-chacha20 T CHUNKS_64K"; exit 1);
  let n_threads = int_of_string Sys.argv.(1) in
  let arg = int_of_string Sys.argv.(2) in
  let domains = Array.init (n_threads - 1) (fun i ->
    let tid = i + 1 in
    Domain.spawn (fun () -> worker n_threads tid arg)
  ) in
  let total = ref (worker n_threads 0 arg) in
  Array.iter (fun dom -> total := !total + Domain.join dom) domains;
  Printf.printf "%d\n" !total
