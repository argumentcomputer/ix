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

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: chacha20 N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let buf = Bytes.create n in
  for i = 0 to n - 1 do
    Bytes.unsafe_set buf i (Char.unsafe_chr ((i * 31 + 17) land 0xff))
  done;
  let ks = Array.make 16 0 in
  let full_blocks = n / 64 in
  for b = 0 to full_blocks - 1 do
    chacha_block ks (b + 1);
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
  let rem = n mod 64 in
  if rem > 0 then begin
    chacha_block ks (full_blocks + 1);
    let off = full_blocks * 64 in
    for j = 0 to rem - 1 do
      let word = Array.unsafe_get ks (j / 4) in
      let kb = (word lsr ((j mod 4) * 8)) land 0xff in
      let cur = Char.code (Bytes.unsafe_get buf (off + j)) in
      Bytes.unsafe_set buf (off + j) (Char.unsafe_chr (cur lxor kb))
    done
  end;
  let h = ref 0 in
  for i = 0 to n - 1 do
    h := (!h * 131 + Char.code (Bytes.unsafe_get buf i)) mod 1000000007
  done;
  Printf.printf "%d\n" !h
