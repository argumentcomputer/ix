(* IxCC benchmark twin, OCaml: fixture `blake3` (rung K4).

   Ports IxCC/benchmarks/fixtures/blake3/Blake3.lean: `iv`, `sched0` ..
   `sched6`, `rotr32`, `g`, `round`, `compress`, `getByteOrZero`,
   `blockWords`, `cvBytes`, `Output` with `chainingValue` and `rootHash`,
   `chunkLoop`, `chunkOutput`, `parentOutput`, `largestPow2Lt`, `subtree`,
   `mkInput`, `hashInput`, `hexDigit`, `toHex`, `entry` and `main`: the
   same standalone scalar BLAKE3 (unkeyed, 32-byte digest) with the same
   recursion (fuelled tail-recursive `chunkLoop`, fuelled binary `subtree`
   splitting at the largest power of two below the length) over the input
   bytes i mod 251.

   Data: `ByteArray` is [Bytes]; `Array UInt32` is [int array]. Lean's
   `g` updates the state array uniquely (in place), so [g] mutates [st] in
   place; `compress`, `blockWords` and `parentOutput` build fresh arrays,
   as Lean's literals and pushes do. Lean's bounds-checked `a[i]!` and
   `buf.get!` are OCaml's bounds-checked [a.(i)] and [Bytes.get_uint8].

   Numeric domain: UInt32 words are OCaml ints kept below 2^32 by masking
   after each Lean UInt32 addition and left shift (ints hold the 34-bit
   intermediate sums exactly); xor, or and right shifts need no mask. The
   UInt64 block counter is an int (at most n / 1024); lengths and offsets
   are ints. Test n = 8193, bench n = 4194304 (the official test-vector
   digests in expected.txt and the manifest).

   Deviations: none. Lean's two `chunkLoop` exits (fuel 0, rem <= 64) build
   the same output and are one test here; `parentOutput`'s 16-element
   literal is [Array.append left right].

   Build: ocamlfind ocamlopt -O3 blake3.ml -o blake3 *)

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

let[@inline] rotr32 w c = (w lsr c) lor ((w lsl (32 - c)) land mask32)

let[@inline] g (st : int array) a b c d mx my =
  let va = st.(a) in
  let vb = st.(b) in
  let vc = st.(c) in
  let vd = st.(d) in
  let va = (va + vb + mx) land mask32 in
  let vd = rotr32 (vd lxor va) 16 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 12 in
  let va = (va + vb + my) land mask32 in
  let vd = rotr32 (vd lxor va) 8 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 7 in
  st.(a) <- va;
  st.(b) <- vb;
  st.(c) <- vc;
  st.(d) <- vd

let round st (msg : int array) (s : int array) =
  g st 0 4 8 12 msg.(s.(0)) msg.(s.(1));
  g st 1 5 9 13 msg.(s.(2)) msg.(s.(3));
  g st 2 6 10 14 msg.(s.(4)) msg.(s.(5));
  g st 3 7 11 15 msg.(s.(6)) msg.(s.(7));
  g st 0 5 10 15 msg.(s.(8)) msg.(s.(9));
  g st 1 6 11 12 msg.(s.(10)) msg.(s.(11));
  g st 2 7 8 13 msg.(s.(12)) msg.(s.(13));
  g st 3 4 9 14 msg.(s.(14)) msg.(s.(15))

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

let[@inline] get_byte_or_zero buf offset len idx =
  if idx < len then Bytes.get_uint8 buf (offset + idx) else 0

let block_words buf offset len =
  let out = Array.make 16 0 in
  for w = 0 to 15 do
    let base = w * 4 in
    let b0 = get_byte_or_zero buf offset len base in
    let b1 = get_byte_or_zero buf offset len (base + 1) in
    let b2 = get_byte_or_zero buf offset len (base + 2) in
    let b3 = get_byte_or_zero buf offset len (base + 3) in
    out.(w) <- b0 lor (b1 lsl 8) lor (b2 lsl 16) lor (b3 lsl 24)
  done;
  out

let cv_bytes (cv : int array) =
  let out = Bytes.create 32 in
  for i = 0 to 7 do
    let w = cv.(i) in
    Bytes.set_uint8 out (4 * i) (w land 0xFF);
    Bytes.set_uint8 out ((4 * i) + 1) ((w lsr 8) land 0xFF);
    Bytes.set_uint8 out ((4 * i) + 2) ((w lsr 16) land 0xFF);
    Bytes.set_uint8 out ((4 * i) + 3) ((w lsr 24) land 0xFF)
  done;
  out

type output = {
  cv : int array;
  block : int array;
  block_len : int;
  counter : int;
  flags : int;
}

let chaining_value o = compress o.cv o.block o.counter o.block_len o.flags

let root_hash o = cv_bytes (compress o.cv o.block 0 o.block_len (o.flags lor 8))

let rec chunk_loop buf counter fuel offset rem cv is_start =
  if fuel = 0 || rem <= 64 then
    {
      cv;
      block = block_words buf offset rem;
      block_len = rem land mask32;
      counter;
      flags = (if is_start then 1 else 0) lor 2;
    }
  else
    let next =
      compress cv (block_words buf offset 64) counter 64 (if is_start then 1 else 0)
    in
    chunk_loop buf counter (fuel - 1) (offset + 64) (rem - 64) next false

let chunk_output buf offset len counter = chunk_loop buf counter 16 offset len iv true

let parent_output left right =
  { cv = iv; block = Array.append left right; block_len = 64; counter = 0; flags = 4 }

let largest_pow2_lt n =
  let rec go fuel p = if fuel = 0 then p else if p * 2 < n then go (fuel - 1) (p * 2) else p in
  go 64 1

let rec subtree buf fuel offset len counter =
  if fuel = 0 || len <= 1024 then chunk_output buf offset len counter
  else
    let split = largest_pow2_lt len in
    let left = subtree buf (fuel - 1) offset split counter in
    let right = subtree buf (fuel - 1) (offset + split) (len - split) (counter + (split / 1024)) in
    parent_output (chaining_value left) (chaining_value right)

let mk_input n =
  let buf = Bytes.create n in
  for i = 0 to n - 1 do
    Bytes.set_uint8 buf i (i mod 251)
  done;
  buf

let hash_input n =
  let buf = mk_input n in
  root_hash (subtree buf 64 0 n 0)

let hex_digit n =
  if n < 10 then Char.chr (Char.code '0' + n) else Char.chr (Char.code 'a' + (n - 10))

let to_hex bs =
  let out = Bytes.create (Bytes.length bs * 2) in
  for i = 0 to Bytes.length bs - 1 do
    let b = Bytes.get_uint8 bs i in
    Bytes.set out (2 * i) (hex_digit (b / 16));
    Bytes.set out ((2 * i) + 1) (hex_digit (b mod 16))
  done;
  Bytes.to_string out

let entry n = hash_input n

let usage () =
  prerr_endline "usage: blake3 N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> print_endline (to_hex (entry (nat_arg n)))
  | _ -> usage ()
