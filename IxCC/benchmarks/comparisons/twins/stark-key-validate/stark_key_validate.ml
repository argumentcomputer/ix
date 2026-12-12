(* IxCC benchmark twin, OCaml: fixture `stark-key-validate` (rung K4 / Self-Hosted).

   Ports IxCC/benchmarks/fixtures/stark-key-validate/StarkKeyValidate.lean:
   Protocol `v6` Multi-STARK verifying-key structural + BLAKE3 validation kernel
   modeled directly on `Ix/Cert/MultiStark/StarkKey.lean`.

   Numeric domain: OCaml int (63-bit signed); UInt32 words masked with 0xFFFFFFFF;
   test n = 50 (40984426704), bench n = 4000 (3200901068857).

   Build: ocamlfind ocamlopt -O3 stark_key_validate.ml -o stark_key_validate *)

(* 1. Pure BLAKE3 (hash_bytes + derive_key_bytes) *)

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

let flag_chunk_start = 1
let flag_chunk_end = 2
let flag_parent = 4
let flag_root = 8
let flag_derive_key_context = 32
let flag_derive_key_material = 64

let vk_ctx_bytes = Bytes.of_string "multi-stark/v6/vk"

let[@inline] rotr32 w c = (w lsr c) lor ((w lsl (32 - c)) land mask32)

let[@inline] g (st : int array) a b c d mx my =
  let va = st.(a) and vb = st.(b) and vc = st.(c) and vd = st.(d) in
  let va = (va + vb + mx) land mask32 in
  let vd = rotr32 (vd lxor va) 16 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 12 in
  let va = (va + vb + my) land mask32 in
  let vd = rotr32 (vd lxor va) 8 in
  let vc = (vc + vd) land mask32 in
  let vb = rotr32 (vb lxor vc) 7 in
  st.(a) <- va; st.(b) <- vb; st.(c) <- vc; st.(d) <- vd

let b3_round st (msg : int array) (s : int array) =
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
  b3_round st msg sched0;
  b3_round st msg sched1;
  b3_round st msg sched2;
  b3_round st msg sched3;
  b3_round st msg sched4;
  b3_round st msg sched5;
  b3_round st msg sched6;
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

type b3_output = {
  cv : int array;
  block : int array;
  block_len : int;
  counter : int;
  flags : int;
}

let chaining_value o = compress o.cv o.block o.counter o.block_len o.flags

let rec chunk_loop flags buf counter fuel offset rem cv is_start =
  let sf = if is_start then flag_chunk_start else 0 in
  if fuel = 0 || rem <= 64 then
    { cv; block = block_words buf offset rem; block_len = rem land mask32;
      counter; flags = flags lor sf lor flag_chunk_end }
  else
    let next = compress cv (block_words buf offset 64) counter 64 (flags lor sf) in
    chunk_loop flags buf counter (fuel - 1) (offset + 64) (rem - 64) next false

let parent_output key flags left right =
  { cv = key; block = Array.append left right; block_len = 64; counter = 0; flags = flags lor flag_parent }

let largest_pow2_lt n =
  let rec go p = if p * 2 < n then go (p * 2) else p in
  go 1

let rec subtree key flags buf fuel offset len counter =
  if fuel = 0 || len <= 1024 then chunk_loop flags buf counter 16 offset len key true
  else
    let split = largest_pow2_lt len in
    let left = subtree key flags buf (fuel - 1) offset split counter in
    let right = subtree key flags buf (fuel - 1) (offset + split) (len - split) (counter + (split / 1024)) in
    parent_output key flags (chaining_value left) (chaining_value right)

let digest_cv key flags buf =
  let out = subtree key flags buf 64 0 (Bytes.length buf) 0 in
  compress out.cv out.block 0 out.block_len (out.flags lor flag_root)

let hash_bytes buf = cv_bytes (digest_cv iv 0 buf)

let derive_key_bytes ctx buf =
  let ctx_cv = digest_cv iv flag_derive_key_context ctx in
  cv_bytes (digest_cv ctx_cv flag_derive_key_material buf)

(* 2. Protocol v6 Verifying-Key AST *)

let max_lookup_group = 8
let lookup_num_publics = 12
let max_node_degree = 0xFFFF_FFFF
let max_proof_of_work_bits = 32
let no_prep_index = 0xFFFF

type stark_params = {
  log_blowup : int;
  cap_height : int;
  log_final_poly_len : int;
  max_log_arity : int;
  num_queries : int;
  commit_pow_bits : int;
  query_pow_bits : int;
}

type col_source = Preprocessed | Main | Stage2
type row_offset = Current | Next

type graph_node =
  | Const of int * int
  | Var of col_source * row_offset * int
  | PublicInput of int
  | IsFirstRow
  | IsLastRow
  | IsTransition
  | Add of int * int
  | Sub of int * int
  | Mul of int * int
  | Neg of int

type compiled_lookup = {
  multiplicity : int;
  args : int array;
}

type sys_circuit = {
  main_width : int;
  prep_width : int;
  prep_height : int;
  max_constraint_degree : int;
  lookup_group_size : int;
  lookup_prefix_len : int;
  nodes : graph_node array;
  zeros : int array;
  lookups : compiled_lookup array;
}

type stark_system = {
  vk_digest : bytes;
  params : stark_params;
  circuits : sys_circuit array;
  prep_commit : bytes array option;
  prep_indices : int option array;
}

let nat_log2 n =
  let rec go x acc = if x <= 1 then acc else go (x lsr 1) (acc + 1) in
  go n 0

let is_pow2 n = n > 0 && (n land (n - 1)) = 0

let logup_group_count c =
  let k = if c.lookup_group_size = 0 then 1 else c.lookup_group_size in
  (Array.length c.lookups + k - 1) / k

let stage2_width c =
  let gc = logup_group_count c in
  (if gc = 0 then 1 else gc) * 3

let constraint_count c =
  let gc = logup_group_count c in
  Array.length c.zeros + ((if gc = 0 then 1 else gc) * 3)

let respects_blowup_budget log_blowup c =
  let m = if c.max_constraint_degree < 2 then 2 else c.max_constraint_degree in
  let n = m - 1 in
  n <= 1 || nat_log2 (n - 1) < log_blowup

let is_lookup_plain = function
  | Const _ | Add _ | Sub _ | Mul _ | Neg _ -> true
  | Var (Stage2, _, _) -> false
  | Var _ -> true
  | PublicInput _ | IsFirstRow | IsLastRow | IsTransition -> false

let children_lt idx = function
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> a < idx && b < idx
  | Neg a -> a < idx
  | _ -> true

(* 3. Buffer helpers & Wire Decoder *)

let push_u8 buf v = Buffer.add_uint8 buf (v land 0xFF)

let push_u16le buf v =
  Buffer.add_uint8 buf (v land 0xFF);
  Buffer.add_uint8 buf ((v lsr 8) land 0xFF)

let push_u32le buf v =
  Buffer.add_uint8 buf (v land 0xFF);
  Buffer.add_uint8 buf ((v lsr 8) land 0xFF);
  Buffer.add_uint8 buf ((v lsr 16) land 0xFF);
  Buffer.add_uint8 buf ((v lsr 24) land 0xFF)

let push_u64le buf v =
  push_u32le buf (v land mask32);
  push_u32le buf ((v lsr 32) land mask32)

exception Decode_fail

type cursor = { data : bytes; len : int; mutable pos : int }

let read_u8 c =
  if c.pos >= c.len then raise Decode_fail;
  let v = Bytes.get_uint8 c.data c.pos in
  c.pos <- c.pos + 1;
  v

let read_u16le c =
  if c.pos + 2 > c.len then raise Decode_fail;
  let b0 = Bytes.get_uint8 c.data c.pos in
  let b1 = Bytes.get_uint8 c.data (c.pos + 1) in
  c.pos <- c.pos + 2;
  b0 lor (b1 lsl 8)

let read_u32le c =
  if c.pos + 4 > c.len then raise Decode_fail;
  let b0 = Bytes.get_uint8 c.data c.pos in
  let b1 = Bytes.get_uint8 c.data (c.pos + 1) in
  let b2 = Bytes.get_uint8 c.data (c.pos + 2) in
  let b3 = Bytes.get_uint8 c.data (c.pos + 3) in
  c.pos <- c.pos + 4;
  b0 lor (b1 lsl 8) lor (b2 lsl 16) lor (b3 lsl 24)

let read_bytes_n c n =
  if c.pos + n > c.len then raise Decode_fail;
  let out = Bytes.sub c.data c.pos n in
  c.pos <- c.pos + n;
  out

let read_graph_node c idx =
  let tag = read_u8 c in
  if tag = 0 then Const (read_u16le c, 0)
  else if tag = 1 then (
    let lo = read_u32le c in
    let hi = read_u32le c in
    if hi = 0 && lo <= 0xFFFF then raise Decode_fail;
    if hi = 0xFFFF_FFFF && lo >= 1 then raise Decode_fail;
    Const (lo, hi))
  else if tag = 2 then PublicInput (read_u8 c)
  else if tag = 3 then IsFirstRow
  else if tag = 4 then IsLastRow
  else if tag = 5 then IsTransition
  else if tag >= 6 && tag <= 8 then (
    let a = read_u16le c in
    let b = read_u16le c in
    if a >= idx || b >= idx then raise Decode_fail;
    if tag = 6 then Add (a, b) else if tag = 7 then Sub (a, b) else Mul (a, b))
  else if tag = 9 then (
    let a = read_u16le c in
    if a >= idx then raise Decode_fail;
    Neg a)
  else if tag >= 10 && tag <= 15 then (
    let code = tag - 10 in
    let src = if code / 2 = 0 then Preprocessed else if code / 2 = 1 then Main else Stage2 in
    let off = if code mod 2 = 0 then Current else Next in
    Var (src, off, read_u16le c))
  else raise Decode_fail

let read_sys_circuit c =
  let main_width = read_u16le c in
  let prep_width = read_u16le c in
  let prep_height = read_u32le c in
  let max_constraint_degree = read_u16le c in
  let lookup_group_size = read_u8 c in
  let node_count = read_u16le c in
  let lookup_prefix_len = read_u16le c in
  if lookup_prefix_len > node_count || node_count > c.len - c.pos then raise Decode_fail;
  let nodes = Array.init node_count (fun i -> read_graph_node c i) in
  let zero_count = read_u16le c in
  if zero_count > c.len - c.pos then raise Decode_fail;
  let zeros = Array.init zero_count (fun _ -> read_u16le c) in
  let lookup_count = read_u16le c in
  if lookup_count > c.len - c.pos then raise Decode_fail;
  let lookups =
    Array.init lookup_count (fun _ ->
        let multiplicity = read_u16le c in
        let argc = read_u16le c in
        if argc > c.len - c.pos then raise Decode_fail;
        let args = Array.init argc (fun _ -> read_u16le c) in
        { multiplicity; args })
  in
  { main_width; prep_width; prep_height; max_constraint_degree;
    lookup_group_size; lookup_prefix_len; nodes; zeros; lookups }

let decode_raw data =
  try
    let c = { data; len = Bytes.length data; pos = 0 } in
    if read_u16le c <> 6 then raise Decode_fail;
    if read_u16le c <> 3 then raise Decode_fail;
    if read_u16le c <> 1 then raise Decode_fail;
    let vk_digest = read_bytes_n c 32 in
    let log_blowup = read_u16le c in
    let cap_height = read_u16le c in
    let log_final_poly_len = read_u16le c in
    let max_log_arity = read_u16le c in
    let num_queries = read_u16le c in
    let commit_pow_bits = read_u16le c in
    let query_pow_bits = read_u16le c in
    let params = { log_blowup; cap_height; log_final_poly_len; max_log_arity;
                   num_queries; commit_pow_bits; query_pow_bits } in
    let circuit_count = read_u16le c in
    if circuit_count > c.len - c.pos then raise Decode_fail;
    let circuits = Array.init circuit_count (fun _ -> read_sys_circuit c) in
    let opt_tag = read_u8 c in
    let prep_commit =
      if opt_tag = 0 then None
      else if opt_tag = 1 then (
        let cap_len = read_u16le c in
        if (not (is_pow2 cap_len)) || cap_len * 32 > c.len - c.pos then raise Decode_fail;
        Some (Array.init cap_len (fun _ -> read_bytes_n c 32)))
      else raise Decode_fail
    in
    let prep_indices =
      Array.init circuit_count (fun _ ->
          let idx = read_u16le c in
          if idx = no_prep_index then None else Some idx)
    in
    if c.pos <> c.len then raise Decode_fail;
    Some { vk_digest; params; circuits; prep_commit; prep_indices }
  with Decode_fail -> None

(* 4. Structural, Security-Floor & Cryptographic Validation *)

let check_security_floor p =
  if p.cap_height <> 0 || p.log_final_poly_len <> 0 || p.max_log_arity <> 1 then false
  else if p.log_blowup < 1 || p.log_blowup > 4 then false
  else if p.commit_pow_bits > max_proof_of_work_bits || p.query_pow_bits > max_proof_of_work_bits then false
  else
    let min_q =
      match p.log_blowup with 1 -> 128 | 2 -> 64 | 3 -> 43 | _ -> 32
    in
    p.num_queries >= min_q && (p.num_queries * p.log_blowup) + p.query_pow_bits >= 128

let sweep_degrees nodes =
  let n = Array.length nodes in
  let degs = Array.make n 0 in
  let ok = ref true in
  let i = ref 0 in
  while !i < n && !ok do
    let idx = !i in
    (match nodes.(idx) with
     | Const _ | PublicInput _ | IsTransition -> degs.(idx) <- 0
     | Var _ | IsFirstRow | IsLastRow -> degs.(idx) <- 1
     | Add (a, b) | Sub (a, b) ->
         if a < idx && b < idx then degs.(idx) <- max degs.(a) degs.(b) else ok := false
     | Mul (a, b) ->
         if a < idx && b < idx then (
           let sum = degs.(a) + degs.(b) in
           if sum > max_node_degree then ok := false else degs.(idx) <- sum)
         else ok := false
     | Neg a -> if a < idx then degs.(idx) <- degs.(a) else ok := false);
    incr i
  done;
  if !ok then Some degs else None

let check_zeros_no_stage2 c =
  let n = Array.length c.nodes in
  let reached = Array.make n false in
  let ok = ref true in
  for i = 0 to Array.length c.zeros - 1 do
    let z = c.zeros.(i) in
    if z < n then reached.(z) <- true else ok := false
  done;
  if not !ok then false
  else (
    let k = ref 0 in
    while !k < n && !ok do
      let id = n - 1 - !k in
      if reached.(id) then
        match c.nodes.(id) with
        | Var (Stage2, _, _) -> ok := false
        | Add (a, b) | Sub (a, b) | Mul (a, b) ->
            if a < n then reached.(a) <- true;
            if b < n then reached.(b) <- true
        | Neg a -> if a < n then reached.(a) <- true
        | _ -> ()
      else ();
      incr k
    done;
    !ok)

let derive_lookup_degree degs c =
  let k = if c.lookup_group_size = 0 then 1 else c.lookup_group_size in
  let n_lk = Array.length c.lookups in
  let num_groups = (n_lk + k - 1) / k in
  let lookup_deg = ref 1 in
  for g = 0 to num_groups - 1 do
    let start = g * k in
    let stop = min (start + k) n_lk in
    let m_degs = Array.make (stop - start) 0 in
    let sum = ref 0 in
    for j = start to stop - 1 do
      let lk = c.lookups.(j) in
      let md = ref 0 in
      for ai = 0 to Array.length lk.args - 1 do
        let d = degs.(lk.args.(ai)) in
        if d > !md then md := d
      done;
      sum := !sum + !md;
      m_degs.(j - start) <- !md
    done;
    if !sum + 1 > !lookup_deg then lookup_deg := !sum + 1;
    for off = 0 to stop - start - 1 do
      let lk = c.lookups.(start + off) in
      let mt = degs.(lk.multiplicity) + (!sum - m_degs.(off)) in
      if mt > !lookup_deg then lookup_deg := mt
    done
  done;
  !lookup_deg

let validate_circuit log_blowup c =
  let n = Array.length c.nodes in
  if c.prep_height = 0 && c.prep_width <> 0 then 2
  else if c.prep_height <> 0 && (c.prep_width = 0 || not (is_pow2 c.prep_height)) then 2
  else if c.lookup_group_size < 1 || c.lookup_group_size > max_lookup_group then 2
  else if c.lookup_prefix_len > n then 2
  else
    let err = ref 0 in
    for i = 0 to n - 1 do
      if !err = 0 && not (children_lt i c.nodes.(i)) then err := 3
    done;
    if !err <> 0 then !err
    else
      match sweep_degrees c.nodes with
      | None -> 3
      | Some degs ->
          let s2w = stage2_width c in
          for i = 0 to n - 1 do
            if !err = 0 then
              match c.nodes.(i) with
              | PublicInput idx -> if idx >= lookup_num_publics then err := 4
              | Var (Preprocessed, _, col) -> if col >= c.prep_width then err := 4
              | Var (Main, _, col) -> if col >= c.main_width then err := 4
              | Var (Stage2, _, col) -> if col >= s2w then err := 4
              | _ -> ()
          done;
          if !err <> 0 then !err
          else
            let user_max_deg = ref 0 in
            for i = 0 to Array.length c.zeros - 1 do
              if !err = 0 then
                let z = c.zeros.(i) in
                if z >= n then err := 4
                else if degs.(z) > !user_max_deg then user_max_deg := degs.(z)
            done;
            for i = 0 to c.lookup_prefix_len - 1 do
              if !err = 0 && not (is_lookup_plain c.nodes.(i)) then err := 5
            done;
            for i = 0 to Array.length c.lookups - 1 do
              if !err = 0 then (
                let lk = c.lookups.(i) in
                if lk.multiplicity >= c.lookup_prefix_len then err := 5;
                for ai = 0 to Array.length lk.args - 1 do
                  if !err = 0 && lk.args.(ai) >= c.lookup_prefix_len then err := 5
                done)
            done;
            if !err <> 0 then !err
            else if not (check_zeros_no_stage2 c) then 6
            else
              let lookup_deg = derive_lookup_degree degs c in
              let expected_max = max !user_max_deg lookup_deg in
              if expected_max <> c.max_constraint_degree then 7
              else if not (respects_blowup_budget log_blowup c) then 7
              else 0

let vk_digest_preimage circuits =
  let buf = Buffer.create 1024 in
  push_u64le buf 3;
  push_u8 buf 2;
  push_u64le buf (Array.length circuits);
  for ci = 0 to Array.length circuits - 1 do
    let c = circuits.(ci) in
    let degs = match sweep_degrees c.nodes with Some d -> d | None -> [||] in
    let user_max_deg = ref 0 in
    for zi = 0 to Array.length c.zeros - 1 do
      let z = c.zeros.(zi) in
      let d = if z < Array.length degs then degs.(z) else 0 in
      if d > !user_max_deg then user_max_deg := d
    done;
    push_u64le buf c.main_width;
    push_u64le buf c.prep_width;
    push_u64le buf c.prep_height;
    push_u64le buf (Array.length c.lookups);
    push_u64le buf (stage2_width c);
    push_u64le buf lookup_num_publics;
    push_u64le buf c.lookup_group_size;
    push_u64le buf (constraint_count c);
    push_u64le buf c.max_constraint_degree;
    push_u64le buf c.lookup_prefix_len;
    push_u32le buf !user_max_deg;
    push_u64le buf (Array.length c.nodes);
    for ni = 0 to Array.length c.nodes - 1 do
      match c.nodes.(ni) with
      | Const (lo, hi) ->
          push_u8 buf 0; push_u32le buf lo; push_u32le buf hi
      | Var (src, off, col) ->
          let st = match src with Preprocessed -> 0 | Main -> 1 | Stage2 -> 2 in
          let ot = match off with Current -> 0 | Next -> 1 in
          push_u8 buf 1; push_u8 buf st; push_u8 buf ot; push_u32le buf col
      | PublicInput idx -> push_u8 buf 2; push_u32le buf idx
      | IsFirstRow -> push_u8 buf 3
      | IsLastRow -> push_u8 buf 4
      | IsTransition -> push_u8 buf 5
      | Add (a, b) -> push_u8 buf 6; push_u32le buf a; push_u32le buf b
      | Sub (a, b) -> push_u8 buf 7; push_u32le buf a; push_u32le buf b
      | Mul (a, b) -> push_u8 buf 8; push_u32le buf a; push_u32le buf b
      | Neg a -> push_u8 buf 9; push_u32le buf a
    done;
    push_u64le buf (Array.length c.zeros);
    for zi = 0 to Array.length c.zeros - 1 do push_u32le buf c.zeros.(zi) done;
    push_u64le buf (Array.length c.lookups);
    for li = 0 to Array.length c.lookups - 1 do
      let lk = c.lookups.(li) in
      push_u32le buf lk.multiplicity;
      push_u64le buf (Array.length lk.args);
      for ai = 0 to Array.length lk.args - 1 do push_u32le buf lk.args.(ai) done
    done
  done;
  Buffer.to_bytes buf

let check_preprocessed_trailer sys =
  if Array.length sys.prep_indices <> Array.length sys.circuits then false
  else
    let ranked = ref 0 in
    let max_prep_log = ref 0 in
    let ok = ref true in
    for ci = 0 to Array.length sys.circuits - 1 do
      if !ok then (
        let c = sys.circuits.(ci) in
        let has_prep = c.prep_height > 0 in
        match sys.prep_indices.(ci) with
        | None -> if has_prep then ok := false
        | Some v ->
            if (not has_prep) || v <> !ranked then ok := false
            else (
              incr ranked;
              let lg = nat_log2 c.prep_height in
              if lg > !max_prep_log then max_prep_log := lg))
    done;
    if not !ok then false
    else
      match (sys.prep_commit, !ranked <> 0) with
      | Some cap, true ->
          let cap_len = Array.length cap in
          if not (is_pow2 cap_len) then false
          else
            let max_lde = !max_prep_log + sys.params.log_blowup in
            let shift = min sys.params.cap_height max_lde in
            if shift >= 32 then false else cap_len = (1 lsl shift)
      | None, false -> true
      | _ -> false

let first_word_le b =
  Bytes.get_uint8 b 0
  lor (Bytes.get_uint8 b 1 lsl 8)
  lor (Bytes.get_uint8 b 2 lsl 16)
  lor (Bytes.get_uint8 b 3 lsl 24)

let validate_v6 raw =
  match decode_raw raw with
  | None -> (false, 1)
  | Some sys ->
      if not (check_security_floor sys.params) then (false, 2)
      else
        let err = ref 0 in
        for ci = 0 to Array.length sys.circuits - 1 do
          if !err = 0 then err := validate_circuit sys.params.log_blowup sys.circuits.(ci)
        done;
        if !err <> 0 then (false, !err)
        else if not (check_preprocessed_trailer sys) then (false, 8)
        else
          let exp_digest = derive_key_bytes vk_ctx_bytes (vk_digest_preimage sys.circuits) in
          if not (Bytes.equal exp_digest sys.vk_digest) then (false, 9)
          else (true, first_word_le (hash_bytes raw))

(* 5. Deterministic Synthetic Protocol v6 VK Stream *)

let encode_node buf = function
  | Const (lo, hi) ->
      if hi = 0 && lo <= 0xFFFF then (push_u8 buf 0; push_u16le buf lo)
      else (push_u8 buf 1; push_u32le buf lo; push_u32le buf hi)
  | PublicInput idx -> push_u8 buf 2; push_u8 buf idx
  | IsFirstRow -> push_u8 buf 3
  | IsLastRow -> push_u8 buf 4
  | IsTransition -> push_u8 buf 5
  | Add (a, b) -> push_u8 buf 6; push_u16le buf a; push_u16le buf b
  | Sub (a, b) -> push_u8 buf 7; push_u16le buf a; push_u16le buf b
  | Mul (a, b) -> push_u8 buf 8; push_u16le buf a; push_u16le buf b
  | Neg a -> push_u8 buf 9; push_u16le buf a
  | Var (src, off, col) ->
      let s = match src with Preprocessed -> 0 | Main -> 1 | Stage2 -> 2 in
      let o = match off with Current -> 0 | Next -> 1 in
      push_u8 buf (10 + (s * 2) + o);
      push_u16le buf col

let mk_circuit seed ci tamper_kind =
  let main_width = 8 + ((seed + ci) mod 4) in
  let has_prep = ci = 0 in
  let prep_width = if has_prep then 4 else 0 in
  let prep_height = if has_prep then 64 else 0 in
  let extra = 8 + ((seed + ci) mod 5) in
  let nodes = Array.make (23 + (extra * 4)) IsFirstRow in
  let zeros = Array.make extra 0 in
  let p = ref 0 in
  let add nd = nodes.(!p) <- nd; incr p in
  add (Const (((seed * 17) + (ci * 3) + 1) mod 65000, 0));
  let big_lo = 0x10001 + (((seed * 97) + (ci * 13)) mod 60000) in
  let big_hi = 0x12345600 + ((seed + ci) mod 200) in
  let big_lo, big_hi =
    if tamper_kind = 3 && ci = 0 then (1, 0xFFFF_FFFF) else (big_lo, big_hi)
  in
  add (Const (big_lo, big_hi));
  for col = 0 to 3 do add (Var (Main, Current, col)) done;
  for col = 0 to 3 do add (Var (Main, Next, col)) done;
  if has_prep then (
    add (Var (Preprocessed, Current, 0));
    add (Var (Preprocessed, Current, 1)))
  else (
    add (Var (Main, Current, 4));
    add (Var (Main, Current, 5)));
  add (Add (2, 3));
  add (Sub (4, 0));
  add (Add (5, 1));
  add (Neg 12);
  add (Add (13, 10));
  add (Sub (14, 11));
  add (PublicInput ((seed + ci) mod 12));
  add IsFirstRow;
  add IsLastRow;
  add IsTransition;
  add (Var (Stage2, Current, 0));
  for k = 0 to extra - 1 do
    let base = !p in
    let lhs = 2 + (k mod 4) in
    let rhs = 6 + (k mod 4) in
    let sel = if k mod 3 = 0 then 19 else if k mod 3 = 1 then 20 else 21 in
    let a = if tamper_kind = 2 && ci = 0 && k = 0 then 22 else lhs in
    add (Sub (a, rhs));
    add (Mul (base, 12 + (k mod 4)));
    add (Mul (base + 1, sel));
    add (Sub (base + 2, 18));
    zeros.(k) <- base + 3
  done;
  let lookups =
    [| { multiplicity = 0; args = [| 12; 13 |] };
       { multiplicity = 1; args = [| 14; 15 |] };
       { multiplicity = 0; args = [| 16; 17 |] } |]
  in
  { main_width; prep_width; prep_height; max_constraint_degree = 3;
    lookup_group_size = 2; lookup_prefix_len = 18; nodes; zeros; lookups }

let mk_synthetic_vk idx =
  let tamper_kind = if idx mod 5 = 4 then ((idx / 5) mod 4) + 1 else 0 in
  let circuits = Array.init 3 (fun ci -> mk_circuit idx ci tamper_kind) in
  let vk_digest = derive_key_bytes vk_ctx_bytes (vk_digest_preimage circuits) in
  if tamper_kind = 1 then Bytes.set_uint8 vk_digest 0 (Bytes.get_uint8 vk_digest 0 lxor 0x80);
  let buf = Buffer.create 1024 in
  push_u16le buf 6;
  push_u16le buf 3;
  push_u16le buf 1;
  Buffer.add_bytes buf vk_digest;
  push_u16le buf 2; push_u16le buf 0; push_u16le buf 0; push_u16le buf 1;
  push_u16le buf 64; push_u16le buf 16; push_u16le buf 16;
  push_u16le buf 3;
  for ci = 0 to 2 do
    let c = circuits.(ci) in
    push_u16le buf c.main_width;
    push_u16le buf c.prep_width;
    push_u32le buf c.prep_height;
    push_u16le buf c.max_constraint_degree;
    push_u8 buf c.lookup_group_size;
    push_u16le buf (Array.length c.nodes);
    push_u16le buf c.lookup_prefix_len;
    for ni = 0 to Array.length c.nodes - 1 do encode_node buf c.nodes.(ni) done;
    push_u16le buf (Array.length c.zeros);
    for zi = 0 to Array.length c.zeros - 1 do push_u16le buf c.zeros.(zi) done;
    push_u16le buf (Array.length c.lookups);
    for li = 0 to Array.length c.lookups - 1 do
      let lk = c.lookups.(li) in
      push_u16le buf lk.multiplicity;
      push_u16le buf (Array.length lk.args);
      for ai = 0 to Array.length lk.args - 1 do push_u16le buf lk.args.(ai) done
    done
  done;
  push_u8 buf 1;
  push_u16le buf 1;
  Buffer.add_bytes buf (hash_bytes vk_digest);
  push_u16le buf 0;
  push_u16le buf no_prep_index;
  push_u16le buf no_prep_index;
  if tamper_kind = 4 then push_u8 buf 0;
  Buffer.to_bytes buf

let entry n =
  let count = if n = 0 then 1 else n in
  let valid_count = ref 0 in
  let acc = ref 0 in
  for idx = 0 to count - 1 do
    let ok, v = validate_v6 (mk_synthetic_vk idx) in
    if ok then incr valid_count;
    acc := ((!acc * 131) + v) mod 1000000007
  done;
  (!valid_count * 1000000007) + !acc

let usage () =
  prerr_endline "usage: stark_key_validate N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
