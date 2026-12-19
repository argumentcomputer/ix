let mask32 = 0xffffffff

let[@inline always] hash32 k =
  let x = k lxor (k lsr 16) in
  let x = (x * 0x85ebca6b) land mask32 in
  let x = x lxor (x lsr 13) in
  let x = (x * 0xc2b2ae35) land mask32 in
  x lxor (x lsr 16)

type hmap = {
  mutable keys : int array;
  mutable vals : int array;
  mutable len  : int;
  mutable cap  : int;
}

let empty_map cap = {
  keys = Array.make cap 0;
  vals = Array.make cap 0;
  len = 0;
  cap;
}

let[@inline always] probe_insert keys vals mask k v len_ref =
  let idx = ref ((hash32 k) land mask) in
  let done_ = ref false in
  while not !done_ do
    let cur = Array.unsafe_get keys !idx in
    if cur = 0 then begin
      Array.unsafe_set keys !idx k;
      Array.unsafe_set vals !idx v;
      incr len_ref;
      done_ := true
    end else if cur = k then begin
      Array.unsafe_set vals !idx v;
      done_ := true
    end else
      idx := (!idx + 1) land mask
  done

let rehash m =
  let ncap = m.cap * 2 in
  let nmask = ncap - 1 in
  let nkeys = Array.make ncap 0 in
  let nvals = Array.make ncap 0 in
  let nlen = ref 0 in
  for i = 0 to m.cap - 1 do
    let k = Array.unsafe_get m.keys i in
    if k <> 0 then
      probe_insert nkeys nvals nmask k (Array.unsafe_get m.vals i) nlen
  done;
  m.keys <- nkeys;
  m.vals <- nvals;
  m.len <- !nlen;
  m.cap <- ncap

let[@inline always] insert m k v =
  if (m.len + 1) * 8 >= m.cap * 5 then rehash m;
  let mask = m.cap - 1 in
  let idx = ref ((hash32 k) land mask) in
  let done_ = ref false in
  while not !done_ do
    let cur = Array.unsafe_get m.keys !idx in
    if cur = 0 then begin
      Array.unsafe_set m.keys !idx k;
      Array.unsafe_set m.vals !idx v;
      m.len <- m.len + 1;
      done_ := true
    end else if cur = k then begin
      Array.unsafe_set m.vals !idx v;
      done_ := true
    end else
      idx := (!idx + 1) land mask
  done

let[@inline always] get m k =
  let mask = m.cap - 1 in
  let idx = ref ((hash32 k) land mask) in
  let res = ref 0 in
  let done_ = ref false in
  while not !done_ do
    let cur = Array.unsafe_get m.keys !idx in
    if cur = 0 then done_ := true
    else if cur = k then (res := Array.unsafe_get m.vals !idx; done_ := true)
    else idx := (!idx + 1) land mask
  done;
  !res

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: hash-map N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let m = empty_map 16 in
  let key_mod = if n = 0 then 1 else n * 2 in
  for i = 0 to n - 1 do
    let raw = (((i land mask32) * 2654435761) + 17) land mask32 in
    let k = (raw mod key_mod) + 1 in
    let v = ((i * 131 + 7) mod 1000000007) + 1 in
    insert m k v
  done;
  let q_mod = if n = 0 then 1 else n * 3 in
  let hits = ref 0 in
  let acc = ref 0 in
  for i = 0 to n * 2 - 1 do
    let raw = (((i land mask32) * 1103515245) + 12345) land mask32 in
    let k = (raw mod q_mod) + 1 in
    let v = get m k in
    if v <> 0 then begin
      incr hits;
      acc := (!acc * 31 + v) mod 1000000007
    end
  done;
  for i = 0 to n / 2 - 1 do
    let raw = (((i land mask32) * 2654435761) + 17) land mask32 in
    let k = (raw mod key_mod) + 1 in
    let cur = get m k in
    insert m k ((cur + i + 1) land mask32)
  done;
  let final_hash = ref ((m.len + !hits + !acc) mod 1000000007) in
  for i = 0 to n / 4 - 1 do
    let raw = (((i land mask32) * 2654435761) + 17) land mask32 in
    let k = (raw mod key_mod) + 1 in
    let v = get m k in
    final_hash := (!final_hash * 131 + v) mod 1000000007
  done;
  Printf.printf "%d\n" !final_hash
