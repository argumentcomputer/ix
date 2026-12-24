let mask32 = 0xffffffff

let[@inline always] uf_find parent x =
  let cur = ref x in
  let px = ref (Array.unsafe_get parent !cur) in
  while !px <> !cur do
    let gp = Array.unsafe_get parent !px in
    Array.unsafe_set parent !cur gp;
    cur := gp;
    px := Array.unsafe_get parent !cur
  done;
  !cur

let[@inline always] uf_union parent rank a b =
  let ra = uf_find parent a in
  let rb = uf_find parent b in
  if ra <> rb then begin
    let rka = Array.unsafe_get rank ra in
    let rkb = Array.unsafe_get rank rb in
    if rka < rkb then Array.unsafe_set parent ra rb
    else if rka > rkb then Array.unsafe_set parent rb ra
    else begin
      Array.unsafe_set parent rb ra;
      Array.unsafe_set rank ra (rka + 1)
    end
  end

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: unionfind N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  if n = 0 then (Printf.printf "0\n"; exit 0);
  let parent = Array.init n (fun i -> i) in
  let rank = Array.make n 0 in
  let seed = ref 0x12345678 in
  for _ = 0 to n * 2 - 1 do
    seed := ((!seed * 1664525) + 1013904223) land mask32;
    let a = !seed mod n in
    seed := ((!seed * 1664525) + 1013904223) land mask32;
    let b = !seed mod n in
    uf_union parent rank a b
  done;
  let comps = ref 0 in
  let h = ref 0 in
  for i = 0 to n - 1 do
    let root = uf_find parent i in
    if root = i then incr comps;
    h := (!h * 131 + root) mod 1000000007
  done;
  Printf.printf "%d\n" (!comps * 1000000007 + !h)
