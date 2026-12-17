let mask32 = 0xffffffff

type header = { seq : int; tag : int; flags : int }

type msg =
  | Data of header * int * int
  | Ctrl of header * int

type ring8 = {
  r0 : int; r1 : int; r2 : int; r3 : int;
  r4 : int; r5 : int; r6 : int; r7 : int;
}

let[@inline always] ring_get r = function
  | 0 -> r.r0 | 1 -> r.r1 | 2 -> r.r2 | 3 -> r.r3
  | 4 -> r.r4 | 5 -> r.r5 | 6 -> r.r6 | _ -> r.r7

let[@inline always] ring_set r idx v =
  match idx with
  | 0 -> { r with r0 = v } | 1 -> { r with r1 = v }
  | 2 -> { r with r2 = v } | 3 -> { r with r3 = v }
  | 4 -> { r with r4 = v } | 5 -> { r with r5 = v }
  | 6 -> { r with r6 = v } | _ -> { r with r7 = v }

type state = {
  acc0 : int;
  acc1 : int;
  count : int;
  last_seq : int;
  ring : ring8;
}

let[@inline never] mk_msg i seed =
  let seq = i land mask32 in
  let tag = ((seq * 2654435761) land mask32) lxor seed in
  let flags = (tag lsr 16) land 0xff in
  let hdr = { seq; tag; flags } in
  if (tag land 3) = 0 then
    Ctrl (hdr, (tag lsr 8) lxor ((seq * 17) land mask32))
  else
    Data (hdr, (tag + seq) land mask32, ((tag lxor 0x9e3779b9) + ((seed lsl 3) land mask32)) land mask32)

let[@inline never] step s m =
  match m with
  | Data (hdr, v0, v1) ->
    let idx = hdr.seq mod 8 in
    let prev = ring_get s.ring idx in
    let mixed = ((prev lxor v0) + ((v1 * 33) land mask32) + hdr.flags) land mask32 in
    { acc0 = (s.acc0 + mixed) land mask32;
      acc1 = ((s.acc1 lxor (mixed lsr 7)) + hdr.tag) land mask32;
      count = s.count + 1;
      last_seq = hdr.seq;
      ring = ring_set s.ring idx mixed }
  | Ctrl (hdr, code) ->
    let idx = (hdr.seq + code) mod 8 in
    let prev = ring_get s.ring idx in
    let mixed = ((prev * 131) land mask32) lxor code lxor hdr.tag in
    { acc0 = (s.acc0 lxor mixed) land mask32;
      acc1 = (s.acc1 + (mixed land 0xffff) + hdr.flags) land mask32;
      count = s.count + 1;
      last_seq = hdr.seq;
      ring = ring_set s.ring idx mixed }

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: msg-loop N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let r0 = { r0 = 3; r1 = 20; r2 = 37; r3 = 54; r4 = 71; r5 = 88; r6 = 105; r7 = 122 } in
  let st = ref { acc0 = 0x12345678; acc1 = 0x9abcdef0; count = 0; last_seq = 0; ring = r0 } in
  for i = 0 to n - 1 do
    let m = mk_msg i (!st).acc0 in
    st := step !st m
  done;
  let s = !st in
  let h = ref ((s.acc0 + s.acc1 + s.count + s.last_seq) mod 1000000007) in
  let arr = [| s.ring.r0; s.ring.r1; s.ring.r2; s.ring.r3; s.ring.r4; s.ring.r5; s.ring.r6; s.ring.r7 |] in
  for i = 0 to 7 do
    h := (!h * 131 + arr.(i)) mod 1000000007
  done;
  Printf.printf "%d\n" !h
