let mask32 = 0xffffffff

let run_kernel_a passes =
  let len = 131072 in
  let a = ref (Bytes.init len (fun i -> Char.unsafe_chr ((i * 37 + 11) land 0xff))) in
  let b = ref (Bytes.init len (fun i -> Char.unsafe_chr ((i * 73 + 29) land 0xff))) in
  for _ = 0 to passes - 1 do
    let ba = !a and bb = !b in
    for i = 0 to len - 1 do
      let x = Char.code (Bytes.unsafe_get ba i) in
      let y = Char.code (Bytes.unsafe_get bb i) in
      Bytes.unsafe_set ba i (Char.unsafe_chr (((x lxor y) + 17) land 0xff))
    done;
    a := bb;
    b := ba
  done;
  let bb = !b in
  let h = ref 0 in
  for i = 0 to len - 1 do
    h := (!h * 131 + Char.code (Bytes.unsafe_get bb i)) mod 1000000007
  done;
  !h

let run_kernel_b passes =
  let len = 65536 in
  let u = ref (Array.init len (fun i -> (((i land mask32) * 2654435761) + 17) land mask32)) in
  let v = ref (Array.make len 0) in
  for _ = 0 to passes - 1 do
    let au = !u and av = !v in
    Array.unsafe_set av 0 (Array.unsafe_get au 0);
    for i = 1 to len - 2 do
      let s =
        (Array.unsafe_get au (i - 1))
        + (((Array.unsafe_get au i) lsl 1) land mask32)
        + (Array.unsafe_get au (i + 1))
      in
      Array.unsafe_set av i (s land mask32)
    done;
    Array.unsafe_set av (len - 1) (Array.unsafe_get au (len - 1));
    u := av;
    v := au
  done;
  let au = !u in
  let h = ref 0 in
  for i = 0 to len - 1 do
    h := (!h * 131 + Array.unsafe_get au i) mod 1000000007
  done;
  !h

let run_kernel_c gens =
  let w = 128 and h = 128 in
  let sz = w * h in
  let cur = ref (Bytes.make sz '\000') in
  let nxt = ref (Bytes.make sz '\000') in
  for r = 1 to h - 2 do
    for c = 1 to w - 2 do
      if (r * 31 + c * 17 + r * c * 7) mod 5 = 0 then
        Bytes.unsafe_set !cur (r * w + c) '\001'
    done
  done;
  for _ = 0 to gens - 1 do
    let bc = !cur and bn = !nxt in
    for r = 1 to h - 2 do
      let rp = (r - 1) * w and rc = r * w and rn = (r + 1) * w in
      for c = 1 to w - 2 do
        let nb =
          Char.code (Bytes.unsafe_get bc (rp + c - 1))
          + Char.code (Bytes.unsafe_get bc (rp + c))
          + Char.code (Bytes.unsafe_get bc (rp + c + 1))
          + Char.code (Bytes.unsafe_get bc (rc + c - 1))
          + Char.code (Bytes.unsafe_get bc (rc + c + 1))
          + Char.code (Bytes.unsafe_get bc (rn + c - 1))
          + Char.code (Bytes.unsafe_get bc (rn + c))
          + Char.code (Bytes.unsafe_get bc (rn + c + 1))
        in
        let cell = Char.code (Bytes.unsafe_get bc (rc + c)) in
        let alive = if nb = 3 || (cell = 1 && nb = 2) then '\001' else '\000' in
        Bytes.unsafe_set bn (rc + c) alive
      done
    done;
    cur := bn;
    nxt := bc
  done;
  let bc = !cur in
  let hash = ref 0 in
  for i = 0 to sz - 1 do
    hash := (!hash * 131 + Char.code (Bytes.unsafe_get bc i)) mod 1000000007
  done;
  !hash

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: vec-stencil N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let ha = run_kernel_a (n / 5) in
  let hb = run_kernel_b (n / 10) in
  let hc = run_kernel_c (n / 4) in
  let ans = (ha * 1000003 + hb * 131 + hc) mod 1000000007 in
  Printf.printf "%d\n" ans
