let mk_json_buf n =
  let b = Buffer.create (n * 112 + 8) in
  Buffer.add_char b '[';
  for i = 0 to n - 1 do
    if i > 0 then Buffer.add_char b ',';
    Buffer.add_string b "{\"id\":";
    Buffer.add_string b (string_of_int (i + 1000));
    if i mod 2 = 0 then Buffer.add_string b ",\"ok\":true"
    else Buffer.add_string b ",\"ok\":false";
    Buffer.add_string b ",\"tag\":\"k";
    Buffer.add_string b (string_of_int (i mod 997));
    Buffer.add_string b "_\xc3\xa9\xe2\x82\xac";
    if i mod 3 = 0 then Buffer.add_string b "\\\"";
    Buffer.add_string b "\",\"vals\":[";
    Buffer.add_string b (string_of_int ((i * 17 + 3) mod 10000));
    Buffer.add_char b ',';
    Buffer.add_string b (string_of_int ((i * 31 + 7) mod 10000));
    Buffer.add_char b ',';
    Buffer.add_string b (string_of_int ((i * 53 + 11) mod 10000));
    Buffer.add_string b "],\"meta\":{\"k\":";
    Buffer.add_string b (string_of_int ((i * 7 + 1) mod 500));
    Buffer.add_string b ",\"z\":null}}\n"
  done;
  Buffer.add_string b "]\n";
  Buffer.to_bytes b

let[@inline always] is_cont b = (b land 0xc0) = 0x80

let scan_utf8 buf =
  let sz = Bytes.length buf in
  let i = ref 0 in
  let lines = ref 0 in
  let cps = ref 0 in
  let valid = ref 1 in
  while !i < sz && !valid = 1 do
    let b0 = Char.code (Bytes.unsafe_get buf !i) in
    if b0 < 0x80 then begin
      if b0 = 10 then incr lines;
      i := !i + 1;
      incr cps
    end else if b0 >= 0xc2 && b0 <= 0xdf then begin
      if !i + 1 < sz && is_cont (Char.code (Bytes.unsafe_get buf (!i + 1))) then begin
        i := !i + 2; incr cps
      end else valid := 0
    end else if b0 >= 0xe0 && b0 <= 0xef then begin
      if !i + 2 < sz then begin
        let b1 = Char.code (Bytes.unsafe_get buf (!i + 1)) in
        let b2 = Char.code (Bytes.unsafe_get buf (!i + 2)) in
        let ok1 =
          if b0 = 0xe0 then b1 >= 0xa0 && b1 <= 0xbf
          else if b0 = 0xed then b1 >= 0x80 && b1 <= 0x9f
          else is_cont b1
        in
        if ok1 && is_cont b2 then (i := !i + 3; incr cps) else valid := 0
      end else valid := 0
    end else if b0 >= 0xf0 && b0 <= 0xf4 then begin
      if !i + 3 < sz then begin
        let b1 = Char.code (Bytes.unsafe_get buf (!i + 1)) in
        let b2 = Char.code (Bytes.unsafe_get buf (!i + 2)) in
        let b3 = Char.code (Bytes.unsafe_get buf (!i + 3)) in
        let ok1 =
          if b0 = 0xf0 then b1 >= 0x90 && b1 <= 0xbf
          else if b0 = 0xf4 then b1 >= 0x80 && b1 <= 0x8f
          else is_cont b1
        in
        if ok1 && is_cont b2 && is_cont b3 then (i := !i + 4; incr cps) else valid := 0
      end else valid := 0
    end else valid := 0
  done;
  (!valid, !lines, !cps)

let[@inline always] skip_ws buf sz pos =
  let p = ref pos in
  while !p < sz do
    let b = Char.code (Bytes.unsafe_get buf !p) in
    if b = 32 || b = 10 || b = 13 || b = 9 then incr p
    else p := !p + sz
  done;
  if !p >= sz + pos then !p - sz else !p

let skip_ws2 buf sz pos =
  let rec go p =
    if p >= sz then p
    else
      let b = Char.code (Bytes.unsafe_get buf p) in
      if b = 32 || b = 10 || b = 13 || b = 9 then go (p + 1) else p
  in
  go pos

let parse_string buf sz pos =
  let rec go p h =
    if p >= sz then (p, h)
    else
      let b = Char.code (Bytes.unsafe_get buf p) in
      if b = 34 then (p + 1, h)
      else if b = 92 then
        if p + 1 < sz then
          let b2 = Char.code (Bytes.unsafe_get buf (p + 1)) in
          go (p + 2) ((h * 31 + b2 + 1) mod 1000000007)
        else (sz, h)
      else go (p + 1) ((h * 31 + b) mod 1000000007)
  in
  go pos 13

let parse_num buf sz pos =
  let rec go p acc =
    if p >= sz then (p, acc)
    else
      let b = Char.code (Bytes.unsafe_get buf p) in
      if b >= 48 && b <= 57 then go (p + 1) ((acc * 10 + (b - 48)) mod 1000000007)
      else (p, acc)
  in
  go pos 0

let rec parse_value buf sz pos =
  let p = skip_ws2 buf sz pos in
  if p >= sz then (p, 999998)
  else
    let b = Char.code (Bytes.unsafe_get buf p) in
    if b = 123 then begin
      let p1 = skip_ws2 buf sz (p + 1) in
      if p1 < sz && Char.code (Bytes.unsafe_get buf p1) = 125 then (p1 + 1, 7)
      else parse_obj buf sz p1 7
    end else if b = 91 then begin
      let p1 = skip_ws2 buf sz (p + 1) in
      if p1 < sz && Char.code (Bytes.unsafe_get buf p1) = 93 then (p1 + 1, 11)
      else parse_arr buf sz p1 11
    end else if b = 34 then parse_string buf sz (p + 1)
    else if b = 116 then (p + 4, 17)
    else if b = 102 then (p + 5, 19)
    else if b = 110 then (p + 4, 23)
    else if b >= 48 && b <= 57 then parse_num buf sz p
    else (p + 1, 999997)

and parse_obj buf sz pos acc =
  let p = skip_ws2 buf sz pos in
  if p >= sz || Char.code (Bytes.unsafe_get buf p) <> 34 then (p, 999996)
  else
    let (p1, kh) = parse_string buf sz (p + 1) in
    let p2 = skip_ws2 buf sz p1 in
    if p2 >= sz || Char.code (Bytes.unsafe_get buf p2) <> 58 then (p2, 999995)
    else
      let (p3, vh) = parse_value buf sz (p2 + 1) in
      let acc' = (acc * 131 + kh * 7 + vh + 3) mod 1000000007 in
      let p4 = skip_ws2 buf sz p3 in
      if p4 < sz && Char.code (Bytes.unsafe_get buf p4) = 44 then parse_obj buf sz (p4 + 1) acc'
      else if p4 < sz && Char.code (Bytes.unsafe_get buf p4) = 125 then (p4 + 1, acc')
      else (p4, 999994)

and parse_arr buf sz pos acc =
  let (p1, vh) = parse_value buf sz pos in
  let acc' = (acc * 131 + vh + 5) mod 1000000007 in
  let p2 = skip_ws2 buf sz p1 in
  if p2 < sz && Char.code (Bytes.unsafe_get buf p2) = 44 then parse_arr buf sz (p2 + 1) acc'
  else if p2 < sz && Char.code (Bytes.unsafe_get buf p2) = 93 then (p2 + 1, acc')
  else (p2, 999993)

let () =
  if Array.length Sys.argv <> 2 then (prerr_endline "usage: json-utf8 N"; exit 1);
  let n = int_of_string Sys.argv.(1) in
  let buf = mk_json_buf n in
  let sz = Bytes.length buf in
  let (valid, lines, cps) = scan_utf8 buf in
  let (end_pos, jh) = parse_value buf sz 0 in
  let end_ok = if end_pos + 1 >= sz then 1 else 0 in
  let combined = (lines + cps + jh) mod 1000000007 in
  let ans = (valid * 2 + end_ok) * 1000000007 + combined in
  Printf.printf "%d\n" ans
