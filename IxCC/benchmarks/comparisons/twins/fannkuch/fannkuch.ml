(* IxCC benchmark twin, OCaml: fixture `fannkuch` (rung K4).

   Ports IxCC/benchmarks/fixtures/fannkuch/Fannkuch.lean (CLBG Fannkuch-Redux
   over integer arrays). Mutates perm, perm1 and count in place, returning
   `maxFlips * 1000000007 + checksum`.

   Numeric domain: OCaml int (63-bit signed); test n = 7 (16000000340),
   bench n = 10 (38000073462).

   Build: ocamlfind ocamlopt -O3 fannkuch.ml -o fannkuch *)

let fannkuch n =
  if n <= 1 then 0
  else begin
    let perm = Array.init n (fun i -> i) in
    let perm1 = Array.init n (fun i -> i) in
    let count = Array.init n (fun i -> i) in
    let max_flips = ref 0 in
    let pos_sum = ref 0 in
    let neg_sum = ref 0 in
    let is_even = ref true in
    let r = ref n in
    let running = ref true in
    while !running do
      while !r > 1 do
        count.(!r - 1) <- !r;
        decr r
      done;
      let flips = ref 0 in
      if perm1.(0) <> 0 then begin
        for i = 0 to n - 1 do
          perm.(i) <- perm1.(i)
        done;
        let k = ref perm.(0) in
        while !k <> 0 do
          let lo = ref 0 in
          let hi = ref !k in
          while !lo < !hi do
            let t = perm.(!lo) in
            perm.(!lo) <- perm.(!hi);
            perm.(!hi) <- t;
            incr lo;
            decr hi
          done;
          incr flips;
          k := perm.(0)
        done
      end;
      let fl = !flips in
      if fl > !max_flips then max_flips := fl;
      if !is_even then pos_sum := !pos_sum + fl else neg_sum := !neg_sum + fl;
      is_even := not !is_even;
      let cont = ref false in
      while !r < n && not !cont do
        let perm0 = perm1.(0) in
        for i = 0 to !r - 1 do
          perm1.(i) <- perm1.(i + 1)
        done;
        perm1.(!r) <- perm0;
        count.(!r) <- count.(!r) - 1;
        if count.(!r) > 0 then cont := true else incr r
      done;
      if not !cont then running := false
    done;
    let checksum = if !pos_sum >= !neg_sum then !pos_sum - !neg_sum else 0 in
    (!max_flips * 1000000007) + checksum
  end

let entry n = fannkuch n

let usage () =
  prerr_endline "usage: fannkuch N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
