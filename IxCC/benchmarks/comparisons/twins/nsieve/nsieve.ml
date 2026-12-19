(* IxCC benchmark twin, OCaml: fixture `nsieve` (rung K4).

   Ports IxCC/benchmarks/fixtures/nsieve/Nsieve.lean (CLBG Sieve of
   Eratosthenes over a byte flag array).

   Data: Lean `Array UInt8` is OCaml `Bytes.t` (1 byte per flag).
   Numeric domain: OCaml int (63-bit signed); test n = 4 (14690837130495),
   bench n = 10 (679817250012093).

   Build: ocamlfind ocamlopt -O3 nsieve.ml -o nsieve *)

let nsieve m =
  if m <= 2 then 0
  else begin
    let flags = Bytes.make m '\001' in
    let count = ref 0 in
    for i = 2 to m - 1 do
      if Bytes.get flags i <> '\000' then begin
        incr count;
        let j = ref (i + i) in
        while !j < m do
          Bytes.set flags !j '\000';
          j := !j + i
        done
      end
    done;
    !count
  end

let entry n =
  let n0 = if n < 2 then 2 else n in
  let c0 = nsieve (10000 lsl n0) in
  let c1 = nsieve (10000 lsl (n0 - 1)) in
  let c2 = nsieve (10000 lsl (n0 - 2)) in
  (c0 * 1000000007) + (c1 * 1000003) + c2

let usage () =
  prerr_endline "usage: nsieve N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
