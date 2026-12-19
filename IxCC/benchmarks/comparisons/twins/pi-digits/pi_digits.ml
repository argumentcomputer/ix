(* IxCC benchmark twin, OCaml + Zarith: fixture `pi-digits` (rung K5).

   Ports IxCC/benchmarks/fixtures/pi-digits/PiDigits.lean: `spigotLoop`,
   `piDigits`, `entry` and `main`: the unbounded Lambert/Gibbons
   (CLBG) spigot as the same fuelled tail-recursive loop over the state
   (num, den, sign-magnitude acc, k, emitted, last9, h), with the same
   next-term, ready check, digit extraction (two divisions by den) and
   digit elimination; the result is last9 * (10^9 + 7) + h.

   Numeric domain: every Lean Nat is a Zarith Z.t (small values are
   unboxed ints in Zarith as in Lean, large ones GMP integers), including
   fuel, k, emitted, last9 and h; `accNeg` is a bool. Every Nat
   subtraction is guarded by a comparison in Lean (add >= accMag,
   accMag1 >= sub), so Z.sub never goes negative. Test n = 100
   (342117069768319453), bench n = 5000 (413260475153169886).

   Deviations: none. Lean's locals `add` and `sub` are [add_term] and
   [sub_term] here (Z defines add and sub).

   Build: ocamlfind ocamlopt -O3 -package zarith -linkpkg pi_digits.ml -o pi_digits *)

let modulus = Z.of_int 1000000007

let rec spigot_loop target fuel num den acc_neg acc_mag k emitted last9 h =
  if Z.equal fuel Z.zero then
    if Z.equal emitted target then Z.((last9 * modulus) + h) else Z.zero
  else if Z.geq emitted target then Z.((last9 * modulus) + h)
  else
    (* next_term(k + 1) *)
    let k' = Z.succ k in
    let k2 = Z.((~$2 * k') + one) in
    let add_term = Z.(~$2 * num) in
    let acc_neg1, acc_mag1 =
      if not acc_neg then (false, Z.((acc_mag + add_term) * k2))
      else if Z.geq add_term acc_mag then (false, Z.((add_term - acc_mag) * k2))
      else (true, Z.((acc_mag - add_term) * k2))
    in
    let den1 = Z.(den * k2) in
    let num1 = Z.(num * k') in
    (* check ready: acc >= num (requires acc >= 0) *)
    if acc_neg1 || Z.gt num1 acc_mag1 then
      spigot_loop target (Z.pred fuel) num1 den1 acc_neg1 acc_mag1 k' emitted last9 h
    else
      let d3 = Z.(((~$3 * num1) + acc_mag1) / den1) in
      let d4 = Z.(((~$4 * num1) + acc_mag1) / den1) in
      if not (Z.equal d3 d4) then
        spigot_loop target (Z.pred fuel) num1 den1 acc_neg1 acc_mag1 k' emitted last9 h
      else
        (* emit digit d3 and eliminate_digit(d3) *)
        let last9' = Z.(((last9 * ~$10) + d3) mod ~$1000000000) in
        let h' = Z.(((h * ~$31) + d3) mod modulus) in
        let sub_term = Z.(den1 * d3) in
        let acc_neg2, acc_mag2 =
          if Z.geq acc_mag1 sub_term then (false, Z.((acc_mag1 - sub_term) * ~$10))
          else (true, Z.((sub_term - acc_mag1) * ~$10))
        in
        let num2 = Z.(num1 * ~$10) in
        spigot_loop target (Z.pred fuel) num2 den1 acc_neg2 acc_mag2 k' (Z.succ emitted)
          last9' h'

let pi_digits n =
  spigot_loop n Z.((~$16 * n) + ~$256) Z.one Z.one false Z.zero Z.zero Z.zero Z.zero
    Z.zero

let entry n = pi_digits n

let usage () =
  prerr_endline "usage: pi-digits N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then Z.of_string s
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> print_endline (Z.to_string (entry (nat_arg n)))
  | _ -> usage ()
