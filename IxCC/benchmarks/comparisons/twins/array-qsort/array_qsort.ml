(* IxCC benchmark twin, OCaml: fixture `array-qsort` (rung K4).

   Ports IxCC/benchmarks/fixtures/array-qsort/ArrayQsort.lean: `mkArray`,
   `scanRight`, `scanLeft`, `hoareLoop`, `partition`, `qsortAux`, `qsort`,
   `isSorted`, `checksum`, `entry` and `main`: the same in-place quicksort
   (median-of-three, Hoare partition) with the same fuel arguments and the
   same recursion (tail-recursive scans and `hoareLoop`; `qsortAux`
   recursive on the left part and a tail call on the right), over the same
   32-bit LCG input.

   Data: Lean's uniquely referenced `Array UInt32` is updated in place, so
   the twin mutates one [int array] in place. Lean threads the array
   through every call and returns it (with the split index, as a pair, from
   `hoareLoop` and `partition`); here the functions return only the index
   (or unit), which is how in-place mutation is written in OCaml.
   `swapIfInBounds` is a bounds-checked swap; every index is in bounds.

   Numeric domain: UInt32 elements are OCaml ints kept below 2^32 by masking
   the LCG step (s * 1664525 < 2^53 is exact); indices, the checksum
   (h * 31 + x < 2^36) and the result n * (10^9 + 7) + checksum are ints.
   Every Nat subtraction (hi - i, j - lo, j - 1, j' - 1, hi - lo,
   size - 1) is non-negative on the paths that evaluate it, so plain
   subtraction equals Lean's truncating one. Test n = 1000
   (1000413603308), bench n = 10^6 (1000000959485408).

   Deviations: none beyond the array threading noted above.

   Build: ocamlfind ocamlopt -O3 array_qsort.ml -o array_qsort *)

let mask32 = 0xFFFF_FFFF

let mk_array n =
  let arr = Array.make n 0 in
  let s = ref 123456789 in
  for i = 0 to n - 1 do
    s := ((!s * 1664525) + 1013904223) land mask32;
    arr.(i) <- !s
  done;
  arr

let rec scan_right (arr : int array) (pivot : int) fuel i =
  if fuel = 0 then i
  else if arr.(i) < pivot then scan_right arr pivot (fuel - 1) (i + 1)
  else i

let rec scan_left (arr : int array) (pivot : int) fuel j =
  if fuel = 0 then j
  else if arr.(j) > pivot then scan_left arr pivot (fuel - 1) (j - 1)
  else j

let[@inline] swap (arr : int array) i j =
  let t = arr.(i) in
  arr.(i) <- arr.(j);
  arr.(j) <- t

let rec hoare_loop lo hi pivot fuel arr i j =
  if fuel = 0 then j
  else if i > j then j
  else
    let i' = scan_right arr pivot (hi - i) i in
    let j' = scan_left arr pivot (j - lo) j in
    if i' >= j' then j'
    else begin
      swap arr i' j';
      hoare_loop lo hi pivot (fuel - 1) arr (i' + 1) (j' - 1)
    end

let partition (arr : int array) lo hi =
  let mid = lo + ((hi - lo) / 2) in
  if arr.(mid) < arr.(lo) then swap arr lo mid;
  if arr.(hi) < arr.(lo) then swap arr lo hi;
  if arr.(hi) < arr.(mid) then swap arr mid hi;
  let pivot = arr.(mid) in
  hoare_loop lo hi pivot (hi - lo + 1) arr lo hi

let rec qsort_aux fuel arr lo hi =
  if fuel = 0 then ()
  else if lo >= hi then ()
  else begin
    let p = partition arr lo hi in
    qsort_aux (fuel - 1) arr lo p;
    qsort_aux (fuel - 1) arr (p + 1) hi
  end

let qsort arr =
  let n = Array.length arr in
  if n <= 1 then () else qsort_aux n arr 0 (n - 1)

let is_sorted (arr : int array) =
  let n = Array.length arr in
  if n <= 1 then true
  else
    let rec loop i =
      if i >= n - 1 then true else if arr.(i) > arr.(i + 1) then false else loop (i + 1)
    in
    loop 0

let checksum (arr : int array) =
  let h = ref 0 in
  for i = 0 to Array.length arr - 1 do
    h := ((!h * 31) + arr.(i)) mod 1000000007
  done;
  !h

let entry n =
  let arr = mk_array n in
  qsort arr;
  if is_sorted arr then (Array.length arr * 1000000007) + checksum arr else 0

let usage () =
  prerr_endline "usage: array-qsort N";
  exit 1

let nat_arg s =
  if s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s then
    match int_of_string_opt s with Some n -> n | None -> usage ()
  else usage ()

let () =
  match Sys.argv with
  | [| _; n |] -> Printf.printf "%d\n" (entry (nat_arg n))
  | _ -> usage ()
