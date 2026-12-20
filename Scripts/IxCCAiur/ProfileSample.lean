import Init

namespace Training

theorem addCommute (m n : Nat) : m + n = n + m := Nat.add_comm m n
theorem multiplyCommute (m n : Nat) : m * n = n * m := Nat.mul_comm m n
theorem gcdSelf (n : Nat) : Nat.gcd n n = n := Nat.gcd_self n
theorem appendAssoc (xs ys zs : List α) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) :=
  List.append_assoc xs ys zs
theorem reverseTwice (xs : List α) : xs.reverse.reverse = xs := List.reverse_reverse xs
theorem mapTwice (xs : List α) (f : α → β) (g : β → γ) :
    (xs.map f).map g = xs.map (g ∘ f) := List.map_map ..
theorem arrayPush (xs : Array α) (x : α) : (xs.push x).size = xs.size + 1 :=
  Array.size_push ..
def compareNum (n : Nat) : Bool := Nat.ble (n % 257) 31
def sum (xs : List Nat) : Nat := xs.foldl (· + ·) 0
def tags (key : Option Bool) : String :=
  match key with
  | none => "∅"
  | some true => "checked ✔"
  | some false => "unknown"
def rotate (p : Nat × Bool) : Bool × Nat := (p.2, p.1)
theorem rotateFst (p : Nat × Bool) : (rotate p).1 = p.2 := rfl
def big : Nat := 18446744073709551617
def optional (x : Nat := 7) : Nat := x + 2

end Training
