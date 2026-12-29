/-
The reversing elevator: definitions.

Floors and people are numbered 0, 1, ..., n - 1.  Person i waits on floor i and wants to go
to floor n - 1 - i.  The elevator starts on floor 0 and holds at most c people.  Nobody leaves
the elevator before reaching their own destination.  The cost of a trip is the number of floors
travelled.
-/
namespace Elevator

/-- How many of the people 0, ..., n - 1 are in the elevator.
The status `st i` of person i is 0 (waiting), 1 (in the elevator) or 2 (delivered). -/
def riders : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, st => riders n st + if st n = 1 then 1 else 0

/-- Change the status of person `i` to `v`. -/
def set (st : Nat → Nat) (i v : Nat) : Nat → Nat := fun x => if x = i then v else st x

/-- `Reach n c k p st`: after travelling `k` floors the elevator can be on floor `p`
with the people in status `st`. -/
inductive Reach (n c : Nat) : Nat → Nat → (Nat → Nat) → Prop
  | start : Reach n c 0 0 (fun _ => 0)
  | up {k p st} : Reach n c k p st → p + 1 < n → Reach n c (k + 1) (p + 1) st
  | down {k p st} : Reach n c k (p + 1) st → Reach n c (k + 1) p st
  | enter {k p st} : Reach n c k p st → st p = 0 → riders n st < c →
      Reach n c k p (set st p 1)
  | leave {k p st i} : Reach n c k p st → i < n → st i = 1 → p = n - 1 - i →
      Reach n c k p (set st i 2)

/-- Everybody has been delivered.  For odd n the middle person is already at home and is not
checked.  The rules of `Reach` let this person enter, but this never makes a trip shorter. -/
def Done (n : Nat) (st : Nat → Nat) : Prop := ∀ i, i < n → 2 * i + 1 ≠ n → st i = 2

/-- The job can be done by travelling exactly `k` floors. -/
def Possible (n c k : Nat) : Prop := ∃ p st, Reach n c k p st ∧ Done n st

/-- The formula. -/
def steps (n c : Nat) : Nat :=
  let q := (n - 2) / (2 * c)
  let r := n / 2 - q * c
  2 * (q + 1) * (n - 1 - q * c) + if q = 0 then 0 else (q - 1) * c + min c (2 * r)

end Elevator
