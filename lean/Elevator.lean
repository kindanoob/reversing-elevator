import Elevator.LowerMain
import Elevator.Upper
/-
The reversing elevator.

For at least 2 floors and any capacity c ≥ 1, `steps n c` is the smallest number of floors the
elevator has to travel.  All definitions are in `Elevator/Defs.lean`.
-/
namespace Elevator

theorem elevator (n c : Nat) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    Possible n c (steps n c) ∧ ∀ k, Possible n c k → steps n c ≤ k := by
  refine ⟨?_, fun k h => lower hn hc h⟩
  have hp := params hn hc
  have h0 : Reach n c 0 0 (outer n 0) := by
    have : outer n 0 = fun _ => 0 := by
      funext i; unfold outer; rw [ite_eq_right (by omega)]
    rw [this]; exact .start
  have := plan hc ((n - 2) / (2 * c)) 0 0 (n / 2 - (n - 2) / (2 * c) * c) h0 hp.1 hp.2.1
    (by have := hp.2.2; omega)
  simpa [steps] using this

/-- The recursion of the OEIS entries, for every capacity.  The condition says that the
`n - 2 * c` people left after one full round trip are at least about half a load each way. -/
theorem recursion (n c : Nat) (hc : 1 ≤ c) (hn : 2 * c + 2 ≤ n) (h : c ≤ 2 * (n / 2 - c)) :
    steps n c = 2 * n - 2 + c + steps (n - 2 * c) c := by
  have e : (n - 2) / (2 * c) = (n - 2 * c - 2) / (2 * c) + 1 := by
    rw [show n - 2 = n - 2 * c - 2 + 2 * c by omega, Nat.add_div_right _ (by omega)]
  have hp := (params (n := n - 2 * c) (c := c) (by omega) hc).2.2
  have h1 := (params (n := n - 2 * c) (c := c) (by omega) hc).1
  unfold steps
  simp only [] at hp h1 ⊢
  rw [e]
  generalize (n - 2 * c - 2) / (2 * c) = q at *
  have e0 : (q + 1) * c = q * c + c := Nat.succ_mul q c
  rw [show n / 2 - (q + 1) * c = (n - 2 * c) / 2 - q * c by omega]
  generalize hr : (n - 2 * c) / 2 - q * c = r at *
  obtain ⟨Y, hY⟩ : ∃ Y, n = Y + q * c + 2 * c + 1 := ⟨n - q * c - 2 * c - 1, by omega⟩
  rw [show n - 1 - (q + 1) * c = Y + c by omega, show n - 2 * c - 1 - q * c = Y by omega]
  have m1 : 2 * (q + 1 + 1) * (Y + c) = 2 * (q + 1) * Y + 2 * Y + 2 * (q * c) + 4 * c := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  rw [m1]
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  cases q with
  | zero => simp at *; omega
  | succ q =>
    have : (q + 1) * c = q * c + c := Nat.succ_mul q c
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; omega

/-- `k` is the smallest number of floors the elevator has to travel. -/
def IsMin (n c k : Nat) : Prop := Possible n c k ∧ ∀ j, Possible n c j → k ≤ j

/-- The smallest number is the formula, and nothing else. -/
theorem isMin_iff (n c k : Nat) (hn : 2 ≤ n) (hc : 1 ≤ c) : IsMin n c k ↔ k = steps n c := by
  have h := elevator n c hn hc
  constructor
  · intro g; exact Nat.le_antisymm (g.2 _ h.1) (h.2 _ g.1)
  · rintro rfl; exact h

/-- The recursion for the formula, for capacities up to 4 and all n > 2c + 3.
For capacity 2 `recursion` also covers n = 6 and n = 7. -/
theorem hasler (n c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 4) (hn : 2 * c + 3 < n) :
    steps n c = 2 * n - 2 + c + steps (n - 2 * c) c :=
  recursion n c hc (by omega) (by omega)

/-- Hasler's conjecture in A162762 (c = 2, n ≥ 6), A162763 (c = 3, n ≥ 10) and A162764
(c = 4, n ≥ 12), for the true smallest numbers: if `a` belongs to `n` floors and `b` to
`n - 2c` floors, then a = 2n - 2 + c + b. -/
theorem hasler_true (n c a b : Nat) (h : c = 2 ∧ 6 ≤ n ∨ c = 3 ∧ 10 ≤ n ∨ c = 4 ∧ 12 ≤ n)
    (ha : IsMin n c a) (hb : IsMin (n - 2 * c) c b) : a = 2 * n - 2 + c + b := by
  rw [isMin_iff _ _ _ (by omega) (by omega)] at ha hb
  rw [ha, hb]; exact recursion n c (by omega) (by omega) (by omega)

/-- For every capacity c ≥ 5 the same recursion fails at n = 2c + 4: the true smallest number
is 4c + 16, and the recursion would give 5c + 12, which is larger. -/
theorem recursion_fails (c a b : Nat) (hc : 5 ≤ c)
    (ha : IsMin (2 * c + 4) c a) (hb : IsMin (2 * c + 4 - 2 * c) c b) :
    a = 4 * c + 16 ∧ 2 * (2 * c + 4) - 2 + c + b = 5 * c + 12 ∧
      a < 2 * (2 * c + 4) - 2 + c + b := by
  rw [isMin_iff _ _ _ (by omega) (by omega)] at ha hb
  have e1 : (2 * c + 4 - 2) / (2 * c) = 1 := by
    rw [show 2 * c + 4 - 2 = 2 + 2 * c by omega, Nat.add_div_right _ (by omega),
      Nat.div_eq_of_lt (by omega)]
  have e2 : (2 * c + 4 - 2 * c - 2) / (2 * c) = 0 := Nat.div_eq_of_lt (by omega)
  have h1 : steps (2 * c + 4) c = 4 * c + 16 := by
    unfold steps; simp only [e1]; simp; omega
  have h2 : steps (2 * c + 4 - 2 * c) c = 6 := by
    unfold steps; simp only [e2]; simp
  omega

/-- The smallest example: with 14 floors and 5 places the recursion would give 37,
but 36 floors are enough. -/
example : steps 14 5 = 36 ∧ 2 * 14 - 2 + 5 + steps (14 - 2 * 5) 5 = 37 := by decide

/-- The values printed in the OEIS, from n = 2 on. -/
example : (List.range 16).map (fun i => steps (i + 2) 2) =
    [2, 4, 6, 8, 14, 18, 22, 26, 34, 40, 46, 52, 62, 70, 78, 86] := by decide
example : (List.range 15).map (fun i => steps (i + 2) 3) =
    [2, 4, 6, 8, 10, 12, 18, 22, 27, 31, 35, 39, 47, 53, 60] := by decide
example : (List.range 14).map (fun i => steps (i + 2) 4) =
    [2, 4, 6, 8, 10, 12, 14, 16, 22, 26, 32, 36, 40, 44] := by decide

end Elevator

#print axioms Elevator.elevator
#print axioms Elevator.hasler_true
#print axioms Elevator.recursion_fails
