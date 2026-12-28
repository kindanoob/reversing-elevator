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

/-- Hasler's conjecture in A162762, A162763 and A162764: for capacities 2, 3 and 4 the
recursion holds for all n > 2c + 3. -/
theorem hasler (n c : Nat) (hc : 1 ≤ c) (hc' : c ≤ 4) (hn : 2 * c + 3 < n) :
    steps n c = 2 * n - 2 + c + steps (n - 2 * c) c :=
  recursion n c hc (by omega) (by omega)

/-- From capacity 5 on the recursion can fail: with 14 floors and 5 places it would give 37,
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
#print axioms Elevator.hasler
