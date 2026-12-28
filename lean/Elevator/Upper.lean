import Elevator.Pass
/- A schedule that reaches the formula. -/
namespace Elevator

/-- The outer `p` people on both sides are at home, the others still wait. -/
def outer (n p i : Nat) : Nat := if i < p ∨ (n - p ≤ i ∧ i < n) then 2 else 0

theorem Reach.climb {n c k p st} (h : Reach n c k p st) : ∀ d, p + d < n → Reach n c (k + d) (p + d) st
  | 0, _ => h
  | d + 1, hd => (Reach.climb h d (by omega)).up hd

/-- Take the next `a` people up, then the next `a` people down. -/
theorem Reach.round {n c k p a} (h : Reach n c k p (outer n p)) (ha : 1 ≤ a) (hac : a ≤ c)
    (hp : p + a ≤ n / 2) : Reach n c (k + 2 * (n - 1 - 2 * p)) p (outer n (p + a)) := by
  have h1 := h.passUp (fun i => decide (p ≤ i ∧ i < p + a)) (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, ?_⟩
        rw [ite_eq_right (by omega)]; unfold outer; rw [ite_eq_right (by omega)])
    (by refine Nat.le_trans (riders_le (u := p) (a := a) (v := 0) (d := 0) ?_) (by omega)
        intro i hi; simp only [decide_eq_true_eq, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p) (by omega)
  have h2 := h1.passDown (fun i => decide (n - p - a ≤ i ∧ i < n - p)) (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, by omega, ?_⟩
        simp only [upS, outer, decide_eq_true_eq]; repeat' split
        all_goals omega)
    (by refine Nat.le_trans (riders_le (u := n - p - a) (a := a) (v := 0) (d := 0) ?_) (by omega)
        intro i hi; simp only [decide_eq_true_eq, upS, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p) (by omega)
  have e : ∀ i, i < n → dnS n (fun i => decide (n - p - a ≤ i ∧ i < n - p))
      (upS n (fun i => decide (p ≤ i ∧ i < p + a)) (outer n p) (p + (n - 1 - 2 * p)))
      (p + (n - 1 - 2 * p) - (n - 1 - 2 * p)) i = outer n (p + a) i := by
    intro i hi
    simp only [upS, dnS, outer, decide_eq_true_eq]; repeat' split
    all_goals omega
  have e' : dnS n (fun i => decide (n - p - a ≤ i ∧ i < n - p))
      (upS n (fun i => decide (p ≤ i ∧ i < p + a)) (outer n p) (p + (n - 1 - 2 * p)))
      (p + (n - 1 - 2 * p) - (n - 1 - 2 * p)) = outer n (p + a) := by
    funext i
    by_cases hi : i < n
    · exact e i hi
    · simp only [upS, dnS, outer, decide_eq_true_eq]; repeat' split
      all_goals omega
  rw [e'] at h2
  rw [show k + 2 * (n - 1 - 2 * p) = k + (n - 1 - 2 * p) + (n - 1 - 2 * p) by omega]
  rw [show p + (n - 1 - 2 * p) - (n - 1 - 2 * p) = p by omega] at h2
  exact h2

/-- The last `c + r` people of each kind, when `2 * r < c`: four rides. -/
theorem Reach.four {n c k p r} (h : Reach n c k p (outer n p)) (hr : 1 ≤ r) (hrc : 2 * r < c)
    (hp : n / 2 = p + c + r) : Possible n c (k + 4 * (n - 1 - 2 * p - c) + 2 * r) := by
  have h1 := h.passUp (fun i => decide ((p ≤ i ∧ i < p + c - r) ∨ (p + c ≤ i ∧ i < p + c + r)))
    (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, ?_⟩
        rw [ite_eq_right (by omega)]; unfold outer; rw [ite_eq_right (by omega)])
    (by refine Nat.le_trans (riders_le (u := p) (a := c - r) (v := p + c) (d := r) ?_) (by omega)
        intro i hi; simp only [decide_eq_true_eq, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p - c) (by omega)
  have h2 := h1.passDown (fun i => decide (n - p - c - r ≤ i ∧ i < n - p - c)) (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, by omega, ?_⟩
        simp only [upS, outer, decide_eq_true_eq]; repeat' split
        all_goals omega)
    (by refine Nat.le_trans (riders_le (u := p) (a := c - r) (v := n - p - c - r) (d := r) ?_)
          (by omega)
        intro i hi; simp only [decide_eq_true_eq, upS, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p - 2 * c + r) (by omega)
  have h3 := h2.passUp (fun i => decide (p ≤ i ∧ i < p + c)) (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, ?_⟩
        simp only [upS, dnS, outer, decide_eq_true_eq]; repeat' split
        all_goals omega)
    (by refine Nat.le_trans (riders_le (u := p) (a := c) (v := 0) (d := 0) ?_) (by omega)
        intro i hi; simp only [decide_eq_true_eq, upS, dnS, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p - c + r) (by omega)
  have h4 := h3.passDown (fun i => decide (n - p - c ≤ i ∧ i < n - p)) (by omega)
    (by intro i hi; simp only [decide_eq_true_eq] at hi
        refine ⟨by omega, by omega, by omega, ?_⟩
        simp only [upS, dnS, outer, decide_eq_true_eq]; repeat' split
        all_goals omega)
    (by refine Nat.le_trans (riders_le (u := n - p - c) (a := c) (v := 0) (d := 0) ?_) (by omega)
        intro i hi; simp only [decide_eq_true_eq, upS, dnS, outer]; repeat' split
        all_goals omega)
    (n - 1 - 2 * p) (by omega)
  rw [show k + 4 * (n - 1 - 2 * p - c) + 2 * r = k + (n - 1 - 2 * p - c) +
      (n - 1 - 2 * p - 2 * c + r) + (n - 1 - 2 * p - c + r) + (n - 1 - 2 * p) by omega]
  refine ⟨_, _, h4, ?_⟩
  intro i hi hm
  simp only [upS, dnS, outer, decide_eq_true_eq]; repeat' split
  all_goals omega

theorem plan {n c : Nat} (hc : 1 ≤ c) : ∀ Q k p r, Reach n c k p (outer n p) → 1 ≤ r → r ≤ c →
    n / 2 = p + Q * c + r → Possible n c (k + (2 * (Q + 1) * (n - 1 - 2 * p - Q * c) +
      if Q = 0 then 0 else (Q - 1) * c + min c (2 * r))) := by
  intro Q
  induction Q with
  | zero =>
    intro k p r h r1 r2 hp
    have h1 := h.round r1 r2 (by omega)
    refine ⟨_, _, by simpa using h1, ?_⟩
    intro i hi hm; unfold outer; rw [ite_eq_left (by omega)]
  | succ Q ih =>
    intro k p r h r1 r2 hp
    have e0 : (Q + 1) * c = Q * c + c := Nat.succ_mul Q c
    by_cases g : Q = 0 ∧ 2 * r < c
    · obtain ⟨rfl, g⟩ := g
      have := h.four r1 g (by omega)
      have e : k + (2 * (0 + 1 + 1) * (n - 1 - 2 * p - (0 + 1) * c) +
        if 0 + 1 = 0 then 0 else (0 + 1 - 1) * c + min c (2 * r)) =
          k + 4 * (n - 1 - 2 * p - c) + 2 * r := by simp; omega
      rw [e]; exact this
    · have h1 := (h.round hc (Nat.le_refl c) (by omega)).climb c (by omega)
      have h2 := ih _ (p + c) r h1 r1 r2 (by omega)
      have e : k + (2 * (Q + 1 + 1) * (n - 1 - 2 * p - (Q + 1) * c) +
          if Q + 1 = 0 then 0 else (Q + 1 - 1) * c + min c (2 * r)) =
          k + 2 * (n - 1 - 2 * p) + c + (2 * (Q + 1) * (n - 1 - 2 * (p + c) - Q * c) +
          if Q = 0 then 0 else (Q - 1) * c + min c (2 * r)) := by
        obtain ⟨Y, hY⟩ : ∃ Y, n - 1 - 2 * p = Y + Q * c + 2 * c := ⟨n - 1 - 2 * p - Q * c - 2 * c, by omega⟩
        rw [show n - 1 - 2 * p - (Q + 1) * c = Y + c by omega,
          show n - 1 - 2 * (p + c) - Q * c = Y by omega, hY]
        have m1 : 2 * (Q + 1 + 1) * (Y + c) = 2 * (Q + 1) * Y + 2 * Y + 2 * (Q * c) + 4 * c := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
        rw [m1]
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        cases Q with
        | zero => simp at g ⊢; omega
        | succ Q =>
          have : (Q + 1) * c = Q * c + c := Nat.succ_mul Q c
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; omega
      rw [e]; exact h2

end Elevator
