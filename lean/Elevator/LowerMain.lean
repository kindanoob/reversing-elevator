import Elevator.Lower
import Elevator.Count
/- Fewer floors are not enough: the final count. -/
namespace Elevator

theorem gt_of_mul {q c u i : Nat} (h1 : q * c ≤ i) (h2 : i + 1 ≤ c * u) : q + 1 ≤ u := by
  have : c * q < c * u := by rw [Nat.mul_comm c q]; omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem extra_two {s q u t : Nat} (h : s + t + s * q ≤ s + s * u) (ht : s < t) : q + 2 ≤ u := by
  apply Decidable.byContradiction; intro hu
  have : s * u ≤ s * (q + 1) := Nat.mul_le_mul_left s (by omega)
  rw [Nat.mul_add] at this; omega

/-- Folding the building in the middle. -/
theorem fold (f : Nat → Nat) (n h x : Nat) (hn : 2 ≤ n) (hh : h = n / 2) :
    S (fun i => f i + if i = n - 2 - i then x else f (n - 2 - i)) h =
      S f (n - 1) + if n % 2 = 0 then x else 0 := by
  by_cases e : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    have a1 : S (fun i => f i + if i = n - 2 - i then x else f (n - 2 - i)) m =
        S (fun i => f i + f (n - 2 - i)) m := by
      apply S_congr; intro i hi; rw [ite_eq_right (by omega)]
    have a2 := S_split f (m + 1) m
    have a3 := S_rev m (fun i => f (m + 1 + i))
    have a4 : S (fun i => f (m + 1 + (m - 1 - i))) m = S (fun i => f (n - 2 - i)) m := by
      apply S_congr; intro i hi; congr 1; omega
    rw [show m + 1 + m = n - 1 by omega] at a2
    simp only [S] at a2 ⊢
    rw [a1, S_add_fun, ite_eq_left (by omega), ite_eq_left e]; omega
  · have a1 : S (fun i => f i + if i = n - 2 - i then x else f (n - 2 - i)) h =
        S (fun i => f i + f (n - 2 - i)) h := by
      apply S_congr; intro i hi; rw [ite_eq_right (by omega)]
    have a2 := S_split f h h
    have a3 := S_rev h (fun i => f (h + i))
    have a4 : S (fun i => f (h + (h - 1 - i))) h = S (fun i => f (n - 2 - i)) h := by
      apply S_congr; intro i hi; congr 1; omega
    rw [show h + h = n - 1 by omega] at a2
    rw [a1, S_add_fun, ite_eq_right e]; omega

theorem base (c : Nat) : ∀ Q, S (fun q => 4 * (q + 1) * c) Q = 2 * (Q + 1) * (Q * c)
  | 0 => by simp [S]
  | Q + 1 => by
    simp only [S]; rw [base c Q]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    omega

theorem params {n c : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c) :
    let Q := (n - 2) / (2 * c)
    1 ≤ n / 2 - Q * c ∧ n / 2 - Q * c ≤ c ∧ n / 2 = Q * c + (n / 2 - Q * c) := by
  intro Q
  have a1 : 2 * c * Q + (n - 2) % (2 * c) = n - 2 := Nat.div_add_mod _ _
  have a2 := Nat.mod_lt (n - 2) (show 2 * c > 0 by omega)
  have a3 : 2 * c * Q = 2 * (Q * c) := by rw [Nat.mul_assoc, Nat.mul_comm c Q]
  omega

theorem lower {n c k : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c) (h : Possible n c k) : steps n c ≤ k := by
  obtain ⟨p, st, hr, hd⟩ := h
  obtain ⟨U, D, gu, gd, t, hk⟩ := hr.track (by omega)
  unfold steps
  obtain ⟨r1, r2, r3⟩ := params hn hc
  simp only [] at r1 r2 r3 ⊢
  generalize (n - 2) / (2 * c) = Q at *
  generalize n / 2 - Q * c = r at *
  have u1 : ∀ q i, q * c ≤ i → i < Q * c + r → q + 1 ≤ U i := fun q i a b =>
    gt_of_mul a (t.minU hd (m := i + 1) (j := i) (by omega) (by omega))
  have u2 : ∀ q i, q * c ≤ i → i < Q * c + r → q + 1 ≤ U (n - 2 - i) := fun q i a b =>
    gt_of_mul a (t.minU hd (m := i + 1) (j := n - 2 - i) (by omega) (by omega))
  have d1 : ∀ q i, q * c ≤ i → i < Q * c + r → q + 1 ≤ D i := fun q i a b =>
    gt_of_mul a (t.minD hd (m := i + 1) (j := i) (by omega) (by omega))
  have d2 : ∀ q i, q * c ≤ i → i < Q * c + r → q + 1 ≤ D (n - 2 - i) := fun q i a b =>
    gt_of_mul a (t.minD hd (m := i + 1) (j := n - 2 - i) (by omega) (by omega))
  have le : ∀ q, q ≤ Q → q * c ≤ Q * c := fun q h => Nat.mul_le_mul_right c h
  have tight : ∀ q i, q < Q → q * c ≤ i → i < (q + 1) * c →
      (U i + D i) + (if i = n - 2 - i then 2 * (Q + 1) else U (n - 2 - i) + D (n - 2 - i)) =
        4 * (q + 1) →
      U i = q + 1 ∧ D i = q + 1 ∧ U (n - 2 - i) = q + 1 ∧ D (n - 2 - i) = q + 1 ∧
        ∀ j, i ≤ j → U j = D j := by
    intro q i hq a b e
    have l := le (q + 1) hq
    rw [ite_eq_right (by omega)] at e
    have x1 := u1 q i a (by omega); have x2 := u2 q i a (by omega)
    have x3 := d1 q i a (by omega); have x4 := d2 q i a (by omega)
    refine ⟨by omega, by omega, by omega, by omega, fun j hj => ?_⟩
    have b1 := t.balance i; have b2 := t.balance j
    split at b1 <;> split at b2 <;> omega
  have C := count (fun i => (U i + D i) +
    if i = n - 2 - i then 2 * (Q + 1) else U (n - 2 - i) + D (n - 2 - i)) c Q r r1 r2
    (by
      intro q i hq a b
      have x1 := u1 q i a b; have x2 := u2 q i a b
      have x3 := d1 q i a b; have x4 := d2 q i a b
      split <;> omega)
    (by
      intro q i i' hq a b g e1 e2
      have l := le (q + 1) hq
      have T := (tight q i hq a (by omega) e1).2.2.2.2
      have t1 := T i' (by omega); have t2 := T (n - 2 - i') (by omega)
      rw [ite_eq_right (by omega)] at e2 ⊢
      have x1 := u1 q i' (by omega) (by omega); have x2 := u2 q i' (by omega) (by omega)
      omega)
    (by
      intro q s t' hq hs e1 a b g
      have l := le (q + 1) hq
      have l2 : (q + 1) * c = q * c + c := Nat.succ_mul q c
      have T := tight q _ hq (by omega) (by omega) e1
      obtain ⟨T1, T2, T3, T4, T5⟩ := T
      have cm : c * (q + 1) = (q + 1) * c := Nat.mul_comm _ _
      have E : ∀ j, (q + 1) * c + (t' - 1) ≤ j → j ≤ n - 2 - ((q + 1) * c + (t' - 1)) →
          q + 3 ≤ U j := by
        intro j j1 j2
        have := t.extra hd (k := q * c + (c - 1 - s) + 1) (s := s) (j := j) (w := s + t')
          (q := q + 1) hs (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simpa using T1)
          (by rw [← T3]; congr 1; omega) (by simpa using T2) (by rw [← T4]; congr 1; omega)
        exact extra_two this a
      have y1 := E ((q + 1) * c + (t' - 1)) (by omega) (by omega)
      have y2 := E (n - 2 - ((q + 1) * c + (t' - 1))) (by omega) (by omega)
      have y3 := T5 ((q + 1) * c + (t' - 1)) (by omega)
      have y4 := T5 (n - 2 - ((q + 1) * c + (t' - 1))) (by omega)
      constructor
      · split <;> omega
      · intro h5
        have l3 := le (q + 1 + 1) h5
        have l4 : (q + 1 + 1) * c = (q + 1) * c + c := Nat.succ_mul (q + 1) c
        rw [ite_eq_right (by omega)]; omega)
  rw [fold (fun j => U j + D j) n _ _ hn r3.symm, ← hk, base] at C
  have X : 2 * (Q + 1) * (n - 1 - Q * c) + (if n % 2 = 0 then 2 * (Q + 1) else 0) =
      2 * (Q + 1) * (Q * c) + 4 * (Q + 1) * r := by
    have e1 : 4 * (Q + 1) * r = 2 * (Q + 1) * (2 * r) := by
      rw [show 4 * (Q + 1) = 2 * (Q + 1) * 2 by omega, Nat.mul_assoc]
    rw [e1, ← Nat.mul_add]
    split
    · rw [← Nat.mul_succ]; congr 1; omega
    · rw [Nat.add_zero]; congr 1; omega
  omega

end Elevator
