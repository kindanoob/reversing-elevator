import Elevator.Sums
/- The bookkeeping: adding up the crossings zone by zone (pure arithmetic). -/
namespace Elevator

/-- One zone of `c` ranks, each worth at least `A`.  Either the zone has `c` extra crossings, or
there is a cheapest place `s` steps from its inner end, with `2 * s < c`, and `2 * s` extra. -/
theorem zone (f : Nat → Nat) (A c : Nat) (h1 : ∀ i, i < c → A ≤ f i)
    (h2 : ∀ i i', i < i' → i' < c → f i = A → f i' ≠ A → A + 2 ≤ f i') :
    A * c + c ≤ S f c ∨ ∃ s, 2 * s < c ∧ f (c - 1 - s) = A ∧ A * c + 2 * s ≤ S f c := by
  have L : ∀ m, m ≤ c → (∀ s, s < m → f (c - 1 - s) ≠ A) ∨
      ∃ s, s < m ∧ f (c - 1 - s) = A ∧ ∀ s', s' < s → f (c - 1 - s') ≠ A := by
    intro m
    induction m with
    | zero => intro _; exact .inl (by omega)
    | succ m ih =>
      intro hm
      rcases ih (by omega) with h | ⟨s, a, b, d⟩
      · by_cases e : f (c - 1 - m) = A
        · exact .inr ⟨m, by omega, e, h⟩
        · refine .inl fun s hs => ?_
          by_cases e' : s = m
          · subst e'; exact e
          · exact h s (by omega)
      · exact .inr ⟨s, by omega, b, d⟩
  rcases L c (Nat.le_refl _) with h | ⟨s, a, b, d⟩
  · left
    have := S_ge f A 1 0 c (by omega) (fun i _ hi => by
      have := h (c - 1 - i) (by omega)
      rw [show c - 1 - (c - 1 - i) = i by omega] at this
      have := h1 i (by omega); omega)
    rw [Nat.zero_add] at this; omega
  · have := S_ge f A 2 (c - s) s (fun i hi => h1 i (by omega)) (fun i hi hi' => by
      have h3 := d (c - 1 - i) (by omega)
      rw [show c - 1 - (c - 1 - i) = i by omega] at h3
      exact h2 _ i (by omega) (by omega) b h3)
    rw [show c - s + s = c by omega] at this
    by_cases g : 2 * s < c
    · exact .inr ⟨s, g, b, this⟩
    · left; omega

theorem count (V : Nat → Nat) (c Q r : Nat) (hr : 1 ≤ r) (hrc : r ≤ c)
    (h1 : ∀ q i, q ≤ Q → q * c ≤ i → i < Q * c + r → 4 * (q + 1) ≤ V i)
    (h2 : ∀ q i i', q < Q → q * c ≤ i → i < i' → i' < (q + 1) * c → V i = 4 * (q + 1) →
      V i' ≠ 4 * (q + 1) → 4 * (q + 1) + 2 ≤ V i')
    (h3 : ∀ q s t, q < Q → 2 * s < c → V (q * c + (c - 1 - s)) = 4 * (q + 1) → s < t → t ≤ c →
      (q + 1) * c + t ≤ Q * c + r → 4 * (q + 2) + 2 ≤ V ((q + 1) * c + (t - 1)) ∧
        (q + 1 < Q → 4 * (q + 2) + 4 ≤ V ((q + 1) * c + (t - 1)))) :
    S (fun q => 4 * (q + 1) * c) Q + 4 * (Q + 1) * r +
      (if Q = 0 then 0 else (Q - 1) * c + min c (2 * r)) ≤ S V (Q * c + r) := by
  have step : ∀ q, q < Q → (q + 1) * c = q * c + c := fun q _ => Nat.succ_mul q c
  have le : ∀ q, q ≤ Q → q * c ≤ Q * c := fun q h => Nat.mul_le_mul_right c h
  have Z : ∀ q, q < Q → 4 * (q + 1) * c + c ≤ S (fun i => V (q * c + i)) c ∨
      ∃ s, 2 * s < c ∧ V (q * c + (c - 1 - s)) = 4 * (q + 1) ∧
        4 * (q + 1) * c + 2 * s ≤ S (fun i => V (q * c + i)) c := by
    intro q hq
    have a1 := step q hq
    have a2 := le (q + 1) hq
    exact zone _ _ _ (fun i hi => h1 q _ (by omega) (by omega) (by omega))
      (fun i i' g1 g2 g3 g4 => h2 q _ _ hq (by omega) (by omega) (by omega) g3 g4)
  -- after zone q
  have P : ∀ q, q < Q →
      S (fun q => 4 * (q + 1) * c) (q + 1) + (q + 1) * c ≤ S V ((q + 1) * c) ∨
      ∃ s, 2 * s < c ∧ V (q * c + (c - 1 - s)) = 4 * (q + 1) ∧
        S (fun q => 4 * (q + 1) * c) (q + 1) + q * c + 2 * s ≤ S V ((q + 1) * c) := by
    intro q
    induction q with
    | zero =>
      intro hq
      rcases Z 0 hq with h | ⟨s, a, b, d⟩
      · left; simp [S] at h ⊢; omega
      · right; refine ⟨s, a, b, ?_⟩; simp [S] at d ⊢; omega
    | succ q ih =>
      intro hq
      have a1 := step q (by omega)
      have a2 := step (q + 1) hq
      have a3 := le (q + 1 + 1) hq
      have e := S_split V ((q + 1) * c) c
      rw [← a2] at e
      have e2 : S (fun q => 4 * (q + 1) * c) (q + 1 + 1) =
        S (fun q => 4 * (q + 1) * c) (q + 1) + 4 * (q + 1 + 1) * c := rfl
      rcases ih (by omega) with h | ⟨s, a, b, d⟩
      · rcases Z (q + 1) hq with g | ⟨s', a', b', d'⟩
        · left; omega
        · right; exact ⟨s', a', b', by omega⟩
      · left
        have := S_ge (fun i => V ((q + 1) * c + i)) (4 * (q + 2)) 4 s (c - s)
          (fun i hi => h1 (q + 1) _ (by omega) (by omega) (by omega))
          (fun i hi hi' => (h3 q s (i + 1) (by omega) a b (by omega) (by omega) (by omega)).2 hq)
        rw [show s + (c - s) = c by omega] at this
        have e3 : 4 * (q + 1 + 1) * c = 4 * (q + 2) * c := rfl
        omega
  have R : 4 * (Q + 1) * r ≤ S (fun i => V (Q * c + i)) r := by
    have := S_ge (fun i => V (Q * c + i)) (4 * (Q + 1)) 0 r 0
      (fun i hi => h1 Q _ (by omega) (by omega) (by omega)) (by omega)
    simpa using this
  rw [S_split]
  cases Q with
  | zero => simp [S] at R ⊢; omega
  | succ q =>
    have a1 := step q (by omega)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rcases P q (by omega) with h | ⟨s, a, b, d⟩
    · omega
    · by_cases g : r ≤ s
      · omega
      · have := S_ge (fun i => V ((q + 1) * c + i)) (4 * (q + 1 + 1)) 2 s (r - s)
          (fun i hi => h1 (q + 1) _ (by omega) (by omega) (by omega))
          (fun i hi hi' => (h3 q s (i + 1) (by omega) a b (by omega) (by omega) (by omega)).1)
        rw [show s + (r - s) = r by omega] at this
        omega

end Elevator
