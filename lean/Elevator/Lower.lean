import Elevator.Sums
/- Fewer floors are not enough: counting how often each edge between two floors is crossed. -/
namespace Elevator

/-- Reachable states with counters.  Edge `j` lies between the floors `j` and `j + 1`.
`U j`, `D j`: how often it was crossed upwards, downwards.
`gu j i`, `gd j i`: how often with person `i` in the elevator. -/
inductive Track (n c : Nat) : (Nat → Nat) → (Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat → Nat) →
    Nat → (Nat → Nat) → Prop
  | start : Track n c (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 (fun _ => 0)
  | up {U D gu gd p st} : Track n c U D gu gd p st → p + 1 < n →
      Track n c (fun j => U j + if j = p then 1 else 0) D
        (fun j i => gu j i + if j = p then b st i else 0) gd (p + 1) st
  | down {U D gu gd p st} : Track n c U D gu gd (p + 1) st →
      Track n c U (fun j => D j + if j = p then 1 else 0) gu
        (fun j i => gd j i + if j = p then b st i else 0) p st
  | enter {U D gu gd p st} : Track n c U D gu gd p st → st p = 0 → riders n st < c →
      Track n c U D gu gd p (set st p 1)
  | leave {U D gu gd p st i} : Track n c U D gu gd p st → i < n → st i = 1 → p = n - 1 - i →
      Track n c U D gu gd p (set st i 2)

theorem S_delta (p : Nat) : ∀ n, S (fun j => if j = p then 1 else 0) n = if p < n then 1 else 0
  | 0 => rfl
  | n + 1 => by
    simp only [S]; rw [S_delta p n]
    by_cases h : n = p <;> by_cases h' : p < n <;> simp [h, h'] <;> omega

theorem Track.floor {n c U D gu gd p st} (hn : 1 ≤ n) (h : Track n c U D gu gd p st) : p < n := by
  induction h <;> omega

theorem Reach.track {n c k p st} (hn : 1 ≤ n) (h : Reach n c k p st) :
    ∃ U D gu gd, Track n c U D gu gd p st ∧ k = S (fun j => U j + D j) (n - 1) := by
  induction h with
  | start => exact ⟨_, _, _, _, .start, by simp [S_zero]⟩
  | @up k p st _ hp ih =>
    obtain ⟨U, D, gu, gd, t, e⟩ := ih
    refine ⟨_, _, _, _, .up t hp, ?_⟩
    have : S (fun j => (U j + if j = p then 1 else 0) + D j) (n - 1) =
        S (fun j => (U j + D j) + if j = p then 1 else 0) (n - 1) := by
      apply S_congr; intro i _; omega
    rw [this, S_add_fun, S_delta, ite_eq_left (by omega), ← e]
  | @down k p st _ ih =>
    obtain ⟨U, D, gu, gd, t, e⟩ := ih
    have := t.floor hn
    refine ⟨_, _, _, _, .down t, ?_⟩
    have : S (fun j => U j + (D j + if j = p then 1 else 0)) (n - 1) =
        S (fun j => (U j + D j) + if j = p then 1 else 0) (n - 1) := by
      apply S_congr; intro i _; omega
    rw [this, S_add_fun, S_delta, ite_eq_left (by omega), ← e]
  | enter _ h1 h2 ih => obtain ⟨U, D, gu, gd, t, e⟩ := ih; exact ⟨_, _, _, _, .enter t h1 h2, e⟩
  | leave _ h1 h2 h3 ih =>
    obtain ⟨U, D, gu, gd, t, e⟩ := ih; exact ⟨_, _, _, _, .leave t h1 h2 h3, e⟩

/-- The elevator is never overfull. -/
theorem Track.cap {n c U D gu gd p st} (h : Track n c U D gu gd p st) : S (b st) n ≤ c := by
  induction h with
  | start => rw [show b (fun _ => 0) = fun _ => 0 from rfl, S_zero]; omega
  | up _ _ ih => exact ih
  | down _ ih => exact ih
  | @enter U D gu gd p st t h1 h2 ih =>
    rw [riders_eq] at h2
    have h3 : S (b (set st p 1)) n ≤ S (fun j => b st j + if j = p then 1 else 0) n := by
      apply S_mono; intro i _; unfold b set; split <;> simp_all
    rw [S_add_fun, S_delta] at h3
    split at h3 <;> omega
  | @leave U D gu gd p st i t h1 h2 h3 ih =>
    refine Nat.le_trans (S_mono n ?_) ih
    intro j _; unfold b set; split <;> simp_all

theorem Track.balance {n c U D gu gd p st} (h : Track n c U D gu gd p st) (j : Nat) :
    U j = D j + if j < p then 1 else 0 := by
  induction h with
  | start => simp
  | @up U D gu gd p st t _ ih =>
    simp only []; split at ih <;> split <;> (try split) <;> omega
  | @down U D gu gd p st t ih =>
    simp only []; split at ih <;> split <;> (try split) <;> omega
  | enter _ _ _ ih => exact ih
  | leave _ _ _ _ ih => exact ih

/-- A person travelling up over edge `j` has been counted there once they are above it. -/
theorem Track.crossU {n c U D gu gd p st} (h : Track n c U D gu gd p st) {i j : Nat}
    (h1 : i ≤ j) (h2 : i + j + 1 < n) : (st i = 2 ∨ (st i = 1 ∧ j < p)) → 1 ≤ gu j i := by
  induction h with
  | start => simp
  | @up U D gu gd p st t _ ih =>
    intro h
    by_cases e : j = p
    · subst e
      rcases h with h | h
      · have := ih (.inl h); simp only []; omega
      · simp [b, h.1]
    · have := ih (by omega); simp only []; omega
  | @down U D gu gd p st t ih => intro h; exact ih (by omega)
  | @enter U D gu gd p st t h3 h4 ih =>
    intro h; apply ih
    by_cases e : i = p
    · subst e; simp [set] at h; omega
    · simpa [set, e] using h
  | @leave U D gu gd p st i' t h3 h4 h5 ih =>
    intro h; apply ih
    by_cases e : i = i'
    · subst e; exact .inr ⟨h4, by omega⟩
    · simpa [set, e] using h

theorem Track.crossD {n c U D gu gd p st} (h : Track n c U D gu gd p st) {i j : Nat}
    (h1 : j < i) (h2 : n ≤ i + j + 1) (hi : i < n) :
    (st i = 2 ∨ (st i = 1 ∧ p ≤ j)) → 1 ≤ gd j i := by
  induction h with
  | start => simp
  | @down U D gu gd p st t ih =>
    intro h
    by_cases e : j = p
    · subst e
      rcases h with h | h
      · have := ih (.inl h); simp only []; omega
      · simp [b, h.1]
    · have := ih (by omega); simp only []; omega
  | @up U D gu gd p st t _ ih => intro h; exact ih (by omega)
  | @enter U D gu gd p st t h3 h4 ih =>
    intro h; apply ih
    by_cases e : i = p
    · subst e; simp [set] at h; omega
    · simpa [set, e] using h
  | @leave U D gu gd p st i' t h3 h4 h5 ih =>
    intro h; apply ih
    by_cases e : i = i'
    · subst e; exact .inr ⟨h4, by omega⟩
    · simpa [set, e] using h

theorem Track.loadU {n c U D gu gd p st} (h : Track n c U D gu gd p st) (j : Nat) :
    S (gu j) n ≤ c * U j := by
  induction h with
  | start => simp [S_zero]
  | @up U D gu gd p st t _ ih =>
    have := t.cap
    rw [S_bump, Nat.mul_add]; split <;> simp_all <;> omega
  | down _ ih => exact ih
  | enter _ _ _ ih => exact ih
  | leave _ _ _ _ ih => exact ih

theorem Track.loadD {n c U D gu gd p st} (h : Track n c U D gu gd p st) (j : Nat) :
    S (gd j) n ≤ c * D j := by
  induction h with
  | start => simp [S_zero]
  | @down U D gu gd p st t ih =>
    have := t.cap
    rw [S_bump, Nat.mul_add]; split <;> simp_all <;> omega
  | up _ _ ih => exact ih
  | enter _ _ _ ih => exact ih
  | leave _ _ _ _ ih => exact ih

theorem Track.partU {n c U D gu gd p st} (h : Track n c U D gu gd p st) (j : Nat) {k : Nat}
    (hk : k ≤ n) : S (gu j) k ≤ c * U j := by
  have a2 := h.loadU j
  have a3 := S_split (gu j) k (n - k)
  rw [show k + (n - k) = n by omega] at a3; omega

theorem Track.partD {n c U D gu gd p st} (h : Track n c U D gu gd p st) (j : Nat) {k : Nat}
    (hk : k ≤ n) : S (fun i => gd j (n - k + i)) k ≤ c * D j := by
  have a2 := h.loadD j
  have a3 := S_split (gd j) (n - k) k
  rw [show n - k + k = n by omega] at a3; omega

/-- The key invariant.  The two outer edges are `k - 1` and `n - 1 - k`, the inner edge is `j`.
If every slack is at most `s` and `2 * s < c`, the elevator never turns around between the
outer edges in a way that changes sides, and the middle people only get the free places. -/
theorem Track.key {n c U D gu gd p st} (h : Track n c U D gu gd p st) {k s j w a e : Nat}
    (hs : 2 * s < c) (ha : k = a + 1) (he : e + k + 1 = n) (hj1 : k + w ≤ j + 1)
    (hj2 : k + w + j + 1 ≤ n) (hj0 : a < j) (hje : j < e)
    (s1 : c * U a ≤ S (gu a) k + s) (s2 : c * U e ≤ S (gu e) k + s)
    (s3 : c * D a ≤ S (fun i => gd a (n - k + i)) k + s)
    (s4 : c * D e ≤ S (fun i => gd e (n - k + i)) k + s) :
    let N := S (fun i => gu j (k + i)) w
    let E := N + s * U a + S (gu a) k ≤ c * U a + s * U j
    (p ≤ a → E) ∧ (e < p → E) ∧ (a < p → p ≤ e →
      ((c ≤ S (b st) k + s ∧ (j < p → E) ∧
        (p ≤ j → N + s * U a + S (gu a) k + c ≤ c * U a + s * U j + s + S (b st) k)) ∨
       (c ≤ S (fun i => b st (n - k + i)) k + s ∧ E))) := by
  induction h with
  | start => simp [S_zero]
  | @up U D gu gd p st t hp ih =>
    have hc := t.cap
    have l1 := t.partU a (k := k) (by omega)
    have l2 := t.partU e (k := k) (by omega)
    have l3 := t.partD a (k := k) (by omega)
    have l4 := t.partD e (k := k) (by omega)
    have h3 := S_three (b st) (k := k) (w := w) (n := n) (by omega)
    simp only [S_bump, Nat.mul_add] at s1 s2 ⊢
    by_cases e1 : p = a
    · subst e1
      simp only [ite_true, ite_eq_right (show ¬ j = p by omega), ite_eq_right (show ¬ e = p by omega),
        Nat.mul_one, Nat.add_zero] at s1 s2 ⊢
      have := ih (by omega) s2 s3 s4
      simp only [] at this
      refine ⟨by omega, by omega, fun _ _ => .inl ⟨by omega, by omega, by omega⟩⟩
    · by_cases e2 : p = e
      · subst e2
        simp only [ite_true, ite_eq_right (show ¬ j = p by omega), ite_eq_right (show ¬ a = p by omega),
          Nat.mul_one, Nat.mul_zero, Nat.add_zero] at s1 s2 ⊢
        have := ih s1 (by omega) s3 s4
        simp only [] at this
        refine ⟨by omega, by omega, by omega⟩
      · by_cases e3 : p = j
        · subst e3
          simp only [ite_true, ite_eq_right (show ¬ e = p by omega), ite_eq_right (show ¬ a = p by omega),
            Nat.mul_one, Nat.mul_zero, Nat.add_zero] at s1 s2 ⊢
          have := ih s1 s2 s3 s4
          simp only [] at this
          refine ⟨by omega, by omega, by omega⟩
        · simp only [ite_eq_right (show ¬ j = p by omega), ite_eq_right (show ¬ e = p by omega),
            ite_eq_right (show ¬ a = p by omega), Nat.mul_zero, Nat.add_zero] at s1 s2 ⊢
          have := ih s1 s2 s3 s4
          simp only [] at this
          refine ⟨by omega, by omega, by omega⟩
  | @down U D gu gd p st t ih =>
    have hc := t.cap
    have l1 := t.partU a (k := k) (by omega)
    have l2 := t.partU e (k := k) (by omega)
    have l3 := t.partD a (k := k) (by omega)
    have l4 := t.partD e (k := k) (by omega)
    have h3 := S_three (b st) (k := k) (w := w) (n := n) (by omega)
    simp only [S_bump, Nat.mul_add] at s3 s4 ⊢
    by_cases e1 : p = a
    · subst e1
      simp only [ite_true, ite_eq_right (show ¬ e = p by omega), Nat.mul_one, Nat.mul_zero,
        Nat.add_zero] at s3 s4
      have := ih s1 s2 (by omega) s4
      simp only [] at this
      refine ⟨by omega, by omega, by omega⟩
    · by_cases e2 : p = e
      · subst e2
        simp only [ite_true, ite_eq_right (show ¬ a = p by omega), Nat.mul_one, Nat.mul_zero,
          Nat.add_zero] at s3 s4
        have := ih s1 s2 s3 (by omega)
        simp only [] at this
        refine ⟨by omega, by omega, fun _ _ => .inr ⟨by omega, by omega⟩⟩
      · simp only [ite_eq_right (show ¬ e = p by omega), ite_eq_right (show ¬ a = p by omega), Nat.mul_zero,
          Nat.add_zero] at s3 s4
        have := ih s1 s2 s3 s4
        simp only [] at this
        have hU : p + 1 ≤ j ∨ p ≥ j := by omega
        refine ⟨by omega, by omega, by omega⟩
  | @enter U D gu gd p st t h1 h2 ih =>
    have := ih s1 s2 s3 s4
    simp only [] at this ⊢
    refine ⟨this.1, this.2.1, fun g1 g2 => ?_⟩
    have c1 : S (b (set st p 1)) k = S (b st) k := by
      apply S_congr; intro i hi; simp [b, set, show i ≠ p by omega]
    have c2 : S (fun i => b (set st p 1) (n - k + i)) k = S (fun i => b st (n - k + i)) k := by
      apply S_congr; intro i hi; simp [b, set, show n - k + i ≠ p by omega]
    rw [c1, c2]; exact this.2.2 g1 g2
  | @leave U D gu gd p st i' t h1 h2 h3' ih =>
    have := ih s1 s2 s3 s4
    simp only [] at this ⊢
    refine ⟨this.1, this.2.1, fun g1 g2 => ?_⟩
    have c1 : S (b (set st i' 2)) k = S (b st) k := by
      apply S_congr; intro i hi; simp [b, set, show i ≠ i' by omega]
    have c2 : S (fun i => b (set st i' 2) (n - k + i)) k = S (fun i => b st (n - k + i)) k := by
      apply S_congr; intro i hi; simp [b, set, show n - k + i ≠ i' by omega]
    rw [c1, c2]; exact this.2.2 g1 g2

/-- `m` people going up must cross edge `j`. -/
theorem Track.needU {n c U D gu gd p st} (h : Track n c U D gu gd p st) (hd : Done n st)
    {m j : Nat} (h1 : m ≤ j + 1) (h2 : m + j + 1 ≤ n) : m ≤ S (gu j) m := by
  have : S (fun _ => 1) m ≤ S (gu j) m := S_mono m fun i hi =>
    h.crossU (by omega) (by omega) (.inl (hd i (by omega) (by omega)))
  rw [S_const] at this; omega

theorem Track.needD {n c U D gu gd p st} (h : Track n c U D gu gd p st) (hd : Done n st)
    {m j : Nat} (h1 : m ≤ j + 1) (h2 : m + j + 1 ≤ n) :
    m ≤ S (fun i => gd j (n - m + i)) m := by
  have : S (fun _ => 1) m ≤ S (fun i => gd j (n - m + i)) m := S_mono m fun i hi =>
    h.crossD (by omega) (by omega) (by omega) (.inl (hd _ (by omega) (by omega)))
  rw [S_const] at this; omega

theorem Track.minU {n c U D gu gd p st} (h : Track n c U D gu gd p st) (hd : Done n st)
    {m j : Nat} (h1 : m ≤ j + 1) (h2 : m + j + 1 ≤ n) : m ≤ c * U j := by
  have a1 := h.needU hd h1 h2
  have a2 := h.loadU j
  have a3 := S_split (gu j) m (n - m)
  rw [show m + (n - m) = n by omega] at a3; omega

theorem Track.minD {n c U D gu gd p st} (h : Track n c U D gu gd p st) (hd : Done n st)
    {m j : Nat} (h1 : m ≤ j + 1) (h2 : m + j + 1 ≤ n) : m ≤ c * D j := by
  have a1 := h.needD hd h1 h2
  have a2 := h.loadD j
  have a3 := S_split (gd j) (n - m) m
  rw [show n - m + m = n by omega] at a3; omega

/-- If both outer edges are crossed as rarely as possible, inner edges need extra crossings. -/
theorem Track.extra {n c U D gu gd p st} (h : Track n c U D gu gd p st) (hd : Done n st)
    {k s j w q : Nat} (hs : 2 * s < c) (hk : 1 ≤ k) (hq : c * q = k + s) (hw : 1 ≤ w)
    (hj1 : k + w ≤ j + 1) (hj2 : k + w + j + 1 ≤ n)
    (u1 : U (k - 1) = q) (u2 : U (n - 1 - k) = q) (d1 : D (k - 1) = q) (d2 : D (n - 1 - k) = q) :
    w + s * q ≤ s + s * U j := by
  have n1 := h.needU hd (m := k) (j := k - 1) (by omega) (by omega)
  have n2 := h.needU hd (m := k) (j := n - 1 - k) (by omega) (by omega)
  have n3 := h.needD hd (m := k) (j := k - 1) (by omega) (by omega)
  have n4 := h.needD hd (m := k) (j := n - 1 - k) (by omega) (by omega)
  have K := h.key (k := k) (s := s) (j := j) (w := w) (a := k - 1) (e := n - 1 - k) hs
    (by omega) (by omega) hj1 hj2 (by omega) (by omega) (by rw [u1]; omega) (by rw [u2]; omega)
    (by rw [d1]; omega) (by rw [d2]; omega)
  have B := h.balance (k - 1)
  have hp : p ≤ k - 1 := by split at B <;> omega
  have K1 := K.1 hp
  have hN : w ≤ S (fun i => gu j (k + i)) w := by
    have : S (fun _ => 1) w ≤ S (fun i => gu j (k + i)) w := S_mono w fun i hi =>
      h.crossU (by omega) (by omega) (.inl (hd _ (by omega) (by omega)))
    rw [S_const] at this; omega
  rw [u1] at K1; omega

end Elevator
