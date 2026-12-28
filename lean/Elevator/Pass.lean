import Elevator.Sums
/- One ride up and one ride down. -/
namespace Elevator

theorem set_eq {st st' : Nat → Nat} {i v : Nat} (h1 : st' i = v) (h2 : ∀ x, x ≠ i → st' x = st x) :
    set st i v = st' := by
  funext x; unfold set; split
  · subst_vars; rfl
  · exact (h2 x ‹_›).symm

theorem riders_lt {n i : Nat} {f g : Nat → Nat} (hi : i < n) (h0 : f i ≠ 1) (h1 : g i = 1)
    (h : ∀ x, f x = 1 → g x = 1) : riders n f < riders n g := by
  rw [riders_eq, riders_eq]
  apply S_lt
  · intro x _; unfold b; split
    · simp [h x ‹_›]
    · omega
  · exact ⟨i, hi, by simp [b, h0, h1]⟩

/-- Status on floor `p` during a ride up that serves the people in `A`. -/
def upS (n : Nat) (A : Nat → Bool) (st : Nat → Nat) (p i : Nat) : Nat :=
  if A i then (if n - 1 - i ≤ p then 2 else if i ≤ p then 1 else 0) else st i

/-- Status on floor `p` during a ride down that serves the people in `A`. -/
def dnS (n : Nat) (A : Nat → Bool) (st : Nat → Nat) (p i : Nat) : Nat :=
  if A i then (if p ≤ n - 1 - i then 2 else if p ≤ i then 1 else 0) else st i

theorem Reach.enter' {n c k p st st'} (h : Reach n c k p st) (h0 : st p = 0) (hp : p < n)
    (h1 : st' p = 1) (h2 : ∀ x, x ≠ p → st' x = st x) (hc : riders n st' ≤ c) :
    Reach n c k p st' := by
  rw [← set_eq h1 h2]
  refine h.enter h0 (Nat.lt_of_lt_of_le (riders_lt hp (by omega) h1 ?_) hc)
  intro x hx; rw [h2 x (by intro e; subst e; omega)]; exact hx

theorem Reach.leave' {n c k p st st'} (i : Nat) (h : Reach n c k p st) (hi : i < n) (h0 : st i = 1)
    (hp : p = n - 1 - i) (h1 : st' i = 2) (h2 : ∀ x, x ≠ i → st' x = st x) : Reach n c k p st' := by
  rw [← set_eq h1 h2]; exact h.leave hi h0 hp

theorem cap_of {n c : Nat} {A : Nat → Bool} {st st' : Nat → Nat}
    (hc : riders n (fun i => if A i then 1 else st i) ≤ c)
    (h : ∀ i, A i = false → st' i = st i) : riders n st' ≤ c := by
  refine Nat.le_trans ?_ hc
  rw [riders_eq, riders_eq]
  apply S_mono; intro i _; unfold b
  cases hA : A i
  · rw [h i hA]; simp only [hA, Bool.false_eq_true, ite_false]; exact Nat.le_refl _
  · simp only [hA, ite_true]; split <;> omega

theorem Reach.passUp {n c k x st} (A : Nat → Bool) (h : Reach n c k x st) (hx : x < n)
    (hA : ∀ i, A i = true → x < n - 1 - i ∧ 2 * i + 1 < n ∧ st i = if i < x then 1 else 0)
    (hc : riders n (fun i => if A i then 1 else st i) ≤ c) :
    ∀ d, x + d < n → Reach n c (k + d) (x + d) (upS n A st (x + d)) := by
  have cap : ∀ p, riders n (upS n A st p) ≤ c := fun p => cap_of hc (by intro i hi; simp [upS, hi])
  intro d
  induction d with
  | zero =>
    intro _
    cases e : A x
    · have : upS n A st (x + 0) = st := by
        funext i; unfold upS; split
        · have := hA i ‹_›
          have : i ≠ x := by intro e'; subst e'; simp_all
          rw [(hA i ‹_›).2.2]; repeat' split
          all_goals omega
        · rfl
      rw [this]; exact h
    · have hx' := hA x e
      refine h.enter' (by simpa using hx'.2.2) hx ?_ ?_ (cap _)
      · simp [upS, e]; omega
      · intro i hi; unfold upS; split
        · have := hA i ‹_›
          rw [this.2.2]; repeat' split
          all_goals omega
        · rfl
  | succ d ih =>
    intro hd
    have h1 := (ih (by omega)).up (by omega)
    generalize hp : x + d = p at *
    rw [show k + (d + 1) = k + d + 1 by omega, show x + (d + 1) = p + 1 by omega]
    have hd' : p + 1 < n := by omega
    -- first let the person with this destination leave
    let st1 := fun i => if i = n - 1 - (p + 1) ∧ A i = true then 2 else upS n A st p i
    have h2 : Reach n c (k + d + 1) (p + 1) st1 := by
      by_cases e : A (n - 1 - (p + 1)) = true
      · have := hA _ e
        refine h1.leave' (n - 1 - (p + 1)) (by omega) ?_ (by omega) (by simp [st1, e]) ?_
        · unfold upS; simp only [e, ite_true]; repeat' split
          all_goals omega
        · intro i hi; simp [st1, hi]
      · have : st1 = upS n A st p := by
          funext i; simp only [st1]; split
          · rename_i g; rw [g.1] at g; exact absurd g.2 e
          · rfl
        rw [this]; exact h1
    by_cases e : A (p + 1) = true
    · have := hA _ e
      refine h2.enter' ?_ hd' ?_ ?_ (cap _)
      · simp only [st1, upS, e, ite_true]; repeat' split
        all_goals omega
      · simp only [upS, e, ite_true]; repeat' split
        all_goals omega
      · intro i hi; simp only [st1, upS]
        cases g : A i
        · simp
        · have := hA _ g
          simp only [ite_true, and_true]; repeat' split
          all_goals omega
    · have : upS n A st (p + 1) = st1 := by
        funext i; simp only [st1, upS]
        cases g : A i
        · simp
        · have := hA _ g
          have : i ≠ p + 1 := by intro e'; subst e'; exact e g
          simp only [ite_true, and_true]; repeat' split
          all_goals omega
      rw [this]; exact h2

theorem Reach.passDown {n c k y st} (A : Nat → Bool) (h : Reach n c k y st) (hy : y < n)
    (hA : ∀ i, A i = true → i < n ∧ n - 1 - i < y ∧ n < 2 * i + 1 ∧ st i = if y < i then 1 else 0)
    (hc : riders n (fun i => if A i then 1 else st i) ≤ c) :
    ∀ d, d ≤ y → Reach n c (k + d) (y - d) (dnS n A st (y - d)) := by
  have cap : ∀ p, riders n (dnS n A st p) ≤ c := fun p => cap_of hc (by intro i hi; simp [dnS, hi])
  intro d
  induction d with
  | zero =>
    intro _
    cases e : A y
    · have : dnS n A st (y - 0) = st := by
        funext i; unfold dnS; split
        · have := hA i ‹_›
          have : i ≠ y := by intro e'; subst e'; simp_all
          rw [(hA i ‹_›).2.2.2]; repeat' split
          all_goals omega
        · rfl
      rw [this]; exact h
    · have hx' := hA y e
      refine h.enter' (by simpa using hx'.2.2.2) hy ?_ ?_ (cap _)
      · simp only [dnS, e, ite_true]; repeat' split
        all_goals omega
      · intro i hi; unfold dnS; split
        · have := hA i ‹_›
          rw [this.2.2.2]; repeat' split
          all_goals omega
        · rfl
  | succ d ih =>
    intro hd
    have h0 := ih (by omega)
    obtain ⟨p, hp⟩ : ∃ p, y - d = p + 1 := ⟨y - d - 1, by omega⟩
    rw [hp] at h0
    have h1 := h0.down
    rw [show k + (d + 1) = k + d + 1 by omega, show y - (d + 1) = p by omega]
    have hd' : p + 1 < n := by omega
    let st1 := fun i => if i = n - 1 - p ∧ A i = true then 2 else dnS n A st (p + 1) i
    have h2 : Reach n c (k + d + 1) p st1 := by
      by_cases e : A (n - 1 - p) = true
      · have := hA _ e
        refine h1.leave' (n - 1 - p) (by omega) ?_ (by omega) (by simp [st1, e]) ?_
        · unfold dnS; simp only [e, ite_true]; repeat' split
          all_goals omega
        · intro i hi; simp [st1, hi]
      · have : st1 = dnS n A st (p + 1) := by
          funext i; simp only [st1]; split
          · rename_i g; rw [g.1] at g; exact absurd g.2 e
          · rfl
        rw [this]; exact h1
    by_cases e : A p = true
    · have := hA _ e
      refine h2.enter' ?_ (by omega) ?_ ?_ (cap _)
      · simp only [st1, dnS, e, ite_true]; repeat' split
        all_goals omega
      · simp only [dnS, e, ite_true]; repeat' split
        all_goals omega
      · intro i hi; simp only [st1, dnS]
        cases g : A i
        · simp
        · have := hA _ g
          simp only [ite_true, and_true]; repeat' split
          all_goals omega
    · have : dnS n A st p = st1 := by
        funext i; simp only [st1, dnS]
        cases g : A i
        · simp
        · have := hA _ g
          have : i ≠ p := by intro e'; subst e'; exact e g
          simp only [ite_true, and_true]; repeat' split
          all_goals omega
      rw [this]; exact h2

end Elevator
