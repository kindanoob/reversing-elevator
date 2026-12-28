import Elevator.Defs
/- Finite sums and counting. -/
namespace Elevator

def S (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => S f n + f n

/-- 1 if the person is in the elevator, else 0. -/
def b (st : Nat → Nat) (i : Nat) : Nat := if st i = 1 then 1 else 0

theorem riders_eq (st) : ∀ n, riders n st = S (b st) n
  | 0 => rfl
  | n + 1 => by simp [riders, S, b, riders_eq st n]

theorem S_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → S f n = S g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [S]; rw [S_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem S_mono {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → S f n ≤ S g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have := S_mono n (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [S]; omega

theorem S_lt {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → (∃ i, i < n ∧ f i < g i) →
    S f n < S g n
  | 0, _, ⟨i, hi, _⟩ => by omega
  | n + 1, h, ⟨i, hi, hl⟩ => by
    have h1 := S_mono n (fun i hi => h i (by omega)); have h2 := h n (by omega)
    simp only [S]
    by_cases e : i = n
    · subst e; omega
    · have := S_lt n (fun i hi => h i (by omega)) ⟨i, by omega, hl⟩; omega

theorem S_add_fun (f g : Nat → Nat) : ∀ n, S (fun i => f i + g i) n = S f n + S g n
  | 0 => rfl
  | n + 1 => by simp only [S]; rw [S_add_fun f g n]; omega

theorem S_zero : ∀ n, S (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [S]; rw [S_zero n]

theorem S_const (a : Nat) : ∀ n, S (fun _ => a) n = a * n
  | 0 => rfl
  | n + 1 => by simp only [S]; rw [S_const a n, Nat.mul_succ]

theorem S_split (f : Nat → Nat) (a : Nat) : ∀ m, S f (a + m) = S f a + S (fun i => f (a + i)) m
  | 0 => rfl
  | m + 1 => by
    show S f (a + m) + f (a + m) = _
    rw [S_split f a m]; simp only [S]; omega

theorem S_cons (f : Nat → Nat) (n : Nat) : S f (n + 1) = f 0 + S (fun i => f (i + 1)) n := by
  have := S_split f 1 n
  rw [Nat.add_comm 1 n] at this
  rw [this]; simp only [S, Nat.zero_add]; congr 1; apply S_congr; intro i _; rw [Nat.add_comm]

theorem S_rev : ∀ (n : Nat) (f : Nat → Nat), S (fun i => f (n - 1 - i)) n = S f n
  | 0, _ => rfl
  | n + 1, f => by
    rw [S_cons]
    simp only [S]
    have : S (fun i => f (n + 1 - 1 - (i + 1))) n = S (fun i => f (n - 1 - i)) n := by
      apply S_congr; intro i _; congr 1; omega
    rw [this, S_rev n f]; simp; omega

/-- adding `g` on one edge only -/
theorem S_bump (f g : Nat → Nat) (P : Prop) [Decidable P] (n : Nat) :
    S (fun i => f i + if P then g i else 0) n = S f n + if P then S g n else 0 := by
  by_cases h : P
  · simp only [h, ite_true]; exact S_add_fun f g n
  · simp [h]

/-- three disjoint ranges -/
theorem S_three (f : Nat → Nat) {k w n : Nat} (h : k + w + k ≤ n) :
    S f k + S (fun i => f (k + i)) w + S (fun i => f (n - k + i)) k ≤ S f n := by
  have h1 := S_split f k w
  have h2 := S_split f (n - k) k
  have h3 := S_split f (k + w) (n - k - (k + w))
  have e1 : n - k + k = n := by omega
  have e2 : k + w + (n - k - (k + w)) = n - k := by omega
  rw [e1] at h2; rw [e2] at h3; omega

theorem S_ge (f : Nat → Nat) (A e a m : Nat) (h1 : ∀ i, i < a → A ≤ f i)
    (h2 : ∀ i, a ≤ i → i < a + m → A + e ≤ f i) : A * (a + m) + e * m ≤ S f (a + m) := by
  have h3 : S (fun _ => A) a ≤ S f a := S_mono a h1
  have h4 : S (fun _ => A + e) m ≤ S (fun i => f (a + i)) m :=
    S_mono m (fun i hi => h2 (a + i) (by omega) (by omega))
  rw [S_const] at h3 h4
  rw [S_split, Nat.mul_add]; rw [Nat.add_mul] at h4; omega

theorem count_range (u a : Nat) : ∀ n, S (fun i => if u ≤ i ∧ i < u + a then 1 else 0) n ≤ a ∧
    S (fun i => if u ≤ i ∧ i < u + a then 1 else 0) n ≤ n - u
  | 0 => by simp [S]
  | n + 1 => by
    have := count_range u a n
    simp only [S]; split <;> omega

theorem riders_le {n u a v d : Nat} {st : Nat → Nat}
    (h : ∀ i, i < n → st i = 1 → (u ≤ i ∧ i < u + a) ∨ (v ≤ i ∧ i < v + d)) :
    riders n st ≤ a + d := by
  rw [riders_eq]
  have h1 := (count_range u a n).1
  have h2 := (count_range v d n).1
  have h3 : S (b st) n ≤ S (fun i => (if u ≤ i ∧ i < u + a then 1 else 0) +
      (if v ≤ i ∧ i < v + d then 1 else 0)) n := by
    apply S_mono; intro i hi
    unfold b
    split
    · rcases h i hi ‹_› with g | g <;> rw [ite_eq_left g] <;> omega
    · omega
  rw [S_add_fun] at h3; omega

end Elevator
