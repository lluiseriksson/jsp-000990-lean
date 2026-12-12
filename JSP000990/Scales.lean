import Mathlib

/-!
# Rapidly growing scales (JSP-000990, Erdos Problem 1185)

The sequence `r 0 = 8`, `r (k+1) = 8 * (r k)^2` and its elementary divisibility and growth
properties.  These scales carry the multi-scale quadratic phase used in `Phase.lean`.
-/

namespace JSP000990

/-- The rapidly growing scales: `r 0 = 8`, `r (k + 1) = 8 * (r k) ^ 2`. -/
def r : ℕ → ℕ
  | 0 => 8
  | k + 1 => 8 * r k ^ 2

lemma r_succ (k : ℕ) : r (k + 1) = 8 * r k ^ 2 := rfl

lemma r_ge_eight (k : ℕ) : 8 ≤ r k := by
  induction k with
  | zero => simp [r]
  | succ k ih => rw [r_succ]; nlinarith

lemma r_pos (k : ℕ) : 0 < r k := lt_of_lt_of_le (by norm_num) (r_ge_eight k)

lemma r_succ_ge (k : ℕ) : 64 * r k ≤ r (k + 1) := by
  rw [r_succ]
  have := r_ge_eight k
  nlinarith

lemma r_strictMono : StrictMono r :=
  strictMono_nat_of_lt_succ fun k => by
    have := r_succ_ge k
    have := r_pos k
    omega

lemma r_dvd {k l : ℕ} (h : k ≤ l) : r k ∣ r l := by
  induction l, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ l _ ih =>
    rw [r_succ]
    exact ih.trans ⟨8 * r l, by ring⟩

/-- For `k < l`, `8 * (r k)^2` divides `r l`. -/
lemma r_sq_dvd {k l : ℕ} (h : k < l) : 8 * r k ^ 2 ∣ r l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [r_succ]
  exact mul_dvd_mul_left 8 (pow_dvd_pow_of_dvd (r_dvd (by omega)) 2)

/-- For `i < k`, `8 * (r i)^2 ≤ r k`. -/
lemma r_ge_sq {i k : ℕ} (h : i < k) : 8 * r i ^ 2 ≤ r k := by
  have := r_strictMono.monotone (Nat.succ_le_of_lt h)
  rw [r_succ] at this
  exact this

lemma two_pow_le_r (k : ℕ) : 2 ^ k ≤ r k := by
  induction k with
  | zero => simp [r]
  | succ k ih =>
    have := r_succ_ge k
    rw [pow_succ]
    omega

end JSP000990
