import JSP000990.Phase

/-!
# Erdos Problem 1185 (JSP-000990): the answer is NO

Statement (verbatim from the Google DeepMind `formal-conjectures` repository, file
`FormalConjectures/ErdosProblems/1185.lean`): for `δ > 0` and `k ≥ 3`, is there `m ≥ 1` such that
for all large `N`, any `A, B ⊆ {1, ..., N}` with `|A| ≥ δ N` and `|B| ≥ m` give a nontrivial
`k`-term arithmetic progression in `A` whose common difference lies in `B - B`?

Our independent proof of the negative answer.  We give an explicit family of counterexamples
(finite form, with the uniform density `δ = 1/8`):

* `B = {r 0, ..., r (m-1)}` where `r` is the rapidly growing sequence of `Scales.lean`;
* `A` is the largest of the eight level sets of `n ↦ ⌊8 * (p n² mod 8 R²) / (8 R²)⌋` for a
  rational quadratic phase `p / (8 R²) = ∑_k 1 / (8 (r k)²)`, `R = r m`;
* three terms `a, a + d, a + 2 d` of an arithmetic progression satisfy
  `φ(a) + φ(a + 2d) - 2 φ(a + d) = 2 p d²` for the phase `φ(n) = p n²`, and for every difference
  `d = r j - r i` the number `2 p d²` is congruent to something in `[P/4, 3P/4]` modulo `P`,
  which is incompatible with all three values lying in one level set (of width `P / 8`).
-/

namespace Erdos1185

/-- `HasAPWithStepInDiff k A B` says that `A` contains a non-trivial `k`-term arithmetic
progression `a, a+d, ..., a+(k-1)d` whose common difference `d > 0` lies in `B - B`, that is,
`d = b₁ - b₂` with `b₁, b₂ ∈ B`.  Subtraction on `ℕ` is truncated, but `d > 0` forces `b₂ < b₁`.
(Definition verbatim from `formal-conjectures`.) -/
def HasAPWithStepInDiff (k : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ (∀ j : ℕ, j < k → a + j * d ∈ A) ∧ ∃ b₁ ∈ B, ∃ b₂ ∈ B, d = b₁ - b₂

end Erdos1185

namespace JSP000990

open Erdos1185

/-- The modulus `P = 8 R²` with `R = r m`. -/
def Pmod (m : ℕ) : ℕ := 8 * r m ^ 2

/-- The numerator `p = ∑_{k<m} R² / (r k)²`, so that `p / P = ∑_{k<m} 1 / (8 (r k)²)`. -/
def pnum (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, r m ^ 2 / r k ^ 2

/-- The quadratic phase `φ(n) = p n² mod P`. -/
def phi (m n : ℕ) : ℕ := pnum m * n ^ 2 % Pmod m

lemma Pmod_pos (m : ℕ) : 0 < Pmod m := by
  unfold Pmod; have := r_pos m; positivity

lemma cast_P_mul_phaseSum {m : ℕ} (D : ℕ) :
    (Pmod m : ℚ) * phaseSum m D = 2 * (pnum m : ℚ) * (D : ℚ) ^ 2 := by
  unfold phaseSum pnum
  rw [Finset.mul_sum]
  have h : ∀ k ∈ Finset.range m, (Pmod m : ℚ) * ((D : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2)) =
      2 * ((r m ^ 2 / r k ^ 2 : ℕ) : ℚ) * (D : ℚ) ^ 2 := by
    intro k hk
    have hkm : k ≤ m := (Finset.mem_range.mp hk).le
    have hdvd : r k ^ 2 ∣ r m ^ 2 := pow_dvd_pow_of_dvd (r_dvd hkm) 2
    have hne : (r k : ℚ) ^ 2 ≠ 0 := by
      have : (0 : ℚ) < r k := by exact_mod_cast r_pos k
      positivity
    rw [Nat.cast_div hdvd (by exact_mod_cast pow_ne_zero 2 (r_pos k).ne')]
    unfold Pmod
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- For `i < j < m` and `D = r j - r i`, the integer `2 p D²` is within `[P/4, 3P/4]` modulo
`P`, in the sense that `2 p D² = P z + w` with `P ≤ 4 w ≤ 3 P`. -/
lemma phase_middle {m i j : ℕ} (hij : i < j) (hjm : j < m) :
    ∃ z : ℤ, (Pmod m : ℤ) ≤ 4 * (2 * (pnum m : ℤ) * ((r j - r i : ℕ) : ℤ) ^ 2 - Pmod m * z) ∧
      4 * (2 * (pnum m : ℤ) * ((r j - r i : ℕ) : ℤ) ^ 2 - Pmod m * z) ≤ 3 * (Pmod m : ℤ) := by
  obtain ⟨z, hz1, hz2⟩ := phaseSum_frac hij hjm
  refine ⟨z, ?_, ?_⟩
  · have hP : (0 : ℚ) < Pmod m := by exact_mod_cast Pmod_pos m
    have key := cast_P_mul_phaseSum (m := m) (r j - r i)
    have : (Pmod m : ℚ) ≤ 4 * (2 * (pnum m : ℚ) * ((r j - r i : ℕ) : ℚ) ^ 2 - Pmod m * z) := by
      rw [← key]
      nlinarith
    exact_mod_cast this
  · have hP : (0 : ℚ) < Pmod m := by exact_mod_cast Pmod_pos m
    have key := cast_P_mul_phaseSum (m := m) (r j - r i)
    have : 4 * (2 * (pnum m : ℚ) * ((r j - r i : ℕ) : ℚ) ^ 2 - Pmod m * z) ≤ 3 * (Pmod m : ℚ) := by
      rw [← key]
      nlinarith
    exact_mod_cast this

/-- Pure integer core of the contradiction: the second difference of three phases in the same
level set is small, but `2 p d²` is far from `0` modulo `8 W`. -/
lemma contra_core {W p z q0 q1 q2 a d y e0 e1 e2 : ℤ} (hW : 0 < W)
    (he0 : e0 < W) (he1 : e1 < W) (he2 : e2 < W)
    (E0 : p * a ^ 2 = 8 * W * q0 + (W * y + e0))
    (E1 : p * (a + d) ^ 2 = 8 * W * q1 + (W * y + e1))
    (E2 : p * (a + 2 * d) ^ 2 = 8 * W * q2 + (W * y + e2))
    (h1 : 8 * W ≤ 4 * (2 * p * d ^ 2 - 8 * W * z))
    (h2 : 4 * (2 * p * d ^ 2 - 8 * W * z) ≤ 3 * (8 * W))
    (he0' : 0 ≤ e0) (he1' : 0 ≤ e1) (he2' : 0 ≤ e2) : False := by
  have hu : e0 + e2 - 2 * e1 =
      (2 * p * d ^ 2 - 8 * W * z) + 8 * W * (z - (q0 + q2 - 2 * q1)) := by
    linear_combination (-1 : ℤ) * E0 + (-1 : ℤ) * E2 + (2 : ℤ) * E1
  generalize 2 * p * d ^ 2 - 8 * W * z = w at hu h1 h2
  generalize z - (q0 + q2 - 2 * q1) = c at hu
  rcases le_or_gt 0 c with hc | hc
  · have : 0 ≤ W * c := mul_nonneg hW.le hc
    nlinarith
  · have hc' : c ≤ -1 := by omega
    have : W * c ≤ W * (-1) := mul_le_mul_of_nonneg_left hc' hW.le
    nlinarith

/-- Three terms of an arithmetic progression with difference `r j - r i` cannot all lie in the
same level set of `n ↦ φ(n) / R²`. -/
lemma no_three_ap {m i j y a d : ℕ} (hij : i < j) (hjm : j < m) (hd : d = r j - r i)
    (h0 : phi m a / r m ^ 2 = y) (h1 : phi m (a + d) / r m ^ 2 = y)
    (h2 : phi m (a + 2 * d) / r m ^ 2 = y) : False := by
  obtain ⟨z, hz1, hz2⟩ := phase_middle hij hjm
  rw [← hd] at hz1 hz2
  have hW : 0 < r m ^ 2 := pow_pos (r_pos m) 2
  have hPW : Pmod m = 8 * r m ^ 2 := rfl
  -- decompose `phi` into level and remainder
  have dec : ∀ n : ℕ, phi m n / r m ^ 2 = y →
      ∃ e : ℕ, e < r m ^ 2 ∧ phi m n = r m ^ 2 * y + e := by
    intro n hn
    refine ⟨phi m n % r m ^ 2, Nat.mod_lt _ hW, ?_⟩
    have := Nat.div_add_mod (phi m n) (r m ^ 2)
    rw [hn] at this
    omega
  obtain ⟨e0, he0, hp0⟩ := dec a h0
  obtain ⟨e1, he1, hp1⟩ := dec (a + d) h1
  obtain ⟨e2, he2, hp2⟩ := dec (a + 2 * d) h2
  have q : ∀ n : ℕ, ∃ q : ℕ, pnum m * n ^ 2 = Pmod m * q + phi m n := by
    intro n
    exact ⟨pnum m * n ^ 2 / Pmod m, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨q0, hq0⟩ := q a
  obtain ⟨q1, hq1⟩ := q (a + d)
  obtain ⟨q2, hq2⟩ := q (a + 2 * d)
  -- move everything to `ℤ`
  rw [hp0] at hq0
  rw [hp1] at hq1
  rw [hp2] at hq2
  have hP : (Pmod m : ℤ) = 8 * ((r m : ℤ) ^ 2) := by rw [hPW]; push_cast; ring
  have c0 := congrArg (Nat.cast : ℕ → ℤ) hq0
  have c1 := congrArg (Nat.cast : ℕ → ℤ) hq1
  have c2 := congrArg (Nat.cast : ℕ → ℤ) hq2
  push_cast at c0 c1 c2
  rw [hP] at c0 c1 c2 hz1 hz2
  have hWpos : (0 : ℤ) < (r m : ℤ) ^ 2 := by exact_mod_cast hW
  exact contra_core hWpos (by exact_mod_cast he0) (by exact_mod_cast he1)
    (by exact_mod_cast he2) c0 c1 c2 hz1 hz2 (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _)

/-- The finite-form counterexample with density `1/8`. -/
theorem finite_counterexample (m N₀ : ℕ) :
    ∃ N : ℕ, ∃ A B : Finset ℕ, N₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
      (1 / 8 : ℝ) * (N : ℝ) ≤ (A.card : ℝ) ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff 3 A B := by
  set N' : ℕ := max N₀ (r m) with hN'
  set N : ℕ := 8 * N' with hN
  have hW : 0 < r m ^ 2 := pow_pos (r_pos m) 2
  have hmaps : ∀ n ∈ Finset.Icc 1 N, phi m n / r m ^ 2 ∈ Finset.range 8 := by
    intro n _
    rw [Finset.mem_range]
    apply Nat.div_lt_of_lt_mul
    have : phi m n < Pmod m := Nat.mod_lt _ (Pmod_pos m)
    unfold Pmod at this
    linarith
  obtain ⟨y, -, hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, by simp⟩ (n := N') (by simp [hN])
  set A : Finset ℕ := (Finset.Icc 1 N).filter (fun n => phi m n / r m ^ 2 = y) with hA
  set B : Finset ℕ := (Finset.range m).image r with hB
  refine ⟨N, A, B, ?_, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · have : N₀ ≤ N' := le_max_left _ _
    omega
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk' : r k ≤ r m := r_strictMono.monotone (Finset.mem_range.mp hk).le
    have : r m ≤ N' := le_max_right _ _
    rw [Finset.mem_Icc]
    have := r_pos k
    omega
  · have : (N' : ℝ) ≤ A.card := by exact_mod_cast hcard
    have hN8 : (N : ℝ) = 8 * N' := by rw [hN]; push_cast; ring
    rw [hN8]
    linarith
  · rw [hB, Finset.card_image_of_injective _ r_strictMono.injective, Finset.card_range]
  · rintro ⟨a, d, hd, hAP, b₁, hb₁, b₂, hb₂, hdd⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb₂
    have hlt : r i < r j := by omega
    have hij : i < j := r_strictMono.lt_iff_lt.mp hlt
    have hjm : j < m := Finset.mem_range.mp hj
    have mem : ∀ t : ℕ, t < 3 → phi m (a + t * d) / r m ^ 2 = y := by
      intro t ht
      exact (Finset.mem_filter.mp (hAP t ht)).2
    have h0 := mem 0 (by norm_num)
    have h1 := mem 1 (by norm_num)
    have h2 := mem 2 (by norm_num)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    exact no_three_ap hij hjm hdd h0 h1 h2

end JSP000990

namespace Erdos1185

open JSP000990

/-- Finite form of the negative answer for `k = 3`, with explicit density `δ = 1/8`
(statement verbatim from `formal-conjectures`, `erdos_1185.variants.k_three`). -/
theorem erdos_1185.variants.k_three :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N₀ : ℕ, ∃ N : ℕ, ∃ A B : Finset ℕ,
      N₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
        δ * (N : ℝ) ≤ (A.card : ℝ) ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff 3 A B := by
  refine ⟨1 / 8, by norm_num, fun m _ N₀ => ?_⟩
  exact finite_counterexample m N₀

/-- A longer progression contains a three term progression with the same difference. -/
lemma HasAPWithStepInDiff.three_of_ge {k : ℕ} (hk : 3 ≤ k) {A B : Finset ℕ}
    (h : HasAPWithStepInDiff k A B) : HasAPWithStepInDiff 3 A B := by
  obtain ⟨a, d, hd, hA, b₁, hb₁, b₂, hb₂, hdd⟩ := h
  exact ⟨a, d, hd, fun j hj => hA j (lt_of_lt_of_le hj hk), b₁, hb₁, b₂, hb₂, hdd⟩

/-- The same counterexamples work simultaneously for every `k ≥ 3`. -/
theorem erdos_1185.variants.all_k :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, 1 ≤ m → ∀ N₀ : ℕ, ∃ N : ℕ, ∃ A B : Finset ℕ,
      N₀ ≤ N ∧ A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
        δ * (N : ℝ) ≤ (A.card : ℝ) ∧ m ≤ B.card ∧ ¬ HasAPWithStepInDiff k A B := by
  obtain ⟨δ, hδ, h⟩ := erdos_1185.variants.k_three
  refine ⟨δ, hδ, fun k hk m hm N₀ => ?_⟩
  obtain ⟨N, A, B, h1, h2, h3, h4, h5, h6⟩ := h m hm N₀
  exact ⟨N, A, B, h1, h2, h3, h4, h5, fun hh => h6 (hh.three_of_ge hk)⟩

/-- **Erdos Problem 1185 has a negative answer** (statement verbatim from `formal-conjectures`,
`erdos_1185`): the universal affirmative claim is false. -/
theorem erdos_1185 :
    ¬ (∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 3 ≤ k →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
          δ * (N : ℝ) ≤ (A.card : ℝ) → m ≤ B.card → HasAPWithStepInDiff k A B) := by
  intro H
  obtain ⟨δ, hδ, h⟩ := erdos_1185.variants.k_three
  obtain ⟨m, hm, N₀, hN⟩ := H δ hδ 3 le_rfl
  obtain ⟨N, A, B, h1, h2, h3, h4, h5, h6⟩ := h m hm N₀
  exact h6 (hN N h1 A B h2 h3 h4 h5)

end Erdos1185
