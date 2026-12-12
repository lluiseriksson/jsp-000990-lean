import JSP000990.Scales

/-!
# The multi-scale quadratic phase

For `i < j` put `D = r j - r i`.  We study the rational number
`phaseSum m D = ∑_{k < m} D² / (4 (r k)²)` and show that, for `j < m`, its fractional part lies
in `[1/4, 3/4]`.  Intuitively the scale `k = i` contributes exactly `1/4` modulo `1`, the scale
`k = j` contributes slightly less than `1/4`, scales below `i` and between `i` and `j` contribute
integers (plus negligible positive errors), and scales above `j` contribute negligible amounts.
-/

namespace JSP000990

/-- Per scale decomposition into an integer part and a controlled remainder. -/
lemma term_decomp {i j : ℕ} (hij : i < j) (k : ℕ) :
    ∃ n : ℤ, 0 ≤ ((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) - n ∧
      ((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) - n ≤
        (if k = i ∨ k = j then (1 / 4 : ℚ) else 0) + 1 / (32 * (r k : ℚ)) ∧
      (k = i → ((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) - n = 1 / 4) ∧
      (k = j → (1 / 5 : ℚ) ≤ ((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) - n) := by
  have hD : ((r j - r i : ℕ) : ℚ) = (r j : ℚ) - r i := by
    rw [Nat.cast_sub (r_strictMono hij).le]
  rw [hD]
  have hck : (0 : ℚ) < r k := by exact_mod_cast r_pos k
  have hai : (0 : ℚ) < r i := by exact_mod_cast r_pos i
  have hlt : (r i : ℚ) < r j := by exact_mod_cast r_strictMono hij
  have hpos_tail : (0 : ℚ) ≤ 1 / (32 * (r k : ℚ)) := by positivity
  rcases lt_trichotomy k i with hk | hk | hk
  · -- below `i`
    have h1 : k ≠ i := hk.ne
    have h2 : k ≠ j := (hk.trans hij).ne
    obtain ⟨u, hu⟩ := r_sq_dvd hk
    obtain ⟨v, hv⟩ := r_sq_dvd (hk.trans hij)
    have hu' : (r i : ℚ) = 8 * (r k : ℚ) ^ 2 * u := by exact_mod_cast hu
    have hv' : (r j : ℚ) = 8 * (r k : ℚ) ^ 2 * v := by exact_mod_cast hv
    have e : ((r j : ℚ) - r i) ^ 2 / (4 * (r k : ℚ) ^ 2) =
        (((16 * (r k : ℤ) ^ 2 * ((v : ℤ) - u) ^ 2 : ℤ)) : ℚ) := by
      rw [hu', hv']; push_cast; field_simp; ring
    refine ⟨16 * (r k : ℤ) ^ 2 * ((v : ℤ) - u) ^ 2, ?_⟩
    rw [e, sub_self]
    refine ⟨le_rfl, ?_, fun h => absurd h h1, fun h => absurd h h2⟩
    have hif : (if k = i ∨ k = j then (1 / 4 : ℚ) else 0) = 0 := by simp [h1, h2]
    rw [hif]
    linarith
  · -- the scale `k = i`
    subst hk
    have h2 : k ≠ j := hij.ne
    obtain ⟨v, hv⟩ := r_sq_dvd hij
    have hv' : (r j : ℚ) = 8 * (r k : ℚ) ^ 2 * v := by exact_mod_cast hv
    have e : ((r j : ℚ) - r k) ^ 2 / (4 * (r k : ℚ) ^ 2) =
        (((16 * (r k : ℤ) ^ 2 * (v : ℤ) ^ 2 - 4 * (r k : ℤ) * v : ℤ)) : ℚ) + 1 / 4 := by
      rw [hv']; push_cast; field_simp; ring
    refine ⟨16 * (r k : ℤ) ^ 2 * (v : ℤ) ^ 2 - 4 * (r k : ℤ) * v, ?_⟩
    rw [e, add_sub_cancel_left]
    refine ⟨by norm_num, ?_, fun _ => rfl, fun h => absurd h h2⟩
    have hif : (if k = k ∨ k = j then (1 / 4 : ℚ) else 0) = 1 / 4 := by simp
    rw [hif]
    linarith
  · by_cases hkj : k < j
    · -- strictly between `i` and `j`
      have h1 : k ≠ i := hk.ne'
      have h2 : k ≠ j := hkj.ne
      obtain ⟨g, hg⟩ := r_sq_dvd hkj
      have hg' : (r j : ℚ) = 8 * (r k : ℚ) ^ 2 * g := by exact_mod_cast hg
      have hge : 8 * r i ^ 2 ≤ r k := r_ge_sq hk
      have hge' : 8 * (r i : ℚ) ^ 2 ≤ r k := by exact_mod_cast hge
      have e : ((r j : ℚ) - r i) ^ 2 / (4 * (r k : ℚ) ^ 2) =
          (((16 * (r k : ℤ) ^ 2 * (g : ℤ) ^ 2 - 4 * (g : ℤ) * (r i : ℤ) : ℤ)) : ℚ) +
            (r i : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) := by
        rw [hg']; push_cast; field_simp; ring
      refine ⟨16 * (r k : ℤ) ^ 2 * (g : ℤ) ^ 2 - 4 * (g : ℤ) * (r i : ℤ), ?_⟩
      rw [e, add_sub_cancel_left]
      refine ⟨by positivity, ?_, fun h => absurd h h1, fun h => absurd h h2⟩
      have hif : (if k = i ∨ k = j then (1 / 4 : ℚ) else 0) = 0 := by simp [h1, h2]
      rw [hif, zero_add]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (r i : ℚ)]
    · rcases eq_or_lt_of_le (not_lt.mp hkj) with hkj' | hkj'
      · -- the scale `k = j`
        obtain rfl : j = k := hkj'
        have h1 : j ≠ i := hij.ne'
        have h64 : 64 * r i ≤ r j := by
          have h3 := r_succ_ge i
          have h4 : r (i + 1) ≤ r j := r_strictMono.monotone (Nat.succ_le_of_lt hij)
          omega
        have h64' : 64 * (r i : ℚ) ≤ r j := by exact_mod_cast h64
        refine ⟨0, ?_⟩
        rw [Int.cast_zero, sub_zero]
        refine ⟨by positivity, ?_, fun h => absurd h h1, fun _ => ?_⟩
        · have hif : (if j = i ∨ j = j then (1 / 4 : ℚ) else 0) = 1 / 4 := by simp
          rw [hif]
          have : ((r j : ℚ) - r i) ^ 2 / (4 * (r j : ℚ) ^ 2) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        · rw [le_div_iff₀ (by positivity)]
          nlinarith
      · -- above `j`
        have h1 : k ≠ i := by omega
        have h2 : k ≠ j := by omega
        have hge : 8 * r j ^ 2 ≤ r k := r_ge_sq hkj'
        have hge' : 8 * (r j : ℚ) ^ 2 ≤ r k := by exact_mod_cast hge
        refine ⟨0, ?_⟩
        simp only [Int.cast_zero, sub_zero]
        refine ⟨by positivity, ?_, fun h => absurd h h1, fun h => absurd h h2⟩
        have hif : (if k = i ∨ k = j then (1 / 4 : ℚ) else 0) = 0 := by simp [h1, h2]
        rw [hif, zero_add]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : ((r j : ℚ) - r i) ^ 2 ≤ (r j : ℚ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq hck.le, mul_le_mul_of_nonneg_left hge' hck.le]

/-- The rational phase sum. -/
def phaseSum (m D : ℕ) : ℚ := ∑ k ∈ Finset.range m, (D : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2)

lemma geom_half (m : ℕ) : ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k ≤ 2 := by
  have h : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k = 2 - 2 * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h m]
  have : (0 : ℚ) ≤ (1 / 2) ^ m := by positivity
  linarith

lemma sum_tail_le (m : ℕ) : ∑ k ∈ Finset.range m, 1 / (32 * (r k : ℚ)) ≤ 1 / 16 := by
  have h : ∀ k ∈ Finset.range m, 1 / (32 * (r k : ℚ)) ≤ (1 / 32) * (1 / 2 : ℚ) ^ k := by
    intro k _
    have h2 : (2 : ℚ) ^ k ≤ r k := by exact_mod_cast two_pow_le_r k
    have hp : (0 : ℚ) < 2 ^ k := by positivity
    have h3 : 1 / (r k : ℚ) ≤ 1 / 2 ^ k := one_div_le_one_div_of_le hp h2
    calc 1 / (32 * (r k : ℚ)) = (1 / 32) * (1 / (r k : ℚ)) := (one_div_mul_one_div _ _).symm
      _ ≤ (1 / 32) * (1 / 2 : ℚ) ^ k := by
          rw [one_div_pow]
          exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  calc ∑ k ∈ Finset.range m, 1 / (32 * (r k : ℚ))
      ≤ ∑ k ∈ Finset.range m, (1 / 32) * (1 / 2 : ℚ) ^ k := Finset.sum_le_sum h
    _ = (1 / 32) * ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k := by rw [Finset.mul_sum]
    _ ≤ (1 / 32) * 2 := by
        apply mul_le_mul_of_nonneg_left (geom_half m) (by norm_num)
    _ = 1 / 16 := by norm_num

/-- For `i < j < m` the fractional part of `phaseSum m (r j - r i)` lies in `[1/4, 3/4]`. -/
theorem phaseSum_frac {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    ∃ z : ℤ, (1 / 4 : ℚ) ≤ phaseSum m (r j - r i) - z ∧
      phaseSum m (r j - r i) - z ≤ 3 / 4 := by
  have h := term_decomp hij
  choose n hn using h
  refine ⟨∑ k ∈ Finset.range m, n k, ?_⟩
  have hsum : phaseSum m (r j - r i) - ((∑ k ∈ Finset.range m, n k : ℤ) : ℚ) =
      ∑ k ∈ Finset.range m,
        (((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r k : ℚ) ^ 2) - n k) := by
    unfold phaseSum
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [hsum]
  have him : i ∈ Finset.range m := Finset.mem_range.mpr (hij.trans hjm)
  have hjm' : j ∈ Finset.range m := Finset.mem_range.mpr hjm
  constructor
  · calc (1 / 4 : ℚ) = ((r j - r i : ℕ) : ℚ) ^ 2 / (4 * (r i : ℚ) ^ 2) - n i :=
          ((hn i).2.2.1 rfl).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k => ((r j - r i : ℕ) : ℚ) ^ 2 /
            (4 * (r k : ℚ) ^ 2) - n k) (fun k _ => (hn k).1) him
  · calc _ ≤ ∑ k ∈ Finset.range m,
          (((if k = i then (1 / 4 : ℚ) else 0) + (if k = j then (1 / 4 : ℚ) else 0)) +
            1 / (32 * (r k : ℚ))) := by
          apply Finset.sum_le_sum
          intro k _
          refine (hn k).2.1.trans ?_
          by_cases h1 : k = i
          · subst h1
            simp [hij.ne]
          · by_cases h2 : k = j
            · subst h2
              simp [h1]
            · simp [h1, h2]
      _ = 1 / 2 + ∑ k ∈ Finset.range m, 1 / (32 * (r k : ℚ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq', him, hjm']
          norm_num
      _ ≤ 3 / 4 := by
          have := sum_tail_le m
          linarith

end JSP000990
