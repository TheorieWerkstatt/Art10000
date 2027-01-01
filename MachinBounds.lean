lemma arctan_scaled_bounds (x scale m : ℕ) (hx : 2 ≤ x) :
    (arctanLowerScaled x scale m : ℝ) ≤ (scale : ℝ) * Real.arctan ((x : ℝ)⁻¹) ∧
    (scale : ℝ) * Real.arctan ((x : ℝ)⁻¹) ≤ (arctanUpperScaled x scale m : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by decide : 0 < 2) hx
  have h_scale_nonneg : (0 : ℝ) ≤ (scale : ℝ) := Nat.cast_nonneg scale
  have h_loop : ∀ k (acc : ℕ),
      (arctanLowerLoop x scale k acc : ℝ) ≤
        (acc : ℝ) + (scale : ℝ) * arctanPartialReal x (2 * k) := by
    intro k
    induction k with
    | zero => intro acc; simp [arctanLowerLoop, arctanPartialReal]
    | succ k ih =>
        intro acc
        simp only [arctanLowerLoop]
        have h_step := ih (acc + (arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1)))
        have h_even := (term_bounds x scale (2 * k) hx_pos).1
        have h_odd  := (term_bounds x scale (2 * k + 1) hx_pos).2
        have h_sum  := arctanPartialReal_add_two x k
        have h_pair_real : 0 ≤ (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
            (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
          apply sub_nonneg.mpr
          apply div_le_div_of_nonneg_left h_scale_nonneg (by positivity)
          apply mul_le_mul (by linarith)
          · exact pow_le_pow_right₀ (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hx)) (by omega)
          · positivity
          · positivity
        have h_pair_le : ((arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1) : ℕ) : ℝ) ≤
            (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
            (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
          by_cases h_ge : arctanTerm x scale (2 * k + 1) + 1 ≤ arctanTerm x scale (2 * k)
          · rw [Nat.cast_sub h_ge]; linarith
          · have h_z : arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1) = 0 :=
              Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le h_ge))
            rw [h_z, Nat.cast_zero]
            exact h_pair_real
        have h_mul_sum : (scale : ℝ) * arctanPartialReal x (2 * (k + 1)) =
            (scale : ℝ) * arctanPartialReal x (2 * k) +
            ((scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
             (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1))) := by
          rw [h_sum]; push_cast; ring
        rw [Nat.cast_add] at h_step
        linarith
  constructor
  · have h1 := h_loop m 0
    simp only [Nat.cast_zero, zero_add] at h1
    have h2 := mul_le_mul_of_nonneg_left (arctan_inv_ge_odd x m hx) h_scale_nonneg
    exact le_trans h1 h2
  · have h_even_last := (term_bounds x scale (2 * m) hx_pos).2
    have h_ind : ∀ k (acc : ℕ),
        (acc : ℝ) + (scale : ℝ) * arctanPartialReal x (2 * k) ≤
          (arctanLowerLoop x scale k acc : ℝ) + (2 * k : ℝ) := by
      intro k
      induction k with
      | zero => intro acc; simp [arctanLowerLoop, arctanPartialReal]
      | succ k ih =>
          intro acc
          simp only [arctanLowerLoop]
          have h_even := (term_bounds x scale (2 * k) hx_pos).2
          have h_odd  := (term_bounds x scale (2 * k + 1) hx_pos).1
          have h_step := ih (acc + (arctanTerm x scale (2 * k) - (arctanTerm x scale (2 * k + 1) + 1)))
          have h_sub  := le_cast_sub_real (arctanTerm x scale (2 * k)) (arctanTerm x scale (2 * k + 1) + 1)
          have h_sum  := arctanPartialReal_add_two x k
          have h_mul_sum : (scale : ℝ) * arctanPartialReal x (2 * (k + 1)) =
              (scale : ℝ) * arctanPartialReal x (2 * k) +
              (scale : ℝ) / ((2 * (2 * k) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k) + 1)) -
              (scale : ℝ) / ((2 * (2 * k + 1) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * k + 1) + 1)) := by
            rw [h_sum]; push_cast; ring
          rw [Nat.cast_add] at h_step ⊢
          rw [h_mul_sum]
          linarith
    have h_diff : (scale : ℝ) * arctanPartialReal x (2 * m) ≤
        (arctanLowerScaled x scale m : ℝ) + (2 * m : ℝ) := by
      simpa [arctanLowerScaled] using h_ind m 0
    have h_succ : arctanPartialReal x (2 * m + 1) =
        arctanPartialReal x (2 * m) +
        1 / ((2 * (2 * m) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * m) + 1)) := by
      rw [arctanPartialReal, Finset.sum_range_succ]
      have h_even_pow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [h_even_pow]
      dsimp [arctanPartialReal]
      push_cast
      ring
    have h_mul_succ : (scale : ℝ) * arctanPartialReal x (2 * m + 1) =
        (scale : ℝ) * arctanPartialReal x (2 * m) +
        (scale : ℝ) / ((2 * (2 * m) + 1 : ℝ) * (x : ℝ) ^ (2 * (2 * m) + 1)) := by
      rw [h_succ]; push_cast; ring
    have h_partial_upper : (scale : ℝ) * arctanPartialReal x (2 * m + 1) ≤
        (arctanUpperScaled x scale m : ℝ) := by
      simp only [arctanUpperScaled]
      linarith
    have h2 := mul_le_mul_of_nonneg_left (arctan_inv_le_even x m hx) h_scale_nonneg
    exact le_trans h2 h_partial_upper
theorem machin_pi_bounds_gen (N_L N_U m1 m2 S_nat : ℕ) (hS : 0 < S_nat)
    (h_low_nat : N_L * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2)
    (h_no_underflow :
      4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 ≤
      16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1)
    (h_high_nat :
      16 * arctanUpperScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanLowerScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 + 10 ^ 10 ≤
      N_U * 10 ^ 10) :
    (((N_L : ℚ) / ((S_nat : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (((N_U : ℚ) / ((S_nat : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  have hS_pos  : (0 : ℝ) < (S_nat : ℝ) := Nat.cast_pos.mpr hS
  have hG_pos  : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  have hB1_pos : (0 : ℝ) < (S_nat : ℝ) * (10 : ℝ) ^ 10 := mul_pos hS_pos hG_pos
  have h5   := arctan_scaled_bounds 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 (by decide)
  have h239 := arctan_scaled_bounds 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 (by decide)
  have h_pi := pi_eq_machin
  have h_scale_eq : (((S_nat * 10 ^ 10) * 10 ^ 10 : ℕ) : ℝ) =
      ((S_nat : ℝ) * (10 : ℝ) ^ 10) * (10 : ℝ) ^ 10 := by
    push_cast; ring
  rw [h_scale_eq] at h5 h239
  constructor
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [div_le_iff₀ hB1_pos]
    have h_sub : (((16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
        4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℕ) : ℝ)) =
        16 * (arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 : ℝ) -
        4 * (arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℝ) := by
      rw [Nat.cast_sub h_no_underflow]
      push_cast
      ring
    have h_in : (N_L : ℝ) * (10 : ℝ) ^ 10 ≤
        (((16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
           4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℕ) : ℝ)) := by
      have h_raw : ((N_L * 10 ^ 10 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr h_low_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h_raw
    have h_lin : (N_L : ℝ) * (10 : ℝ) ^ 10 ≤
        16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) := by
      have h5lo := h5.1
      have h239hi := h239.2
      calc
        (N_L : ℝ) * (10 : ℝ) ^ 10
            ≤ (((16 * arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 -
                4 * arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℕ) : ℝ)) := h_in
        _ = 16 * (arctanLowerScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1 : ℝ) -
            4 * (arctanUpperScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2 : ℝ) := h_sub
        _ ≤ 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
            4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) := by
              linarith [h5lo, h239hi]
    have h_fac : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) =
        (Real.pi * ((S_nat : ℝ) * 10 ^ 10)) * (10 : ℝ) ^ 10 := by
      rw [h_pi]; ring
    rw [h_fac] at h_lin
    exact le_of_mul_le_mul_right h_lin hG_pos
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rw [le_div_iff₀ hB1_pos]
    have h_sub := le_cast_sub_real
      (16 * arctanUpperScaled 5 ((S_nat * 10 ^ 10) * 10 ^ 10) m1)
      (4 * arctanLowerScaled 239 ((S_nat * 10 ^ 10) * 10 ^ 10) m2)
    have h_in : _ ≤ ((N_U * 10 ^ 10 : ℕ) : ℝ) := Nat.cast_le.mpr h_high_nat
    push_cast at h_in h_sub
    have h_lin : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) ≤ (N_U : ℝ) * (10 : ℝ) ^ 10 := by
      linarith
    have h_fac : 16 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 5⁻¹) -
        4 * (((S_nat : ℝ) * 10 ^ 10) * 10 ^ 10 * Real.arctan 239⁻¹) =
        (Real.pi * ((S_nat : ℝ) * 10 ^ 10)) * (10 : ℝ) ^ 10 := by
      rw [h_pi]; ring
    rw [h_fac] at h_lin
    exact le_of_mul_le_mul_right h_lin hG_pos

/-- Spezialfall der allgemeinen Machin-Schranke mit zehn Schutzstellen. -/
theorem machin_pi_bounds (S : ℕ) (hS : 0 < S)
    (N_L N_U m1 m2 : ℕ)
    (h_low_nat : N_L * 10 ^ 10 ≤
      16 * arctanLowerScaled 5 ((S * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanUpperScaled 239 ((S * 10 ^ 10) * 10 ^ 10) m2)
    (h_no_underflow :
      4 * arctanUpperScaled 239 ((S * 10 ^ 10) * 10 ^ 10) m2 ≤
      16 * arctanLowerScaled 5 ((S * 10 ^ 10) * 10 ^ 10) m1)
    (h_high_nat :
      16 * arctanUpperScaled 5 ((S * 10 ^ 10) * 10 ^ 10) m1 -
      4 * arctanLowerScaled 239 ((S * 10 ^ 10) * 10 ^ 10) m2 + 10 ^ 10 ≤
      N_U * 10 ^ 10) :
    (((N_L : ℚ) / ((S : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) ≤ Real.pi ∧
    Real.pi ≤ (((N_U : ℚ) / ((S : ℚ) * (10 : ℚ) ^ 10) : ℚ) : ℝ) := by
  exact machin_pi_bounds_gen N_L N_U m1 m2 S hS
    h_low_nat h_no_underflow h_high_nat

end Pi10000Cert
