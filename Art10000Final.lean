import Data
import Certificate
import Art10000

namespace Pi10000Cert

/-! ### Abschlussbrücke zwischen P10000 (`Certificate.lean`) und Art10000 (`Art10000.lean`) -/

/-- Umrechnung des echten P10000-Zertifikats
    `(certK : ℝ) ≤ 25 * Real.pi * (10 : ℝ) ^ 10000 ∧ 25 * Real.pi * (10 : ℝ) ^ 10000 < (certK : ℝ) + 1`
    in die von Art10000 erwarteten rationalen Grenzen (ohne Potenz-Expansion von 10^10000). -/
private theorem P10000_to_Art10000_bounds :
    (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
    25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ) := by
  have h := P10000_zertifiziert
  have hD : (0 : ℝ) < (10 : ℝ) ^ 10000 := pow_pos (by norm_num) 10000
  constructor
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    exact (div_le_iff₀ hD).2 h.1
  · have h_nat : (((certK + 1 : ℕ) : ℚ) : ℝ) = (certK : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    rw [Rat.cast_div, h_nat, Rat.cast_pow, Rat.cast_ofNat]
    exact (lt_div_iff₀ hD).2 h.2

/-! ### Unbedingte Haupttheoreme mit dem echten `certK` aus `Data.lean`
    und dem echten `P10000_zertifiziert` aus `Certificate.lean` -/

/-- Konkrete rationale untere Grenze L_A mit dem echten `certK` aus `Data.lean`. -/
def Art10000_final_lowerQ : ℚ := Art10000_lowerQ certK

/-- Konkrete rationale obere Grenze U_A mit dem echten `certK` aus `Data.lean`. -/
def Art10000_final_upperQ : ℚ := Art10000_upperQ certK

/-- Unbedingtes Theorem 1: Rationale Einschließung von π²/6 = ζ(2)
    direkt aus `Data.lean` (`certK`) und `Certificate.lean` (`P10000_zertifiziert`). -/
theorem Art10000_final_rational_bounds :
    (Art10000_final_lowerQ : ℝ) ≤ Real.pi ^ 2 / 6 ∧
    Real.pi ^ 2 / 6 < (Art10000_final_upperQ : ℝ) := by
  unfold Art10000_final_lowerQ Art10000_final_upperQ
  exact Art10000_rational_bounds
    certK
    P10000_to_Art10000_bounds

/-- Unbedingtes Theorem 2: Exakte rationale Intervallbreite Δ_A = U_A - L_A. -/
theorem Art10000_final_interval_width :
    Art10000_final_upperQ - Art10000_final_lowerQ =
      ((2 * certK + 1 : ℕ) : ℚ) / (3750 * (10 : ℚ) ^ 20000) := by
  unfold Art10000_final_lowerQ Art10000_final_upperQ
  exact Art10000_interval_width_concrete certK

/-- Unbedingtes Theorem 3: Scharfe obere Fehlerschranke Δ_A < (419 / 10000) * 10^(-10000). -/
theorem Art10000_final_interval_width_sharp :
    Art10000_final_upperQ - Art10000_final_lowerQ <
      (419 / 10000 : ℚ) * (1 / (10 : ℚ) ^ 10000) := by
  unfold Art10000_final_lowerQ Art10000_final_upperQ
  exact Art10000_interval_width_sharp_concrete
    certK
    P10000_to_Art10000_bounds

/-- Unbedingtes Haupttheorem 4: Zertifizierte Restfehlerschranke für jedes m ≥ 1
    ohne jegliche zusätzliche Zertifikatsannahme. -/
theorem Art10000_final_tail_error (m : ℕ) (hm : 1 ≤ m) :
    0 < (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) ∧
    (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) <
      (Art10000_final_upperQ : ℝ) -
        (Art10000_final_lowerQ : ℝ) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) := by
  unfold Art10000_final_lowerQ Art10000_final_upperQ
  exact A08_art10000_tail_error
    certK
    P10000_to_Art10000_bounds
    m hm

/-! ### Endgültige Axiomprüfung der unbedingten Haupttheoreme -/
#print axioms Art10000_final_rational_bounds
#print axioms Art10000_final_interval_width
#print axioms Art10000_final_interval_width_sharp
#print axioms Art10000_final_tail_error

end Pi10000Cert
