import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import MachinBounds

namespace Pi10000Cert

/-- Hilfslemma: Exponentenzerlegung 10^20000 = (10^10000)^2 ohne Auswertung der Zehnerpotenz. -/
theorem ten_pow_20000_eq : (10 : ℚ) ^ 20000 = ((10 : ℚ) ^ 10000) ^ 2 := by
  rw [← pow_mul]

/-- A03.1: Strikte Positivität der unteren 25π-Schranke aus certK > 0. -/
theorem A03_twentyfive_pi_lower_pos (certK : ℕ) (hK_pos : 0 < certK) :
    (0 : ℝ) < (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) := by
  have h1 : (0 : ℚ) < (certK : ℚ) / (10 : ℚ) ^ 10000 :=
    div_pos (Nat.cast_pos.2 hK_pos) (pow_pos (by norm_num) 10000)
  exact Rat.cast_pos.mpr h1

/-- A03.2: Direkte Einschließung von 25π in rationalen Grenzen aus certK. -/
theorem A03_twentyfive_pi_bounds (certK : ℕ)
    (h_25pi :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
    25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ) :=
  h_25pi

/-- A04.1: Quadratische Monotonie-Einschließung für π²/6 = (25π)² / 3750. -/
theorem A04_pi_sq_div_six_from_twentyfive_pi
    (certK : ℕ)
    (h_25pi :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    ((((certK : ℚ) ^ 2 / (3750 * (10 : ℚ) ^ 20000) : ℚ)) : ℝ) ≤ Real.pi ^ 2 / 6 ∧
    Real.pi ^ 2 / 6 <
      (((((certK + 1 : ℕ) : ℚ) ^ 2 / (3750 * (10 : ℚ) ^ 20000) : ℚ)) : ℝ) := by
  have hDq_pos : (0 : ℚ) < (10 : ℚ) ^ 10000 := pow_pos (by norm_num) 10000
  rw [ten_pow_20000_eq]
  generalize (10 : ℚ) ^ 10000 = Dq at hDq_pos h_25pi ⊢
  have hD_pos : (0 : ℝ) < (Dq : ℝ) := Rat.cast_pos.mpr hDq_pos
  rcases h_25pi with ⟨h_low, h_up⟩
  rw [Rat.cast_div, Rat.cast_natCast] at h_low
  rw [Rat.cast_div, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h_up
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  rw [Rat.cast_div, Rat.cast_pow, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  generalize (Dq : ℝ) = D at hD_pos h_low h_up ⊢
  have h_low_nonneg : 0 ≤ (certK : ℝ) / D := div_nonneg (Nat.cast_nonneg certK) hD_pos.le
  have h_25pi_nonneg : 0 ≤ 25 * Real.pi := le_trans h_low_nonneg h_low
  have h_up_pos : 0 < ((certK : ℝ) + 1) / D := lt_of_le_of_lt h_25pi_nonneg h_up
  have h_sq_low : ((certK : ℝ) / D) ^ 2 ≤ (25 * Real.pi) ^ 2 := by
    nlinarith [h_low, h_low_nonneg, h_25pi_nonneg]
  have h_sq_high : (25 * Real.pi) ^ 2 < (((certK : ℝ) + 1) / D) ^ 2 := by
    nlinarith [h_up, h_25pi_nonneg, h_up_pos]
  constructor
  · have h_div_le : ((certK : ℝ) / D) ^ 2 / 3750 ≤ (25 * Real.pi) ^ 2 / 3750 := by
      gcongr
    have h_lhs : (certK : ℝ) ^ 2 / (3750 * D ^ 2) = ((certK : ℝ) / D) ^ 2 / 3750 := by
      rw [div_pow]; ring
    have h_rhs : Real.pi ^ 2 / 6 = (25 * Real.pi) ^ 2 / 3750 := by ring
    linarith
  · have h_div_lt : (25 * Real.pi) ^ 2 / 3750 < (((certK : ℝ) + 1) / D) ^ 2 / 3750 := by
      gcongr
    have h_lhs : Real.pi ^ 2 / 6 = (25 * Real.pi) ^ 2 / 3750 := by ring
    have h_rhs : ((certK : ℝ) + 1) ^ 2 / (3750 * D ^ 2) = (((certK : ℝ) + 1) / D) ^ 2 / 3750 := by
      rw [div_pow]; ring
    linarith

/-- A05.1: Exakte rationale untere Grenze L_A für ζ(2) = π²/6. -/
def Art10000_lowerQ_of (certK : ℕ) : ℚ :=
  (certK : ℚ) ^ 2 / (3750 * (10 : ℚ) ^ 20000)

/-- A05.2: Exakte rationale obere Grenze U_A für ζ(2) = π²/6. -/
def Art10000_upperQ_of (certK : ℕ) : ℚ :=
  ((certK + 1 : ℕ) : ℚ) ^ 2 / (3750 * (10 : ℚ) ^ 20000)

/-- A05.3: Zertifizierte rationale Intervallgrenzen (A08-konform mit ≤ und <). -/
theorem Art10000_rational_bounds_of
    (certK : ℕ)
    (h_25pi :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    (Art10000_lowerQ_of certK : ℝ) ≤ Real.pi ^ 2 / 6 ∧
    Real.pi ^ 2 / 6 < (Art10000_upperQ_of certK : ℝ) := by
  unfold Art10000_lowerQ_of Art10000_upperQ_of
  exact A04_pi_sq_div_six_from_twentyfive_pi certK h_25pi

/-- A05.4: Exakte rationale Intervallbreite Δ_A = U_A - L_A = (2*certK + 1) / (3750 * 10^20000). -/
theorem Art10000_interval_width_exact (certK : ℕ) :
    Art10000_upperQ_of certK - Art10000_lowerQ_of certK =
      ((2 * certK + 1 : ℕ) : ℚ) / (3750 * (10 : ℚ) ^ 20000) := by
  unfold Art10000_upperQ_of Art10000_lowerQ_of
  rw [← sub_div]
  congr 1
  push_cast
  ring

/-- A05.5: Korollar zur scharfen oberen Fehlerschranke Δ_A < (419 / 10000) * 10^(-10000). -/
theorem Art10000_interval_width_sharp_bound (certK : ℕ)
    (hK_bound : (2 * (certK : ℚ) + 1) / (10 : ℚ) ^ 10000 < 1571 / 10) :
    Art10000_upperQ_of certK - Art10000_lowerQ_of certK <
      (419 / 10000 : ℚ) * (1 / (10 : ℚ) ^ 10000) := by
  rw [Art10000_interval_width_exact, ten_pow_20000_eq]
  have hDq_pos : (0 : ℚ) < (10 : ℚ) ^ 10000 := pow_pos (by norm_num) 10000
  generalize (10 : ℚ) ^ 10000 = Dq at hDq_pos hK_bound ⊢
  have h_split :
      ((2 * certK + 1 : ℕ) : ℚ) / (3750 * Dq ^ 2) =
      (((2 * (certK : ℚ) + 1) / Dq) / 3750) * (1 / Dq) := by
    push_cast
    ring
  rw [h_split]
  have h_pos10 : 0 < 1 / Dq := one_div_pos.2 hDq_pos
  refine mul_lt_mul_of_pos_right ?_ h_pos10
  linarith
open Complex Finset

/-- A07.2a: De-Moivre-Entwicklung von sin((2m+1)θ) nach Potenzen von cos θ und sin θ. -/
theorem sin_odd_mul_eq (m : ℕ) (θ : ℝ) :
    Real.sin ((2 * m + 1 : ℕ) * θ) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ) *
          Real.cos θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
  have h_emoivre : ((Real.cos θ + Real.sin θ * I) ^ (2 * m + 1)).im =
      Real.sin ((2 * m + 1 : ℕ) * θ) := by
    have h1 : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I = Complex.exp (θ * I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [h1, ← Complex.exp_nat_mul]
    have h2 : ((2 * m + 1 : ℕ) : ℂ) * (θ * I) = (((2 * m + 1 : ℕ) * θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h2, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, mul_zero, mul_one, zero_add, add_zero]
  rw [← h_emoivre, add_pow]
  simp only [Complex.im_sum]
  rw [← Finset.sum_range_reflect]
  have h_clean_refl :
      ∑ j ∈ Finset.range (2 * m + 2),
        ((Real.cos θ : ℂ) ^ (2 * m + 2 - 1 - j) *
          ((Real.sin θ : ℂ) * I) ^ (2 * m + 1 - (2 * m + 2 - 1 - j)) *
          (Nat.choose (2 * m + 1) (2 * m + 2 - 1 - j) : ℂ)).im =
      ∑ x ∈ Finset.range (2 * m + 2),
        ((Real.cos θ : ℂ) ^ (2 * m + 1 - x) * ((Real.sin θ : ℂ) * I) ^ x *
          (Nat.choose (2 * m + 1) (2 * m + 1 - x) : ℂ)).im := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have h1 : 2 * m + 2 - 1 - x = 2 * m + 1 - x := by omega
    have h2 : 2 * m + 1 - (2 * m + 1 - x) = x := by omega
    rw [h1, h2]
  rw [h_clean_refl]
  have h_even_odd : ∀ x ∈ Finset.range (2 * m + 2),
      ((Real.cos θ : ℂ) ^ (2 * m + 1 - x) * ((Real.sin θ : ℂ) * I) ^ x *
        (Nat.choose (2 * m + 1) (2 * m + 1 - x) : ℂ)).im =
      if Even x then 0
      else (-1 : ℝ) ^ (x / 2) * (Nat.choose (2 * m + 1) x : ℝ) *
        Real.cos θ ^ (2 * (m - x / 2)) * Real.sin θ ^ x := by
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Nat.choose_symm (by omega), mul_pow]
    have h_real_prod : ((Real.cos θ : ℂ) ^ (2 * m + 1 - x) * (Real.sin θ : ℂ) ^ x *
        (Nat.choose (2 * m + 1) x : ℂ)) =
        ((Real.cos θ ^ (2 * m + 1 - x) * Real.sin θ ^ x *
          (Nat.choose (2 * m + 1) x : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have h_rearr : (Real.cos θ : ℂ) ^ (2 * m + 1 - x) * ((Real.sin θ : ℂ) ^ x * I ^ x) *
        (Nat.choose (2 * m + 1) x : ℂ) =
        ((Real.cos θ ^ (2 * m + 1 - x) * Real.sin θ ^ x *
          (Nat.choose (2 * m + 1) x : ℝ) : ℝ) : ℂ) * I ^ x := by
      rw [← h_real_prod]; ring
    rw [h_rearr, Complex.im_ofReal_mul]
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · have hI_even : (I ^ (2 * k)).im = 0 := by
        rw [pow_mul, Complex.I_sq]
        norm_cast
      have hev : Even (2 * k) := ⟨k, by ring⟩
      simp [hev, hI_even]
    · have hI_odd : (I ^ (2 * k + 1)).im = (-1 : ℝ) ^ k := by
        rw [pow_add, pow_mul, Complex.I_sq, pow_one, Complex.mul_im, Complex.I_re, Complex.I_im]
        norm_cast
        simp
      have hodd : ¬Even (2 * k + 1) := by simp
      have h_half : (2 * k + 1) / 2 = k := by omega
      have h_sub : 2 * m + 1 - (2 * k + 1) = 2 * (m - k) := by omega
      simp only [hodd, ↓reduceIte, hI_odd, h_half, h_sub]
      ring
  rw [Finset.sum_congr rfl h_even_odd]
  have h_pair : ∀ n : ℕ,
      ∑ x ∈ Finset.range (2 * n),
        (if Even x then (0 : ℝ)
         else (-1 : ℝ) ^ (x / 2) * (Nat.choose (2 * m + 1) x : ℝ) *
           Real.cos θ ^ (2 * (m - x / 2)) * Real.sin θ ^ x) =
      ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ) *
          Real.cos θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ d ih =>
      rw [show 2 * (d + 1) = 2 * d + 2 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hev : Even (2 * d) := ⟨d, by ring⟩
      have hodd : ¬Even (2 * d + 1) := by simp
      have h_div : (2 * d + 1) / 2 = d := by omega
      simp only [hev, ↓reduceIte, hodd, h_div, add_zero]
  have h_idx : 2 * m + 2 = 2 * (m + 1) := by ring
  rw [h_idx]
  exact h_pair (m + 1)
/-- A07.2b-1: Die Stützstellen u_k = cot²(kπ/(2m+1)) sind auf [1, m] paarweise verschieden. -/
theorem cot_sq_inj_on_Icc (m : ℕ) :
    Set.InjOn
      (fun k : ℕ =>
        (Real.cos (k * Real.pi / (2 * m + 1)) /
         Real.sin (k * Real.pi / (2 * m + 1))) ^ 2)
      (Finset.Icc 1 m) := by
  let u : ℕ → ℝ := fun k =>
    (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2
  change Set.InjOn u (Finset.Icc 1 m)
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  suffices h_le : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ m → u y < u x by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso; linarith [h_le a b ha.1 hlt hb.2]
    · rfl
    · exfalso; linarith [h_le b a hb.1 hgt ha.2]
  intro x y hx hxy hym
  have h2m1_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  let θx := (x : ℝ) * Real.pi / (2 * m + 1)
  let θy := (y : ℝ) * Real.pi / (2 * m + 1)
  have hθx0 : 0 < θx := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    dsimp only [θx]; positivity
  have hθy_pi : θy < Real.pi / 2 := by
    dsimp only [θy]
    rw [div_lt_div_iff₀ h2m1_pos (by norm_num)]
    have : (y : ℝ) ≤ m := by exact_mod_cast hym
    nlinarith [Real.pi_pos]
  have hθ_lt : θx < θy := by
    dsimp only [θx, θy]
    gcongr
  have hsinx : 0 < Real.sin θx := Real.sin_pos_of_pos_of_lt_pi hθx0 (by linarith)
  have hsiny : 0 < Real.sin θy := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosx : 0 < Real.cos θx := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosy : 0 < Real.cos θy := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθy_pi⟩
  have hcos_lt : Real.cos θy < Real.cos θx :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθx0.le (by linarith) hθ_lt
  have hsin_lt : Real.sin θx < Real.sin θy := by
    rw [← Real.cos_pi_div_two_sub θx, ← Real.cos_pi_div_two_sub θy]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcot_lt : Real.cos θy / Real.sin θy < Real.cos θx / Real.sin θx := by
    rw [div_lt_div_iff₀ hsiny hsinx]
    nlinarith
  dsimp only [u]
  change (Real.cos θy / Real.sin θy) ^ 2 < (Real.cos θx / Real.sin θx) ^ 2
  exact sq_lt_sq.2 (by
    rw [abs_of_pos (div_pos hcosy hsiny), abs_of_pos (div_pos hcosx hsinx)]
    exact hcot_lt)

open Polynomial

/-- A07.2b-2a: Zweithöchster Koeffizient des Linearfaktor-Produkts. -/
theorem vieta_prod_coeff (u : ℕ → ℝ) (s : Finset ℕ) (hs : s.Nonempty) :
    (∏ k ∈ s, (X - C (u k))).coeff (s.card - 1) = - ∑ k ∈ s, u k := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.prod_insert ha, Finset.card_insert_eq_ite, if_neg ha, Nat.add_sub_cancel,
          Finset.sum_insert ha]
      have h_sub : (X - C (u a)) * ∏ k ∈ t, (X - C (u k)) =
          X * (∏ k ∈ t, (X - C (u k))) - C (u a) * (∏ k ∈ t, (X - C (u k))) := by ring
      rw [h_sub, coeff_sub, coeff_C_mul]
      have ht_monic : (∏ k ∈ t, (X - C (u k))).Monic :=
        Polynomial.monic_prod_of_monic t (fun k => X - C (u k))
          (fun k _ => Polynomial.monic_X_sub_C (u k))
      have ht_deg : (∏ k ∈ t, (X - C (u k))).natDegree = t.card := by
        rw [Polynomial.natDegree_prod_of_monic t (fun k => X - C (u k))
          (fun k _ => Polynomial.monic_X_sub_C (u k))]
        simp
      have h_card_pos : 1 ≤ t.card := Finset.Nonempty.card_pos ht
      have h_split_idx : t.card = (t.card - 1) + 1 := by omega
      conv_lhs => arg 1; rw [h_split_idx, coeff_X_mul]
      rw [ih ht, ← ht_deg, ht_monic.coeff_natDegree]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp
/-- A07.2b-2b: Faktorisierung des Kotangens-Polynoms Q(X) für m ≥ 1. -/
theorem cot_sq_polynomial_factored (m : ℕ) (hm_pos : 0 < m) :
    (∑ j ∈ Finset.range (m + 1),
      C ((-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ)) * X ^ (m - j)) =
    C (2 * (m : ℝ) + 1) *
      ∏ k ∈ Finset.Icc 1 m,
        (X - C ((Real.cos (k * Real.pi / (2 * m + 1)) /
                 Real.sin (k * Real.pi / (2 * m + 1))) ^ 2)) := by
  have h_sum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (d : ℕ),
      (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
    intro s f d
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha _ => simp [Finset.sum_insert ha]
  have h_sum_eval : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (x : ℝ),
      (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]
  let Q : ℝ[X] := ∑ j ∈ Finset.range (m + 1),
    C ((-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ)) * X ^ (m - j)
  have hQ_coeff : ∀ d : ℕ, d ≤ m →
      Q.coeff d = (-1 : ℝ) ^ (m - d) * (Nat.choose (2 * m + 1) (2 * (m - d) + 1) : ℝ) := by
    intro d hd
    dsimp only [Q]
    rw [h_sum_coeff, Finset.sum_eq_single (m - d)]
    · rw [coeff_C_mul, coeff_X_pow]
      have h_eq : m - (m - d) = d := Nat.sub_sub_self hd
      simp [h_eq]
    · intro b hb _
      rw [Finset.mem_range] at hb
      rw [coeff_C_mul, coeff_X_pow]
      have h_ne_pow : d ≠ m - b := by omega
      simp [h_ne_pow]
    · intro h_not
      rw [Finset.mem_range] at h_not
      omega
  have hQ_coeff_gt : ∀ d : ℕ, m < d → Q.coeff d = 0 := by
    intro d hd
    dsimp only [Q]
    rw [h_sum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [coeff_C_mul, coeff_X_pow]
    have h_ne_pow : d ≠ m - b := by omega
    simp [h_ne_pow]
  have hQ_deg : Q.natDegree = m := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 hQ_coeff_gt) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [hQ_coeff m le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add, Nat.choose_one_right]
    positivity
  have hQ_lead : Q.leadingCoeff = (2 * m + 1 : ℝ) := by
    rw [leadingCoeff, hQ_deg, hQ_coeff m le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add, Nat.choose_one_right]
    push_cast
    rfl
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hQ_lead
    linarith [show (0 : ℝ) < 2 * m + 1 by positivity]
  let u : ℕ → ℝ := fun k =>
    (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2
  have h_roots : ∀ k ∈ Finset.Icc 1 m, Q.IsRoot (u k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let θ := (k : ℝ) * Real.pi / (2 * m + 1)
    have h2m1_pos : (0 : ℝ) < 2 * m + 1 := by positivity
    have hθ0 : 0 < θ := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      dsimp only [θ]; positivity
    have hθpi : θ < Real.pi / 2 := by
      dsimp only [θ]
      rw [div_lt_div_iff₀ h2m1_pos (by norm_num)]
      have : (k : ℝ) ≤ m := by exact_mod_cast hk.2
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    have h_sin_zero : Real.sin ((2 * m + 1 : ℕ) * θ) = 0 := by
      have h_eq : ((2 * m + 1 : ℕ) : ℝ) * θ = (k : ℝ) * Real.pi := by
        dsimp only [θ]; push_cast; field_simp [h2m1_pos.ne']
      rw [h_eq, Real.sin_nat_mul_pi]
    rw [sin_odd_mul_eq] at h_sin_zero
    rw [IsRoot]
    dsimp only [Q]
    rw [h_sum_eval]
    have h_mul_sin : Real.sin θ ^ (2 * m + 1) *
        ∑ j ∈ Finset.range (m + 1),
          (C ((-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ)) * X ^ (m - j)).eval (u k) = 0 := by
      rw [Finset.mul_sum, ← h_sin_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [eval_mul, eval_C, eval_pow, eval_X, u]
      change Real.sin θ ^ (2 * m + 1) *
        ((-1 : ℝ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℝ) *
          ((Real.cos θ / Real.sin θ) ^ 2) ^ (m - j)) = _
      have h_pow_split : Real.sin θ ^ (2 * m + 1) =
          Real.sin θ ^ (2 * (m - j)) * Real.sin θ ^ (2 * j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [h_pow_split, ← pow_mul, div_pow]
      field_simp [hsin_ne]
      ring
    exact (mul_eq_zero.1 h_mul_sin).resolve_left (pow_ne_zero _ hsin_ne)
  have h_inj : Set.InjOn u (Finset.Icc 1 m) := cot_sq_inj_on_Icc m
  have h_coprime : ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b →
      IsCoprime (X - C (u a)) (X - C (u b)) := by
    intro a ha b hb hab
    have hne : u b - u a ≠ 0 := sub_ne_zero.2 fun h_eq => hab (h_inj ha hb h_eq.symm)
    refine ⟨C ((u b - u a)⁻¹), -C ((u b - u a)⁻¹), ?_⟩
    calc
      C ((u b - u a)⁻¹) * (X - C (u a)) + -C ((u b - u a)⁻¹) * (X - C (u b))
        = C ((u b - u a)⁻¹) * (C (u b) - C (u a)) := by ring
      _ = C ((u b - u a)⁻¹ * (u b - u a)) := by rw [← Polynomial.C_sub, ← Polynomial.C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne, Polynomial.C_1]
  have h_prod_dvd : (∏ k ∈ Finset.Icc 1 m, (X - C (u k))) ∣ Q := by
    refine Finset.prod_dvd_of_coprime h_coprime ?_
    intro k hk
    exact Polynomial.dvd_iff_isRoot.2 (h_roots k hk)
  rcases h_prod_dvd with ⟨R, hQR⟩
  have h_prod_monic : (∏ k ∈ Finset.Icc 1 m, (X - C (u k))).Monic :=
    Polynomial.monic_prod_of_monic (Finset.Icc 1 m) (fun k => X - C (u k))
      (fun k _ => Polynomial.monic_X_sub_C (u k))
  have h_prod_deg : (∏ k ∈ Finset.Icc 1 m, (X - C (u k))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic (Finset.Icc 1 m) (fun k => X - C (u k))
      (fun k _ => Polynomial.monic_X_sub_C (u k))]
    simp [Nat.card_Icc]
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hQR; exact hQ_ne hQR
  have hR_deg : R.natDegree = 0 := by
    have := congr_arg Polynomial.natDegree hQR
    rw [hQ_deg, Polynomial.natDegree_mul h_prod_monic.ne_zero hR_ne, h_prod_deg] at this
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hQR
  have hR_val : R.coeff 0 = (2 * m + 1 : ℝ) := by
    have := congr_arg Polynomial.leadingCoeff hQR
    rw [hQ_lead, Polynomial.leadingCoeff_mul, h_prod_monic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at this
    exact this.symm
  rw [hR_val, mul_comm] at hQR
  exact hQR
/-- A07.2b-2c: Vieta-Summe der Kotangens-Quadrate an den Stützstellen kπ/(2m+1). -/
theorem A07_sum_cot_sq (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m,
      (Real.cos (k * Real.pi / (2 * m + 1)) /
       Real.sin (k * Real.pi / (2 * m + 1))) ^ 2 =
      (m : ℝ) * (2 * m - 1) / 3 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have h_sum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (d : ℕ),
      (∑ j ∈ s, f j).coeff d = ∑ j ∈ s, (f j).coeff d := by
    intro s f d
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha _ => simp [Finset.sum_insert ha]
  let u : ℕ → ℝ := fun k =>
    (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2
  have hQR := cot_sq_polynomial_factored m hm_pos
  have h_coeff_m1 := congr_arg (fun P : ℝ[X] => P.coeff (m - 1)) hQR
  dsimp only at h_coeff_m1
  rw [h_sum_coeff, Finset.sum_eq_single 1] at h_coeff_m1
  · rw [coeff_C_mul, coeff_X_pow, coeff_C_mul] at h_coeff_m1
    have h_card_m : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
    have h_v := vieta_prod_coeff u (Finset.Icc 1 m) (Finset.nonempty_Icc.2 hm_pos)
    rw [h_card_m] at h_v
    change (-1 : ℝ) ^ 1 * ↑((2 * m + 1).choose (2 * 1 + 1)) * (if m - 1 = m - 1 then 1 else 0) =
      (2 * ↑m + 1) * (∏ k ∈ Finset.Icc 1 m, (X - C (u k))).coeff (m - 1) at h_coeff_m1
    rw [h_v] at h_coeff_m1
    simp only [pow_one, ite_true, mul_one] at h_coeff_m1
    have h_choose3 : (Nat.choose (2 * m + 1) 3 : ℝ) =
        (2 * (m : ℝ) + 1) * (2 * m) * (2 * m - 1) / 6 := by
      have h_c1 : Nat.choose (2 * m + 1) 1 = 2 * m + 1 := Nat.choose_one_right (2 * m + 1)
      have h_c2 : Nat.choose (2 * m + 1) 2 * 2 = (2 * m + 1) * (2 * m) := by
        have h2 := Nat.choose_succ_right_eq (2 * m + 1) 1
        simp only [Nat.reduceAdd, h_c1, Nat.add_sub_cancel] at h2
        exact h2
      have h_c3 : Nat.choose (2 * m + 1) 3 * 6 =
          (2 * m + 1) * (2 * m) * (2 * m - 1) := by
        have h3 := Nat.choose_succ_right_eq (2 * m + 1) 2
        simp only [Nat.reduceAdd] at h3
        have h_sub2 : 2 * m + 1 - 2 = 2 * m - 1 := by
          omega
        rw [h_sub2] at h3
        nlinarith
      have h_cast : ((Nat.choose (2 * m + 1) 3 * 6 : ℕ) : ℝ) =
          (((2 * m + 1) * (2 * m) * (2 * m - 1) : ℕ) : ℝ) := by
        exact_mod_cast h_c3
      push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)] at h_cast
      linarith
    rw [h_choose3] at h_coeff_m1
    dsimp only [u] at h_coeff_m1
    have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h_fact :
        (2 * (m : ℝ) + 1) *
          ∑ k ∈ Finset.Icc 1 m,
            (Real.cos (k * Real.pi / (2 * m + 1)) /
             Real.sin (k * Real.pi / (2 * m + 1))) ^ 2 =
        (2 * (m : ℝ) + 1) * ((m : ℝ) * (2 * m - 1) / 3) := by
      calc
        (2 * (m : ℝ) + 1) *
            ∑ k ∈ Finset.Icc 1 m,
              (Real.cos (k * Real.pi / (2 * m + 1)) /
               Real.sin (k * Real.pi / (2 * m + 1))) ^ 2
          = -((2 * (m : ℝ) + 1) * -∑ k ∈ Finset.Icc 1 m,
              (Real.cos (k * Real.pi / (2 * m + 1)) /
               Real.sin (k * Real.pi / (2 * m + 1))) ^ 2) := by ring
        _ = -(-1 * ((2 * (m : ℝ) + 1) * (2 * m) * (2 * m - 1) / 6)) := by rw [← h_coeff_m1]
        _ = (2 * (m : ℝ) + 1) * ((m : ℝ) * (2 * m - 1) / 3) := by ring
    exact mul_left_cancel₀ h2m1_ne h_fact
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [coeff_C_mul, coeff_X_pow]
    have h_ne_pow : m - 1 ≠ m - b := by omega
    simp [h_ne_pow]
  · intro h_not
    rw [Finset.mem_range] at h_not
    omega
/-- A07.1: Elementare Ungleichung cot²(x) < 1/x² < 1 + cot²(x) für 0 < x < π/2. -/
theorem A07_cot_sq_bounds {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    (Real.cos x / Real.sin x) ^ 2 < 1 / x ^ 2 ∧
    1 / x ^ 2 < 1 + (Real.cos x / Real.sin x) ^ 2 := by
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hsin_lt : Real.sin x < x := Real.sin_lt hx0
  have hlt_tan : x < Real.tan x := Real.lt_tan hx0 hxpi
  constructor
  · have h_tan_eq : Real.tan x = Real.sin x / Real.cos x := Real.tan_eq_sin_div_cos x
    rw [h_tan_eq] at hlt_tan
    have h_ratio : Real.cos x / Real.sin x < 1 / x := by
      rw [div_lt_div_iff₀ hsin_pos hx0, one_mul]
      rw [lt_div_iff₀ hcos_pos] at hlt_tan
      linarith
    calc
      (Real.cos x / Real.sin x) ^ 2 < (1 / x) ^ 2 := by gcongr
      _ = 1 / x ^ 2 := by ring
  · have h_inv : 1 / x < 1 / Real.sin x := one_div_lt_one_div_of_lt hsin_pos hsin_lt
    have h_sq : (1 / x) ^ 2 < (1 / Real.sin x) ^ 2 := by gcongr
    have h_trig : (1 / Real.sin x) ^ 2 = 1 + (Real.cos x / Real.sin x) ^ 2 := by
      have hne : Real.sin x ≠ 0 := hsin_pos.ne'
      field_simp [hne]
      try nlinarith [Real.sin_sq_add_cos_sq x]
    calc
      1 / x ^ 2 = (1 / x) ^ 2 := by ring
      _ < (1 / Real.sin x) ^ 2 := h_sq
      _ = 1 + (Real.cos x / Real.sin x) ^ 2 := h_trig

/-- A07.3: Endliche Einschließung der Partialsumme S_m für jedes m ≥ 1. -/
theorem A07_partial_sum_bounds (m : ℕ) (hm : 1 ≤ m) :
    (Real.pi ^ 2 / 6) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) <
      ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) ∧
    ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) <
      (Real.pi ^ 2 / 6) * (2 * m * (2 * m + 2) / (2 * m + 1) ^ 2) := by
  have h2m1_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  have hne : (Finset.Icc 1 m).Nonempty := Finset.nonempty_Icc.2 hm
  have h_pt : ∀ k ∈ Finset.Icc 1 m,
      (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2 <
        ((2 * m + 1 : ℝ) / Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2) ∧
      ((2 * m + 1 : ℝ) / Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2) <
        1 + (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hk_le : (k : ℝ) ≤ m := Nat.cast_le.2 hk.2
    have hx0 : 0 < (k : ℝ) * Real.pi / (2 * m + 1) := by positivity
    have hxpi : (k : ℝ) * Real.pi / (2 * m + 1) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ h2m1_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    have h_eq : 1 / ((k : ℝ) * Real.pi / (2 * m + 1)) ^ 2 =
        ((2 * m + 1 : ℝ) / Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2) := by
      field_simp
      ring
    have hb := A07_cot_sq_bounds hx0 hxpi
    rwa [h_eq] at hb
  have h_sum_low :
      ∑ k ∈ Finset.Icc 1 m,
        (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2 <
      ∑ k ∈ Finset.Icc 1 m, (((2 * m + 1 : ℝ) / Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2)) :=
    Finset.sum_lt_sum_of_nonempty hne (fun k hk => (h_pt k hk).1)
  have h_sum_high :
      ∑ k ∈ Finset.Icc 1 m, (((2 * m + 1 : ℝ) / Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2)) <
      ∑ k ∈ Finset.Icc 1 m,
        (1 + (Real.cos (k * Real.pi / (2 * m + 1)) / Real.sin (k * Real.pi / (2 * m + 1))) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty hne (fun k hk => (h_pt k hk).2)
  rw [← Finset.mul_sum, A07_sum_cot_sq] at h_sum_low
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one, A07_sum_cot_sq] at h_sum_high
  have hscale_pos : (0 : ℝ) < (Real.pi / (2 * m + 1)) ^ 2 := by positivity
  constructor
  · calc
      (Real.pi ^ 2 / 6) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2)
        = (Real.pi / (2 * m + 1)) ^ 2 * ((m : ℝ) * (2 * m - 1) / 3) := by
          field_simp [h2m1_pos.ne']
          ring
      _ < (Real.pi / (2 * m + 1)) ^ 2 *
            (((2 * m + 1 : ℝ) / Real.pi) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left h_sum_low hscale_pos
      _ = ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) := by
          field_simp
          ring
  · calc
      ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2)
        = (Real.pi / (2 * m + 1)) ^ 2 *
            (((2 * m + 1 : ℝ) / Real.pi) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2)) := by
          field_simp
          ring
      _ < (Real.pi / (2 * m + 1)) ^ 2 * ((m : ℝ) + (m : ℝ) * (2 * m - 1) / 3) :=
          mul_lt_mul_of_pos_left h_sum_high hscale_pos
      _ = (Real.pi ^ 2 / 6) * (2 * m * (2 * m + 2) / (2 * m + 1) ^ 2) := by
          field_simp [h2m1_pos.ne']
          ring

private lemma tendsto_basel_low_factor :
    Filter.Tendsto
      (fun m : ℕ => (2 * (m : ℝ) * (2 * m - 1)) / (2 * m + 1) ^ 2)
      Filter.atTop (nhds 1) := by
  have h_inv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / m) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_inv2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have hmul := h_inv.mul h_inv
    simp only [mul_zero] at hmul
    refine hmul.congr fun m => ?_
    rw [div_mul_div_comm, one_mul, sq]
  have h_num : Filter.Tendsto (fun m : ℕ => (4 : ℝ) - 2 * (1 / (m : ℝ))) Filter.atTop (nhds 4) := by
    simpa using tendsto_const_nhds.sub (h_inv.const_mul 2)
  have h_den : Filter.Tendsto
      (fun m : ℕ => (4 : ℝ) + 4 * (1 / (m : ℝ)) + 1 / (m : ℝ) ^ 2) Filter.atTop (nhds 4) := by
    simpa using (tendsto_const_nhds.add (h_inv.const_mul 4)).add h_inv2
  have h_div : Filter.Tendsto
      (fun m : ℕ => ((4 : ℝ) - 2 * (1 / (m : ℝ))) / ((4 : ℝ) + 4 * (1 / (m : ℝ)) + 1 / (m : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    have hd := h_num.div h_den (by norm_num)
    norm_num at hd
    simpa [one_div] using hd
  refine h_div.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring

private lemma tendsto_basel_high_factor :
    Filter.Tendsto
      (fun m : ℕ => (2 * (m : ℝ) * (2 * m + 2)) / (2 * m + 1) ^ 2)
      Filter.atTop (nhds 1) := by
  have h_inv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / m) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_inv2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have hmul := h_inv.mul h_inv
    simp only [mul_zero] at hmul
    refine hmul.congr fun m => ?_
    rw [div_mul_div_comm, one_mul, sq]
  have h_num : Filter.Tendsto (fun m : ℕ => (4 : ℝ) + 4 * (1 / (m : ℝ))) Filter.atTop (nhds 4) := by
    simpa using tendsto_const_nhds.add (h_inv.const_mul 4)
  have h_den : Filter.Tendsto
      (fun m : ℕ => (4 : ℝ) + 4 * (1 / (m : ℝ)) + 1 / (m : ℝ) ^ 2) Filter.atTop (nhds 4) := by
    simpa using (tendsto_const_nhds.add (h_inv.const_mul 4)).add h_inv2
  have h_div : Filter.Tendsto
      (fun m : ℕ => ((4 : ℝ) + 4 * (1 / (m : ℝ))) / ((4 : ℝ) + 4 * (1 / (m : ℝ)) + 1 / (m : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    have hd := h_num.div h_den (by norm_num)
    norm_num at hd
    simpa [one_div] using hd
  refine h_div.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring
set_option maxHeartbeats 800000 in
/-- A07.4: Grenzübergang m → ∞ (Sandwich-Theorem) ergibt ∑' 1/n² = π²/6. -/
theorem A07_basel_self_contained :
    ∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
  have hsumm : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have hp1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).2 hp
    push_cast at hp1
    exact hp1
  let S : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2)
  let L : ℕ → ℝ := fun m => (Real.pi ^ 2 / 6) * (2 * (m : ℝ) * (2 * m - 1) / (2 * m + 1) ^ 2)
  let U : ℕ → ℝ := fun m => (Real.pi ^ 2 / 6) * (2 * (m : ℝ) * (2 * m + 2) / (2 * m + 1) ^ 2)
  have htend_tsum : Filter.Tendsto S Filter.atTop (nhds (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat
    have h_eq : ∀ m : ℕ, ∑ n ∈ Finset.range m, 1 / ((n : ℝ) + 1) ^ 2 = S m := by
      intro m
      dsimp only [S]
      induction m with
      | zero => simp
      | succ d ih =>
        have h_icc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h_not_mem : d + 1 ∉ Finset.Icc 1 d := by
          simp only [Finset.mem_Icc]; omega
        rw [Finset.sum_range_succ, ih, h_icc,
            Finset.sum_insert h_not_mem, Nat.cast_add, Nat.cast_one, add_comm]
    have h_fun_eq : (fun m : ℕ => ∑ n ∈ Finset.range m, 1 / ((n : ℝ) + 1) ^ 2) = S :=
      funext h_eq
    rw [← h_fun_eq]
    exact h1
  have htend_low : Filter.Tendsto L Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have h := tendsto_basel_low_factor.const_mul (Real.pi ^ 2 / 6)
    rw [mul_one] at h
    exact h
  have htend_high : Filter.Tendsto U Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have h := tendsto_basel_high_factor.const_mul (Real.pi ^ 2 / 6)
    rw [mul_one] at h
    exact h
  have h_le_low : ∀ᶠ m in Filter.atTop, L m ≤ S m :=
    Filter.eventually_atTop.2 ⟨1, fun m hm => (A07_partial_sum_bounds m hm).1.le⟩
  have h_le_high : ∀ᶠ m in Filter.atTop, S m ≤ U m :=
    Filter.eventually_atTop.2 ⟨1, fun m hm => (A07_partial_sum_bounds m hm).2.le⟩
  exact tendsto_nhds_unique htend_tsum
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_high h_le_low h_le_high)


/-- A08.1: Jede endliche Partialsumme S_m (m ≥ 1) liegt strikt unterhalb von ζ(2) = π²/6. -/
theorem A08_partial_sum_lt_basel (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) < ∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [A07_basel_self_contained]
  have h_upper := (A07_partial_sum_bounds m hm).2
  have h_pi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  have h_frac_lt_one : (2 * (m : ℝ) * (2 * m + 2)) / (2 * m + 1) ^ 2 < 1 := by
    have h_den_pos : (0 : ℝ) < (2 * m + 1) ^ 2 := by positivity
    rw [div_lt_one h_den_pos]
    nlinarith
  calc
    ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2)
      < (Real.pi ^ 2 / 6) * (2 * m * (2 * m + 2) / (2 * m + 1) ^ 2) := h_upper
    _ < (Real.pi ^ 2 / 6) * 1 := mul_lt_mul_of_pos_left h_frac_lt_one h_pi_pos
    _ = Real.pi ^ 2 / 6 := mul_one _

/-- A08.2: Rationale Einschließung von S_m über [L_A, U_A] mit nichtstrikter unterer Schranke (A05-konform). -/
theorem A08_partial_sum_rat_interval
    (L_A U_A : ℚ)
    (h_cert : (L_A : ℝ) ≤ Real.pi ^ 2 / 6 ∧ Real.pi ^ 2 / 6 < (U_A : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    (L_A : ℝ) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) <
      ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) ∧
    ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) < (U_A : ℝ) := by
  have hb := A07_partial_sum_bounds m hm
  have h_fac_pos : (0 : ℝ) < 2 * m * (2 * m - 1) / (2 * m + 1) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have h2m_sub1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    positivity
  constructor
  · calc
      (L_A : ℝ) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2)
        ≤ (Real.pi ^ 2 / 6) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right h_cert.1 (le_of_lt h_fac_pos)
      _ < ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) := hb.1
  · have h_lt_basel := A08_partial_sum_lt_basel m hm
    rw [A07_basel_self_contained] at h_lt_basel
    exact lt_trans h_lt_basel h_cert.2

/-- A08.3: Zertifizierte zweiseitige Restfehlerschranke für ζ(2) - S_m (A05-konform). -/
theorem A08_certified_tail_error
    (L_A U_A : ℚ)
    (h_cert : (L_A : ℝ) ≤ Real.pi ^ 2 / 6 ∧ Real.pi ^ 2 / 6 < (U_A : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    0 < (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) ∧
    (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) <
      (U_A : ℝ) - (L_A : ℝ) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) := by
  have h_pos := A08_partial_sum_lt_basel m hm
  have h_int := A08_partial_sum_rat_interval L_A U_A h_cert m hm
  rw [A07_basel_self_contained] at h_pos ⊢
  constructor
  · linarith
  · linarith

/-- Elementare Machin-Oberschranke π < 3.14163 aus `pi_eq_machin`,
    `arctan_inv_le_even 5 2` und `arctan_inv_ge_odd 239 1`. -/
private lemma pi_lt_314163 : Real.pi < 3.14163 := by
  have h5 := arctan_inv_le_even 5 2 (by decide)
  have h239 := arctan_inv_ge_odd 239 1 (by decide)
  have hpi := pi_eq_machin
  dsimp only [arctanPartialReal] at h5 h239
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h5 h239
  norm_num at h5 h239
  linarith

/-- A03.2 (Schnittstelle): Direkte Übernahme der zertifizierten 25π-Schranken. -/
theorem A03_twentyfive_pi_bounds_concrete
    (certK : ℕ)
    (P10000_zertifiziert :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
    25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ) :=
  P10000_zertifiziert

/-- A05.1 (Schnittstelle): Exakte rationale untere Grenze L_A für ζ(2) = π²/6. -/
def Art10000_lowerQ (certK : ℕ) : ℚ := Art10000_lowerQ_of certK

/-- A05.2 (Schnittstelle): Exakte rationale obere Grenze U_A für ζ(2) = π²/6. -/
def Art10000_upperQ (certK : ℕ) : ℚ := Art10000_upperQ_of certK

/-- A05.3 (Schnittstelle): Zertifizierte rationale Intervallgrenzen für π²/6. -/
theorem Art10000_rational_bounds
    (certK : ℕ)
    (P10000_zertifiziert :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    (Art10000_lowerQ certK : ℝ) ≤ Real.pi ^ 2 / 6 ∧
    Real.pi ^ 2 / 6 < (Art10000_upperQ certK : ℝ) := by
  unfold Art10000_lowerQ Art10000_upperQ
  exact Art10000_rational_bounds_of certK
    (A03_twentyfive_pi_bounds_concrete certK P10000_zertifiziert)

/-- A05.4 (Schnittstelle): Exakte rationale Intervallbreite Δ_A = (2*certK + 1) / (3750 * 10^20000). -/
theorem Art10000_interval_width_concrete (certK : ℕ) :
    Art10000_upperQ certK - Art10000_lowerQ certK =
      ((2 * certK + 1 : ℕ) : ℚ) / (3750 * (10 : ℚ) ^ 20000) :=
  Art10000_interval_width_exact certK

/-- A05.5 (Schnittstelle): Nachweis von Δ_A < (419 / 10000) * 10^(-10000). -/
theorem Art10000_interval_width_sharp_concrete
    (certK : ℕ)
    (P10000_zertifiziert :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ)) :
    Art10000_upperQ certK - Art10000_lowerQ certK <
      (419 / 10000 : ℚ) * (1 / (10 : ℚ) ^ 10000) := by
  have hK_bound : (2 * (certK : ℚ) + 1) / (10 : ℚ) ^ 10000 < 1571 / 10 := by
    have h_low_r := (A03_twentyfive_pi_bounds_concrete certK P10000_zertifiziert).1
    have h_pi_up : Real.pi < 3.14163 := pi_lt_314163
    have hDq_ge : (1000000 : ℚ) ≤ (10 : ℚ) ^ 10000 := by
      calc
        (1000000 : ℚ) = (10 : ℚ) ^ 6 := by norm_num
        _ ≤ (10 : ℚ) ^ 10000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (10 : ℚ) ^ 10000 = Dq at hDq_ge h_low_r ⊢
    have h_step : (1 / Dq : ℚ) ≤ 1 / 1000000 :=
      one_div_le_one_div_of_le (by norm_num) hDq_ge
    have h_step_r : ((1 / Dq : ℚ) : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := Rat.cast_le.mpr h_step
    have h_split_q :
        (2 * (certK : ℚ) + 1) / Dq = 2 * ((certK : ℚ) / Dq) + (1 / Dq) := by
      ring
    rw [h_split_q]
    have h_real :
        ((2 * ((certK : ℚ) / Dq) + (1 / Dq) : ℚ) : ℝ) <
        ((1571 / 10 : ℚ) : ℝ) := by
      rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      have h_rhs : ((1571 / 10 : ℚ) : ℝ) = 1571 / 10 := by norm_num
      have h_step_num : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by norm_num
      rw [h_rhs]
      rw [h_step_num] at h_step_r
      linarith
    exact Rat.cast_lt.mp h_real
  unfold Art10000_lowerQ Art10000_upperQ
  exact Art10000_interval_width_sharp_bound certK hK_bound

/-- A08.4 (Schnittstelle): Restfehlerschranke für die endliche Bruchreihe S_m aus Art10000. -/
theorem A08_art10000_tail_error
    (certK : ℕ)
    (P10000_zertifiziert :
      (((certK : ℚ) / (10 : ℚ) ^ 10000 : ℚ) : ℝ) ≤ 25 * Real.pi ∧
      25 * Real.pi < (((((certK + 1 : ℕ) : ℚ) / (10 : ℚ) ^ 10000) : ℚ) : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    0 < (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) ∧
    (∑' (n : ℕ), 1 / ((n : ℝ) + 1) ^ 2) - ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) ^ 2) <
      (Art10000_upperQ certK : ℝ) -
        (Art10000_lowerQ certK : ℝ) * (2 * m * (2 * m - 1) / (2 * m + 1) ^ 2) := by
  exact A08_certified_tail_error
    (Art10000_lowerQ certK)
    (Art10000_upperQ certK)
    (Art10000_rational_bounds certK P10000_zertifiziert)
    m hm

end Pi10000Cert
