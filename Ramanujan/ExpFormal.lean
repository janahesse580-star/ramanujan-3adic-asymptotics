import Ramanujan.TimeDefs
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
The finite sum expPoly S k agrees through order k with the formal solution
of T' = T S', T(0) = 1, provided S(0) = 0.  The proof is purely formal.
-/

namespace Ramanujan.Analytic

open PowerSeries

private theorem expPoly_term_derivative (S : PowerSeries ℝ) (i : ℕ) :
    derivative ℝ (C ℝ (((i+1).factorial : ℝ)⁻¹) * S^(i+1)) =
      C ℝ ((i.factorial : ℝ)⁻¹) * S^i * derivative ℝ S := by
  have hi : ((i+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hfac : (((i+1).factorial : ℝ)⁻¹) * ((i+1 : ℕ) : ℝ) = (i.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, Derivation.leibniz_pow,
      Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, smul_eq_mul,
      ← map_natCast (C ℝ) (i+1), ← mul_assoc, ← map_mul, hfac, mul_assoc]

theorem expPoly_derivative (S : PowerSeries ℝ) (k : ℕ) :
    derivative ℝ (expPoly S (k+1)) = expPoly S k * derivative ℝ S := by
  unfold expPoly
  rw [Finset.sum_range_succ', map_add, pow_zero, mul_one, derivative_C, add_zero,
    map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => expPoly_term_derivative S i

theorem expPoly_constant {S : PowerSeries ℝ} (hs : constantCoeff ℝ S = 0) (k : ℕ) :
    constantCoeff ℝ (expPoly S k) = 1 := by
  unfold expPoly
  rw [Finset.sum_range_succ', map_add, map_sum]
  simp [hs]

/-- Coefficient agreement for arbitrary order k and degree n ≤ k. -/
theorem expPoly_coeff {S T : PowerSeries ℝ}
    (hs : constantCoeff ℝ S = 0) (ht : constantCoeff ℝ T = 1)
    (hd : T * derivative ℝ S = derivative ℝ T) (k n : ℕ) (hn : n ≤ k) :
    coeff ℝ n (expPoly S k) = coeff ℝ n T := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ht,
      expPoly_constant hs]
  | succ k ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ht,
        expPoly_constant hs]
    | succ n =>
      apply mul_right_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
      rw [← coeff_derivative, ← coeff_derivative, expPoly_derivative, ← hd,
        coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hsum := Finset.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega)]

end Ramanujan.Analytic
