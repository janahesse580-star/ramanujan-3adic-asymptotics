import Ramanujan.WatsonDefs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
A formal product identity for alternating q-binomial convolution.
Write A(X) = ∑ X^n/(q;q)ₙ. The relation A(qX) = (1-X)A(X)
gives a two-step recurrence for the coefficients of A(X)A(-X).
No convergence of A is needed.
-/

namespace Ramanujan.Analytic

open PowerSeries

variable {q : ℝ}

private noncomputable def recipPochSeries (q : ℝ) : PowerSeries ℝ :=
  mk fun n => (poch q n)⁻¹

private theorem coeff_recipPochSeries (q : ℝ) (n : ℕ) :
    coeff ℝ n (recipPochSeries q) = (poch q n)⁻¹ :=
  coeff_mk _ _

private theorem scale_recipPochSeries (hq : 0 < q) (hq1 : q < 1) :
    rescale q (recipPochSeries q) = (1-X) * recipPochSeries q := by
  ext n
  rw [coeff_rescale, sub_mul, one_mul, map_sub]
  cases n with
  | zero => rw [coeff_zero_X_mul, sub_zero, pow_zero, one_mul]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_recipPochSeries, coeff_recipPochSeries]
    have hp : 1 - q^(n+1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero n))).ne'
    have h : (1 - q^(n+1)) * (poch q (n+1))⁻¹ = (poch q n)⁻¹ := by
      rw [poch_succ, mul_inv_rev, mul_inv_cancel_left₀ hp]
    linear_combination -h

private noncomputable def alternatingSeries (q : ℝ) : PowerSeries ℝ :=
  recipPochSeries q * rescale (-1) (recipPochSeries q)

private theorem coeff_alternatingSeries (q : ℝ) (m : ℕ) :
    coeff ℝ m (alternatingSeries q) = alternating q m := by
  simp only [alternatingSeries, coeff_mul, coeff_rescale, coeff_recipPochSeries, alternating]

private theorem scale_alternatingSeries (hq : 0 < q) (hq1 : q < 1) :
    rescale q (alternatingSeries q) = (1-X^2) * alternatingSeries q := by
  have comm : rescale q (rescale (-1) (recipPochSeries q)) =
      rescale (-1) (rescale q (recipPochSeries q)) := by
    rw [rescale_rescale, rescale_rescale, mul_comm]
  unfold alternatingSeries
  rw [map_mul, comm, scale_recipPochSeries hq hq1, map_mul, map_sub, map_one,
    rescale_neg_one_X]
  ring

theorem alternating_step (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    alternating q (m+2) = (1-q^(m+2))⁻¹ * alternating q m := by
  have hp : 1 - q^(m+2) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))).ne'
  have h := congrArg (coeff ℝ (m+2)) (scale_alternatingSeries hq hq1)
  rw [coeff_rescale, sub_mul, one_mul, map_sub, coeff_X_pow_mul,
    coeff_alternatingSeries, coeff_alternatingSeries] at h
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel_left₀ hp]
  linear_combination -h

/-- The even alternating convolution is the reciprocal of (q²;q²)ₘ. -/
theorem alternating_even {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    alternating q (2*m) = (qDen q m)⁻¹ := by
  induction m with
  | zero => simp [alternating, qDen, poch]
  | succ m ih =>
    rw [Nat.mul_succ, alternating_step hq hq1, ih, qDen_succ, Nat.mul_succ, mul_inv_rev]

/-- The odd alternating convolution vanishes identically. -/
theorem alternating_odd {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    alternating q (2*m+1) = 0 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, zero_add, ← coeff_alternatingSeries, alternatingSeries, coeff_one_mul,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    simp only [coeff_rescale, coeff_recipPochSeries, pow_zero, pow_one, one_mul, neg_one_mul,
      neg_mul, add_neg_cancel]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by ring, alternating_step hq hq1, ih, mul_zero]

end Ramanujan.Analytic
