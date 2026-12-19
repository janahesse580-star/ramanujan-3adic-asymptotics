import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Poisson summation with a real linear term and alternating signs

Specialize the complex Gaussian formula to the frequency -1/2.
The norm of a dual term is a constant times a summable real Gaussian.
-/

namespace Ramanujan.Analytic
open Real
open Complex (I)

/-- Each half of the integer sum is bounded by a geometric series. -/
theorem pair_gauss_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => exp (-c * (n:ℝ) * ((n:ℝ)+1))) := by
  let f := fun n : ℕ => exp (-c * (n:ℝ) * ((n:ℝ)+1))
  have hf : Summable f := by
    apply Summable.of_norm_bounded _
      (summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
    intro n
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_nat_mul, exp_le_exp]
    nlinarith [mul_nonneg hc.le (sq_nonneg (n:ℝ))]
  have h : (fun n : ℤ => exp (-c * (n:ℝ) * ((n:ℝ)+1))) = fun n => Int.rec f f n := by
    funext n
    cases n with
    | ofNat m => simp [f]
    | negSucc m =>
      change exp (-c * ((Int.negSucc m : ℤ):ℝ) * ((Int.negSucc m:ℤ)+1:ℝ)) = f m
      rw [Int.negSucc_eq]
      unfold f
      push_cast
      congr 1
      ring
  rw [h]
  exact (HasSum.int_rec hf.hasSum hf.hasSum).summable

private theorem gauss_left (A B : ℝ) (n : ℤ) :
    Complex.exp (-(π:ℂ) * ((A/π:ℝ):ℂ) * (n:ℂ)^2 +
      2 * π * (((B/(2*π):ℝ):ℂ) - I/2) * n) =
    (((-1:ℝ)^n * exp (-A * (n:ℝ)^2 + B*n):ℝ):ℂ) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hm : Complex.exp (-(π*I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
      ← hm, ← Complex.exp_int_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem gauss_right {A : ℝ} (ha : 0 < A) (B : ℝ) (n : ℤ) :
    -(π:ℂ) / ((A/π:ℝ):ℂ) * ((n:ℂ) + I * (((B/(2*π):ℝ):ℂ) - I/2))^2 =
    (((B^2/(4*A) - π^2/(4*A)) + -(π^2/A) * (n:ℝ) * ((n:ℝ)+1):ℝ):ℂ) +
    ((-((2*(n:ℝ)+1) * π * B/(2*A)):ℝ):ℂ) * I := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hA : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [mul_sub I, ← mul_div_assoc I I, Complex.I_mul_I]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem gauss_scale {A : ℝ} (ha : 0 < A) :
    (1:ℂ) / ((A/π:ℝ):ℂ) ^ (1/2:ℂ) = ((sqrt (π/A):ℝ):ℂ) := by
  rw [← inv_div A π, sqrt_inv, sqrt_eq_rpow, Complex.ofReal_inv,
      Complex.ofReal_cpow (div_pos ha pi_pos).le]
  push_cast
  rw [one_div]

/-- A theta transformation for a Gaussian with alternating signs. -/
theorem gauss_alt {A : ℝ} (ha : 0 < A) (B : ℝ) :
    (∑' n : ℤ, (-1:ℝ)^n * exp (-A * (n:ℝ)^2 + B*n)) =
    sqrt (π/A) * exp (B^2/(4*A) - π^2/(4*A)) *
      (∑' n : ℤ, cos ((2*(n:ℝ)+1) * π * B/(2*A)) *
        exp (-(π^2/A) * n * ((n:ℝ)+1))) := by
  have h := Complex.tsum_exp_neg_quadratic
    (show 0 < ((A/π:ℝ):ℂ).re by rw [Complex.ofReal_re]; exact div_pos ha pi_pos)
    (((B/(2*π):ℝ):ℂ) - I/2)
  simp_rw [gauss_left, ← Complex.ofReal_tsum, gauss_scale ha, gauss_right ha] at h
  let z : ℤ → ℂ := fun n =>
    (((B^2/(4*A) - π^2/(4*A)) + -(π^2/A) * (n:ℝ) * ((n:ℝ)+1):ℝ):ℂ) +
    ((-((2*(n:ℝ)+1) * π * B/(2*A)):ℝ):ℂ) * I
  have hz : Summable (fun n => Complex.exp (z n)) := by
    apply Summable.of_norm_bounded _
      ((pair_gauss_summable (show 0 < π^2/A by positivity)).mul_left
        (exp (B^2/(4*A) - π^2/(4*A))))
    intro n
    rw [Complex.norm_exp]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, exp_add, le_refl]
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_tsum hz] at hr
  rw [hr, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Complex.exp_re]
  simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, exp_add, Complex.add_im, Complex.mul_I_im, zero_add, Real.cos_neg]
  ring

end Ramanujan.Analytic
