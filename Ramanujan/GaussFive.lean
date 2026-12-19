import Ramanujan.GaussPair
import Ramanujan.ThetaTail

/-!
# Normalize the dual Gaussian for the two Rogers–Ramanujan shifts
-/

namespace Ramanujan.Analytic
open Real

theorem gauss_five {t : ℝ} (ht : 0 < t) (r : ℕ) (hc : cos ((r:ℝ)*π/10) ≠ 0) :
    (∑' n : ℤ, (-1:ℝ)^n * exp (-(5*t) * (n:ℝ)^2 + (r*t)*n)) =
    sqrt (π/(5*t)) * exp (((r:ℝ)^2*t)/20 - π^2/(20*t)) *
      (2 * cos ((r:ℝ)*π/10) * (1+thetaTail r t)) := by
  have h5 : 0 < 5*t := by positivity
  rw [gauss_pair h5 (r*t)]
  have he : ((r:ℝ)*t)^2/(4*(5*t)) - π^2/(4*(5*t)) =
      ((r:ℝ)^2*t)/20 - π^2/(20*t) := by
    field_simp
    ring
  rw [he]
  congr 1
  have hs : Summable (fun n : ℕ => 2 * cos ((2*(n:ℝ)+1) * π * (r*t)/(2*(5*t))) *
      exp (-(π^2/(5*t)) * n * ((n:ℝ)+1))) := by
    simp only [mul_assoc 2 (cos _)]
    exact (paired_terms_summable h5 (r*t)).mul_left 2
  rw [hs.tsum_eq_zero_add, mul_add (2 * cos _), mul_one]
  congr 1
  · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, zero_mul, exp_zero, mul_one]
    congr 2
    field_simp
    ring
  · rw [thetaTail, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [thetaTerm, Nat.cast_succ, show ((n:ℝ)+1)+1 = n+2 by ring]
    have eq : (2*((n:ℝ)+1)+1) * π * (r*t)/(2*(5*t)) =
        (2*((n:ℝ)+1)+1) * r * π/10 := by
      field_simp
      ring
    rw [eq]
    field_simp
    ring

end Ramanujan.Analytic
