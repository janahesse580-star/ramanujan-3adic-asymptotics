import Ramanujan.Gauss

/-!
# Pair the equal terms at n and −n−1 in the dual Gaussian
-/

namespace Ramanujan.Analytic
open Real

theorem paired_terms_summable {A : ℝ} (ha : 0 < A) (B : ℝ) :
    Summable (fun n : ℕ => cos ((2*(n:ℝ)+1) * π * B/(2*A)) *
      exp (-(π^2/A) * n * ((n:ℝ)+1))) := by
  have hs := (summable_int_iff_summable_nat_and_neg.mp
    (pair_gauss_summable (show 0 < π^2/A by positivity))).1
  simp only [Int.cast_natCast] at hs
  apply Summable.of_norm_bounded _ hs
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)

/-- Sum over the positive half-integer frequencies with multiplicity two. -/
theorem gauss_pair {A : ℝ} (ha : 0 < A) (B : ℝ) :
    (∑' n : ℤ, (-1:ℝ)^n * exp (-A * (n:ℝ)^2 + B*n)) =
    sqrt (π/A) * exp (B^2/(4*A) - π^2/(4*A)) *
      (∑' n : ℕ, 2 * cos ((2*(n:ℝ)+1) * π * B/(2*A)) *
        exp (-(π^2/A) * n * ((n:ℝ)+1))) := by
  rw [gauss_alt ha B]
  congr 1
  let f := fun n : ℕ => cos ((2*(n:ℝ)+1) * π * B/(2*A)) *
    exp (-(π^2/A) * n * ((n:ℝ)+1))
  have hf : Summable f := paired_terms_summable ha B
  have h : (fun n : ℤ => cos ((2*(n:ℝ)+1) * π * B/(2*A)) *
      exp (-(π^2/A) * n * ((n:ℝ)+1))) = fun n => Int.rec f f n := by
    funext n
    cases n with
    | ofNat m => simp [f]
    | negSucc m =>
      change cos ((2*((Int.negSucc m:ℤ):ℝ)+1) * π * B/(2*A)) *
        exp (-(π^2/A) * ((Int.negSucc m:ℤ):ℝ) * ((Int.negSucc m:ℤ)+1:ℝ)) = f m
      rw [Int.negSucc_eq]
      unfold f
      push_cast
      congr 1
      · rw [← cos_neg]
        congr 1
        ring
      · congr 1
        ring
  rw [h, (HasSum.int_rec hf.hasSum hf.hasSum).tsum_eq, ← two_mul, ← tsum_mul_left]
  apply tsum_congr
  intro n
  exact (mul_assoc _ _ _).symm

end Ramanujan.Analytic
