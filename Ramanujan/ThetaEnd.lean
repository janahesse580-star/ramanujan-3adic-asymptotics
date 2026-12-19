import Ramanujan.Inputs

/-!
# Normalization of the two real theta sums

Substitute the Euler product transformation at 2t. The ratio of the
leading cosines is exactly alpha and the two exponents differ by 2t/5.
-/

namespace Ramanujan.Analytic
open Real

theorem theta_cos_pos (j : ℕ) (hj : j ≤ 1) :
    0 < cos (((2*j+1:ℕ):ℝ)*π/10) := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl <;> apply cos_pos_of_mem_Ioo <;>
    constructor <;> push_cast <;> linarith [pi_pos]

private theorem cos_tenth_sq : cos (π/10)^2 = (5 + sqrt 5)/8 := by
  have h := cos_two_mul (π/10)
  rw [show (2:ℝ)*(π/10) = π/5 by ring, cos_pi_div_five] at h
  linarith

private theorem cos_tenth_ratio : cos (3*π/10) = alpha * cos (π/10) := by
  rw [show (3:ℝ)*π/10 = 3*(π/10) by ring, cos_three_mul, pow_succ, cos_tenth_sq,
    alpha_eq]
  ring

private theorem cos_tenth_constant :
    2 * cos (π/10) / sqrt 5 = 1 / sqrt (alpha * sqrt 5) := by
  have ha := alpha_pos
  have hc : 0 < cos (π/10) := by simpa using theta_cos_pos 0 (by decide)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, cos_tenth_sq, sq_sqrt (by norm_num), div_pow,
    one_pow, sq_sqrt (by positivity), div_eq_div_iff (by norm_num) (by positivity),
    alpha_eq]
  have hd : (sqrt 5)^2 = 5 := sq_sqrt (by norm_num)
  linear_combination (sqrt 5 + 4)/4 * hd

private theorem eta_double (he : EtaIdentity) {t : ℝ} (ht : 0 < t) :
    etaProduct ((exp (-t))^2) =
      sqrt (π/t) * exp (t/12 - π^2/(12*t)) * etaProduct (exp (-(2*π^2/t))) := by
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_neg, he _ (by positivity),
    show 2*π/(2*t) = π/t by ring,
    show 2*t/24 - π^2/(6*(2*t)) = t/12 - π^2/(12*t) by ring,
    show 4*π^2/(2*t) = 2*π^2/t by ring]

private theorem eta_common (he : EtaIdentity) {t : ℝ} (ht : 0 < t) :
    etaProduct ((exp (-t))^2) * common t =
      sqrt (π/(5*t)) * exp (t/20 - π^2/(20*t)) * (2 * cos (π/10)) := by
  have hp : 0 < etaProduct (exp (-(2*π^2/t))) := small_eta_pos (by positivity) ht
  have hv : 0 ≤ π/t := by positivity
  rw [eta_double he ht, common]
  calc
    _ = sqrt (π/t) * (1/sqrt (alpha * sqrt 5)) *
        (exp (t/12 - π^2/(12*t)) * exp (π^2/(30*t) - t/30)) := by
      rw [mul_assoc _ (etaProduct _), mul_div_cancel₀ _ hp.ne']
      ring
    _ = _ := by
      rw [← exp_add, show t/12 - π^2/(12*t) + (π^2/(30*t) - t/30) =
        t/20 - π^2/(20*t) by ring, ← cos_tenth_constant,
        show π/(5*t) = (π/t)/5 by ring, sqrt_div hv]
      ring

theorem theta_both (he : EtaIdentity)
    (h : ∀ (t : ℝ), 0 < t → ∀ (j : ℕ), j ≤ 1 →
      let r : ℕ := 2*j+1
      etaProduct ((exp (-t))^2) * B (2*j) (exp (-t)) =
        sqrt (π/(5*t)) * exp (((r:ℝ)^2*t)/20 - π^2/(20*t)) *
          (2 * cos ((r:ℝ)*π/10) * (1+thetaTail r t))) :
    ThetaZeroIdentity ∧ ThetaOneIdentity := by
  have hp : ∀ t : ℝ, 0 < t → 0 < etaProduct ((exp (-t))^2) := by
    intro t ht
    apply etaProduct_pos (by positivity)
    exact pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (by decide)
  constructor
  · intro t ht
    apply mul_left_cancel₀ (hp t ht).ne'
    have h0 := h t ht 0 (by decide)
    norm_num at h0
    rw [h0, ← mul_assoc (etaProduct _), eta_common he ht]
    ring
  · intro t ht
    apply mul_left_cancel₀ (hp t ht).ne'
    have h1 := h t ht 1 (by decide)
    norm_num at h1
    rw [h1, ← mul_assoc (etaProduct _), ← mul_assoc (etaProduct _),
      ← mul_assoc (etaProduct _), eta_common he ht, cos_tenth_ratio,
      show 9*t/20 - π^2/(20*t) = t/20 - π^2/(20*t) + 2*t/5 by ring, exp_add]
    ring

end Ramanujan.Analytic
