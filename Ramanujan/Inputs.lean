import Ramanujan.Decay

/-! The theta inputs combine the Rogers–Ramanujan identities, Jacobi's
triple product, Poisson summation and the eta transformation. -/

namespace Ramanujan.Analytic

noncomputable def common (t : ℝ) : ℝ :=
  Real.exp (Real.pi^2/(30*t) - t/30) / Real.sqrt (alpha * Real.sqrt 5) /
    etaProduct (Real.exp (-((2*Real.pi^2)/t)))

def EtaIdentity : Prop :=
  ∀ t : ℝ, 0 < t →
  etaProduct (Real.exp (-t)) =
    Real.sqrt (2*Real.pi/t) * Real.exp (t/24 - Real.pi^2/(6*t)) *
      etaProduct (Real.exp (-((4*Real.pi^2)/t)))

def ThetaZeroIdentity : Prop :=
  ∀ t : ℝ, 0 < t → B 0 (Real.exp (-t)) = common t * (1 + thetaTail 1 t)

def ThetaOneIdentity : Prop :=
  ∀ t : ℝ, 0 < t → B 2 (Real.exp (-t)) =
    common t * (1 + thetaTail 3 t) * alpha * Real.exp (2*t/5)

theorem small_eta_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < etaProduct (Real.exp (-(c/t))) :=
  etaProduct_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hc ht)))

theorem common_pos {t : ℝ} (ht : 0 < t) : 0 < common t := by
  have ha := alpha_pos
  have hp := Real.pi_pos
  exact div_pos (by positivity) (small_eta_pos (by positivity) ht)

theorem theta_zero_pos (hz : ThetaZeroIdentity) {t : ℝ} (ht : 0 < t) :
    0 < 1+thetaTail 1 t := by
  have h := B_pos (Real.exp_pos (-t)) (Real.exp_lt_one_iff.mpr (by linarith)) 0
  rw [hz t ht] at h
  exact pos_of_mul_pos_right h (common_pos ht).le

theorem theta_one_pos (ho : ThetaOneIdentity) {t : ℝ} (ht : 0 < t) :
    0 < 1+thetaTail 3 t := by
  have h := B_pos (Real.exp_pos (-t)) (Real.exp_lt_one_iff.mpr (by linarith)) 2
  rw [ho t ht] at h
  have h' := pos_of_mul_pos_left (pos_of_mul_pos_left h (Real.exp_pos _).le) alpha_pos.le
  exact pos_of_mul_pos_right h' (common_pos ht).le

theorem eta_remainder (he : EtaIdentity) {t : ℝ} (ht : 0 < t) :
    etaError t = Real.log (etaProduct (Real.exp (-((4*Real.pi^2)/t)))) := by
  have hp := Real.pi_pos
  have hP := small_eta_pos (show 0 < 4*Real.pi^2 by positivity) ht
  rw [etaError, he t ht, Real.log_mul (by positivity) hP.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt (by positivity), Real.log_exp]
  ring

theorem zero_remainder (hz : ThetaZeroIdentity) {t : ℝ} (ht : 0 < t) :
    zeroError t = Real.log (1+thetaTail 1 t) -
      Real.log (etaProduct (Real.exp (-((2*Real.pi^2)/t)))) := by
  have hp := Real.pi_pos
  have ha := alpha_pos
  have hP := small_eta_pos (show 0 < 2*Real.pi^2 by positivity) ht
  rw [zeroError, hz t ht, Real.log_mul (common_pos ht).ne' (theta_zero_pos hz ht).ne',
    common, Real.log_div (by positivity) hP.ne', Real.log_div (by positivity) (by positivity),
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

theorem ratio_remainder (hz : ThetaZeroIdentity) (ho : ThetaOneIdentity)
    {t : ℝ} (ht : 0 < t) :
    (J alpha 1 (Real.exp (-t)))^5 * (Real.exp (-t))^2 - 1 =
      Real.exp (5 * (Real.log (1+thetaTail 3 t) - Real.log (1+thetaTail 1 t))) - 1 := by
  have hq := Real.exp_pos (-t)
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb := J_one_pos alpha_pos hq hq1
  have hr : Real.log (J alpha 1 (Real.exp (-t))) =
      Real.log (1+thetaTail 3 t) - Real.log (1+thetaTail 1 t) + 2*t/5 := by
    rw [J, mul_one, pow_one,
      Real.log_div (div_pos (B_pos hq hq1 _) (B_pos hq hq1 _)).ne' alpha_pos.ne',
      Real.log_div (B_pos hq hq1 _).ne' (B_pos hq hq1 _).ne', ho t ht, hz t ht]
    have hC := common_pos ht
    have h3 := theta_one_pos ho ht
    have h1 := theta_zero_pos hz ht
    have ha := alpha_pos
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (mul_pos hC h3).ne' ha.ne',Real.log_mul hC.ne' h3.ne',
        Real.log_mul hC.ne' h1.ne', Real.log_exp]
    ring
  have h := Real.exp_log (mul_pos (pow_pos hb 5) (pow_pos hq 2))
  rw [Real.log_mul (pow_pos hb 5).ne' (pow_pos hq 2).ne',Real.log_pow,Real.log_pow,hr,
    Real.log_exp] at h
  rw [← h]
  congr 2
  norm_num
  ring

end Ramanujan.Analytic
