import Ramanujan.Decay

namespace Ramanujan.Analytic

private noncomputable def thetaRate : ℝ := Real.pi ^ 2 / 5

private noncomputable def thetaRatio (t : ℝ) : ℝ := Real.exp (-(thetaRate/t))

private noncomputable def thetaFactor (r : ℕ) : ℝ := |(Real.cos (r*Real.pi/10))⁻¹|

private theorem thetaRate_pos : 0 < thetaRate := by
  unfold thetaRate
  positivity

private theorem thetaRatio_lt_one {t : ℝ} (ht : 0 < t) : thetaRatio t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos thetaRate_pos ht))

/-- Replacing the quadratic exponent by a linear one gives a geometric bound. -/
private theorem theta_bound (r : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖thetaTerm r t n‖ ≤ thetaFactor r * thetaRatio t * thetaRatio t ^ n := by
  rw [Real.norm_eq_abs, thetaTerm, abs_mul, abs_of_pos (Real.exp_pos _),
    div_eq_mul_inv (Real.cos _) _, abs_mul, mul_assoc (thetaFactor r), ← pow_succ']
  apply mul_le_mul _ _ (Real.exp_pos _).le (abs_nonneg _)
  · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · unfold thetaRatio
    rw [← Real.exp_nat_mul, Nat.cast_succ, Real.exp_le_exp, div_mul_eq_div_div,
      mul_assoc, mul_comm ((n : ℝ) + 1) (-(thetaRate/t))]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (div_pos thetaRate_pos ht).le)
    exact le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem theta_summable (r : ℕ) {t : ℝ} (ht : 0 < t) : Summable (thetaTerm r t) :=
  Summable.of_norm_bounded _
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (thetaRatio_lt_one ht)).mul_left
      (thetaFactor r * thetaRatio t)) (theta_bound r ht)

theorem theta_tiny (r : ℕ) : Tiny (thetaTail r) := by
  have hk : 0 ≤ thetaFactor r := abs_nonneg _
  refine ⟨thetaRate, thetaFactor r * 2, thetaRate, thetaRate_pos, by positivity, thetaRate_pos, ?_⟩
  intro t ht ht'
  have hz : 0 ≤ thetaRatio t := (Real.exp_pos _).le
  have hz' : thetaRatio t ≤ 1/2 := by
    rw [thetaRatio, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (thetaRate/t), (one_le_div ht).mpr ht']
  have hgeom : (1-thetaRatio t)⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (show (0:ℝ) < 1/2 by norm_num)
      (show 1/2 ≤ 1-thetaRatio t by linarith)
    norm_num [one_div] at h
    exact h
  have hg := (summable_geometric_of_lt_one hz (thetaRatio_lt_one ht)).mul_left
    (thetaFactor r * thetaRatio t)
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) (theta_bound r ht)
  rw [thetaTail, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n, ‖thetaTerm r t n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, thetaFactor r * thetaRatio t * thetaRatio t ^ n :=
      hs.tsum_le_tsum (theta_bound r ht) hg
    _ = thetaFactor r * thetaRatio t * (1-thetaRatio t)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hz (thetaRatio_lt_one ht)]
    _ ≤ thetaFactor r * thetaRatio t * 2 :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg hk hz)
    _ = thetaFactor r * 2 * thetaRatio t := by ring

end Ramanujan.Analytic
