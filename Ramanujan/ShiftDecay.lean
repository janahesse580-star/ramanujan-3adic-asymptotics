import Ramanujan.Decay

/-!
# From exponentially small errors in the time variable to estimates in q

Near q = 1, −log q is bounded by 2(1−q²). On the rest of [1/2,1) the
exact recurrence supplies a uniform bound on the normalized first shift.
-/
namespace Ramanujan.Analytic

private theorem shift_log_bound {q : ℝ} (hq : 1/2 ≤ q) (hq' : q < 1) :
    -Real.log q ≤ 2 * (1 - q^2) := by
  have hp : 0 < q := by linarith
  rw [← Real.log_inv]
  calc
    _ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    _ = (1-q)/q := by rw [sub_div,one_div,div_self hp.ne']
    _ ≤ 2 * (1-q) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq'.le)]
    _ ≤ _ := by nlinarith [mul_le_of_le_one_right hp.le hq'.le]

private theorem shift_uniform {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    |(B 2 q / B 0 q / alpha)^5 * q^2 - 1| ≤ 33 := by
  have hp := B_pos hq hq' 0
  have hu : B 2 q / B 0 q ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    rw [one_mul,B_recurrence hq hq' 0]
    exact le_add_of_nonneg_right (mul_nonneg (pow_pos hq _).le (B_pos hq hq' _).le)
  have hl : 0 ≤ B 2 q / B 0 q / alpha :=
    (div_pos (div_pos (B_pos hq hq' _) hp) alpha_pos).le
  have hb : B 2 q / B 0 q / alpha ≤ 2 :=
    (div_le_iff₀ alpha_pos).mpr (by linarith [alpha_lower])
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hl _) (sq_nonneg q)), abs_one]
  have h := mul_le_of_le_one_right (pow_nonneg hl 5) (pow_le_one₀ hq.le hq'.le (n:=2))
  linarith [pow_le_pow_left₀ hl hb 5]

/-- The normalized fifth-power defect in the time coordinate implies the
uniform estimates at every order needed by the integer shift recurrence. -/
theorem shift_of_tiny
    (h : Tiny (fun t => (J alpha 1 (Real.exp (-t)))^5 * (Real.exp (-t))^2 - 1)) :
    ShiftFlat := by
  obtain ⟨c,M,δ,hc,hM,hδ,he⟩ := h
  intro k
  let A := M * (((k+1).factorial : ℝ) / c^(k+1)) * 2^(k+1)
  let D := 33 * (2/δ)^(k+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A+D,add_nonneg hA hD,fun q hq hq' => ?_⟩
  have hp : 0 < q := by linarith
  have hu := sub_nonneg.mpr (pow_le_one₀ hp.le hq'.le (n:=2))
  have ht := neg_pos.mpr (Real.log_neg hp hq')
  have hb := shift_log_bound hq hq'
  by_cases hδ' : -Real.log q ≤ δ
  · have hn := he (-Real.log q) ht hδ'
    simp only [neg_neg, Real.exp_log hp, J, mul_one, pow_one] at hn
    refine (hn.trans (mul_le_mul_of_nonneg_left (exp_power hc ht (k+1)) hM)).trans ?_
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD : A ≤ A+D)
      (pow_nonneg hu _))
    have he' := pow_le_pow_left₀ ht.le hb (k+1)
    rw [mul_pow] at he'
    unfold A
    rw [mul_assoc _ (2^(k+1) : ℝ)]
    exact mul_le_mul_of_nonneg_left he' (by positivity)
  · apply (shift_uniform hp hq').trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA : D ≤ A+D)
      (pow_nonneg hu _))
    have he' : 1 ≤ 2/δ * (1-q^2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    unfold D
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ he')

end Ramanujan.Analytic
