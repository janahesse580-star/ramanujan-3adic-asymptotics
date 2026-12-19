import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Real q-series for nonnegative half-integral shifts

For 0 < q < 1 the series B m q = G_{m/2}(q²) converges by the ratio test.
Subtracting the series at m + 2 cancels the last denominator factor.
-/

noncomputable section

namespace Ramanujan.Analytic

open Filter Topology

/-- The finite product (q²;q²)ₙ. -/
noncomputable def qDen (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - q ^ (2 * (j+1)))

/-- The summand for G_{m/2}(q²). -/
noncomputable def qTerm (m : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n * (2*n + m)) / qDen q n

/-- The original series with parameter b = m/2 and Q = q². -/
noncomputable def B (m : ℕ) (q : ℝ) : ℝ := ∑' n : ℕ, qTerm m q n

theorem qDen_succ (q : ℝ) (n : ℕ) :
    qDen q (n+1) = qDen q n * (1 - q ^ (2 * (n+1))) :=
  Finset.prod_range_succ _ _

theorem qTerm_zero (m : ℕ) (q : ℝ) : qTerm m q 0 = 1 := by simp [qTerm, qDen]

variable {q : ℝ}

private theorem factor_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < 1 - q ^ (2 * (n+1)) := by
  exact sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))

theorem qDen_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < qDen q n :=
  Finset.prod_pos fun j _ => factor_pos hq hq1 j

theorem qTerm_pos (hq : 0 < q) (hq1 : q < 1) (m n : ℕ) : 0 < qTerm m q n :=
  div_pos (pow_pos hq _) (qDen_pos hq hq1 _)

theorem qTerm_ratio (hq : 0 < q) (hq1 : q < 1) (m n : ℕ) :
    ‖qTerm m q (n+1)‖ / ‖qTerm m q n‖ =
      q ^ (4*n + m + 2) / (1 - q ^ (2 * (n+1))) := by
  have hp : (n+1)*(2*(n+1)+m) = 4*n+m+2 + n*(2*n+m) := by ring
  rw [Real.norm_of_nonneg (qTerm_pos hq hq1 _ _).le,
      Real.norm_of_nonneg (qTerm_pos hq hq1 _ _).le,
      qTerm, qTerm, qDen_succ, hp, pow_add, div_div_div_comm,
      mul_div_cancel_right₀ _ (pow_pos hq _).ne',
      mul_div_cancel_left₀ _ (qDen_pos hq hq1 _).ne']

/-- The ratio tends to zero for every shift, with no summability hypothesis. -/
theorem qTerm_summable (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    Summable (qTerm m q) := by
  apply summable_of_ratio_test_tendsto_lt_one zero_lt_one
  · exact Eventually.of_forall fun n => (qTerm_pos hq hq1 m n).ne'
  simp only [qTerm_ratio hq hq1]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have ht₁ : Tendsto (fun n : ℕ => q ^ (4*n + m + 2)) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun n => show n ≤ 4*n + m + 2 by omega) tendsto_id)
  have ht₂ : Tendsto (fun n : ℕ => q ^ (2 * (n+1))) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * (n+1) by omega) tendsto_id)
  have ht₃ : Tendsto (fun n : ℕ => 1 - q ^ (2*(n+1))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ht₂
  simpa only [Pi.div_def, zero_div] using ht₁.div ht₃ (by simp)

theorem B_pos (hq : 0 < q) (hq1 : q < 1) (m : ℕ) : 0 < B m q :=
  (qTerm_summable hq hq1 m).tsum_pos (fun n => (qTerm_pos hq hq1 m n).le)
    0 (qTerm_pos hq hq1 m 0)

theorem qTerm_step (hq : 0 < q) (hq1 : q < 1) (m n : ℕ) :
    qTerm m q (n+1) - qTerm (m+2) q (n+1) = q ^ (m+2) * qTerm (m+4) q n := by
  have hp : (n+1)*(2*(n+1)+(m+2)) = (n+1)*(2*(n+1)+m) + 2*(n+1) := by ring
  have he : (n+1)*(2*(n+1)+m) = (m+2) + n*(2*n+(m+4)) := by ring
  unfold qTerm
  rw [hp, pow_add, ← sub_div, ← mul_one_sub, qDen_succ,
    mul_div_mul_right _ _ (factor_pos hq hq1 n).ne', he, pow_add, mul_div_assoc]

/-- Exact recurrence on the open real interval (0,1). -/
theorem B_recurrence (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    B m q = B (m+2) q + q ^ (m+2) * B (m+4) q := by
  have h := qTerm_summable hq hq1 m
  have g := qTerm_summable hq hq1 (m+2)
  apply sub_eq_iff_eq_add'.mp
  unfold B
  rw [← h.tsum_sub g, (h.sub g).tsum_eq_zero_add, qTerm_zero, qTerm_zero,
      sub_self, zero_add, ← tsum_mul_left]
  exact tsum_congr (qTerm_step hq hq1 m)

end Ramanujan.Analytic
