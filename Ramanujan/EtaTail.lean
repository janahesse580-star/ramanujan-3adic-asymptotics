import Ramanujan.Decay

/-!
# Exponential decay of the transformed Euler product

An explicit geometric majorant for the logarithm gives the constants
M = 4 and δ = c in the bound for the argument exp(-c/t).
-/

namespace Ramanujan.Analytic

/-- A bound on the logarithm of the actual infinite product. -/
theorem eta_log_bound {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    |Real.log (etaProduct z)| ≤ z / (1-z)^2 := by
  rw [etaProduct, (etaProduct_hasProd hz hz1).tprod_eq, Real.log_exp, ← Real.norm_eq_abs]
  have hs : Summable (fun j : ℕ => ‖Real.log (1 - z^(j+1))‖) := by
    simpa only [Real.norm_eq_abs] using (etaLog_summable hz hz1).abs
  have hg : Summable (fun j : ℕ => z^j * z / (1-z)) :=
    ((summable_geometric_of_lt_one hz.le hz1).mul_right z).div_const _
  calc
    _ ≤ ∑' j : ℕ, ‖Real.log (1-z^(j+1))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, z^j * z / (1-z) := by
      refine hs.tsum_le_tsum ?_ hg
      intro j
      have hp : 0 < 1-z^(j+1) :=
        sub_pos.mpr (pow_lt_one₀ hz.le hz1 (Nat.succ_ne_zero j))
      have hn := Real.log_nonpos hp.le (sub_le_self 1 (pow_nonneg hz.le _))
      rw [Real.norm_eq_abs, abs_of_nonpos hn, ← Real.log_inv, ← pow_succ]
      calc
        _ ≤ (1-z^(j+1))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
        _ = z^(j+1) / (1-z^(j+1)) := by
          rw [← one_div, div_sub_one hp.ne', sub_sub_cancel]
        _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hz.le _)
          (sub_pos.mpr hz1) (sub_le_sub_left (pow_le_of_le_one hz.le hz1.le (by omega)) 1)
    _ = z / (1-z)^2 := by
      rw [tsum_div_const, tsum_mul_right, tsum_geometric_of_lt_one hz.le hz1,
          sq, div_mul_eq_div_div, div_eq_inv_mul z]

theorem eta_tiny {c : ℝ} (hc : 0 < c) :
    Tiny (fun t => Real.log (etaProduct (Real.exp (-(c/t))))) := by
  refine ⟨c, 4, c, hc, by norm_num, hc, ?_⟩
  intro t ht htc
  let z := Real.exp (-(c/t))
  have hz : 0 < z := Real.exp_pos _
  have hz2 : z ≤ 1/2 := by
    have he : 2 ≤ Real.exp (c/t) := by
      linarith [(one_le_div ht).mpr htc, Real.add_one_le_exp (c/t)]
    rw [show z = 1 / Real.exp (c/t) by rw [one_div, ← Real.exp_neg]]
    exact one_div_le_one_div_of_le (by norm_num) he
  have h4 : (1/2:ℝ)^2 ≤ (1-z)^2 := by
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  calc
    _ ≤ z / (1-z)^2 := eta_log_bound hz (by linarith)
    _ ≤ z / (1/2:ℝ)^2 := div_le_div_of_nonneg_left hz.le (by norm_num) h4
    _ = 4 * z := by ring

end Ramanujan.Analytic
