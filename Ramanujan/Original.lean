import Ramanujan.QSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence and positivity of the original series and Euler product

The ratio of successive terms of the original series tends to zero.
For the Euler product, absolute convergence of the logarithms proves
that the infinite product exists and has a strictly positive value.
-/

namespace Ramanujan.Analytic

open Filter Topology

/-- The q-Pochhammer symbol (q;q)ₙ. -/
noncomputable def poch (q : ℝ) (n : ℕ) := ∏ j ∈ Finset.range n, (1 - q^(j+1))

/-- The summand of Ramanujan's original F(q). -/
noncomputable def fTerm (q : ℝ) (n : ℕ) := q^(n*(n+1)/2) / (poch q n)^2

noncomputable def original (q : ℝ) := ∑' n : ℕ, fTerm q n

/-- The product (q;q)∞, with no prefactor q^(1/24). -/
noncomputable def etaProduct (q : ℝ) := ∏' j : ℕ, (1 - q^(j+1))

variable {q : ℝ}

private theorem pochFactor_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < 1 - q^(n+1) :=
  sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero _))

theorem poch_succ (q : ℝ) (n : ℕ) :
    poch q (n+1) = poch q n * (1 - q^(n+1)) :=
  Finset.prod_range_succ _ _

theorem poch_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < poch q n :=
  Finset.prod_pos fun j _ => pochFactor_pos hq hq1 j

theorem fTerm_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < fTerm q n :=
  div_pos (pow_pos hq _) (pow_pos (poch_pos hq hq1 n) 2)

theorem fTerm_ratio (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ‖fTerm q (n+1)‖ / ‖fTerm q n‖ = q^(n+1) / (1 - q^(n+1))^2 := by
  have ht : (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
    rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
  rw [Real.norm_of_nonneg (fTerm_pos hq hq1 _).le,
      Real.norm_of_nonneg (fTerm_pos hq hq1 _).le,
      fTerm, fTerm, poch_succ, ht, pow_add, mul_pow, div_div_div_comm,
      mul_div_cancel_left₀ _ (pow_pos hq _).ne',
      mul_div_cancel_left₀ _ (pow_pos (poch_pos hq hq1 _) _).ne']

theorem fTerm_summable (hq : 0 < q) (hq1 : q < 1) : Summable (fTerm q) := by
  apply summable_of_ratio_test_tendsto_lt_one zero_lt_one
  · exact Eventually.of_forall fun n => (fTerm_pos hq hq1 n).ne'
  simp only [fTerm_ratio hq hq1]
  have ht : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp
      (tendsto_atTop_mono (fun n => show n ≤ n+1 by omega) tendsto_id)
  have hd : Tendsto (fun n : ℕ => 1 - q^(n+1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ht
  simpa only [Pi.div_def, zero_div] using ht.div (hd.pow 2) (by simp)

theorem original_pos (hq : 0 < q) (hq1 : q < 1) : 0 < original q :=
  (fTerm_summable hq hq1).tsum_pos (fun n => (fTerm_pos hq hq1 n).le)
    0 (fTerm_pos hq hq1 0)

theorem etaLog_summable (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun j : ℕ => Real.log (1 - q^(j+1))) := by
  have hg : Summable (fun j : ℕ => q^(j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq1)
  apply Summable.of_norm_bounded _ (hg.div_const (1-q))
  intro j
  have hp := pochFactor_pos hq hq1 j
  have hn := Real.log_nonpos hp.le (sub_le_self 1 (pow_nonneg hq.le _))
  rw [Real.norm_eq_abs, abs_of_nonpos hn, ← Real.log_inv]
  calc
    _ ≤ (1 - q^(j+1))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    _ = q^(j+1) / (1-q^(j+1)) := by
      rw [← one_div, div_sub_one hp.ne', sub_sub_cancel]
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hq.le _)
      (sub_pos.mpr hq1) (sub_le_sub_left (pow_le_of_le_one hq.le hq1.le (by omega)) 1)

theorem etaProduct_hasProd (hq : 0 < q) (hq1 : q < 1) :
    HasProd (fun j : ℕ => 1 - q^(j+1))
      (Real.exp (∑' j : ℕ, Real.log (1 - q^(j+1)))) := by
  have he : Real.exp ∘ (fun j : ℕ => Real.log (1 - q^(j+1))) =
      (fun j : ℕ => 1 - q^(j+1)) := by
    funext j
    exact Real.exp_log (pochFactor_pos hq hq1 j)
  have hh := (etaLog_summable hq hq1).hasSum.rexp
  rw [he] at hh
  exact hh

theorem etaProduct_pos (hq : 0 < q) (hq1 : q < 1) : 0 < etaProduct q := by
  rw [etaProduct, (etaProduct_hasProd hq hq1).tprod_eq]
  exact Real.exp_pos _

theorem poch_tendsto (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (poch q) atTop (𝓝 (etaProduct q)) := by
  rw [etaProduct, (etaProduct_hasProd hq hq1).tprod_eq]
  exact (etaProduct_hasProd hq hq1).tendsto_prod_nat

end Ramanujan.Analytic
