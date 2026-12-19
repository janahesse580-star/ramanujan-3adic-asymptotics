import Ramanujan.TimeDefs

/-!
# Uniqueness at the positive end of the time coordinate

Two estimates of order k are compared on their common interval. Having
matched the coefficients below k, we divide by t^k and take t to zero.
-/
namespace Ramanujan.Analytic

open PowerSeries Filter Topology

variable {f : ℝ → ℝ} {S T : PowerSeries ℝ} {k : ℕ}

/-- Only coefficients of degree at most k enter the order k estimate. -/
theorem TimeAt.same (hs : TimeAt f S k)
    (he : ∀ n : ℕ, n ≤ k → coeff ℝ n S = coeff ℝ n T) : TimeAt f T k := by
  obtain ⟨C,hC,δ,hδ,hh⟩ := hs
  refine ⟨C,hC,δ,hδ,fun t ht ht' => ?_⟩
  have hp : polyEval S k t = polyEval T k t := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [he n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  rw [← hp]
  exact hh t ht ht'

private theorem time_last (hs : TimeAt f S k) (ht : TimeAt f T k)
    (he : ∀ n : ℕ, n < k → coeff ℝ n S = coeff ℝ n T) :
    coeff ℝ k S = coeff ℝ k T := by
  obtain ⟨C,_,δ,hδ,hc⟩ := hs
  obtain ⟨D,_,ε,hε,hd⟩ := ht
  have hp (t : ℝ) : polyEval S k t - polyEval T k t =
      (coeff ℝ k S - coeff ℝ k T) * t^k := by
    have h : (∑ i ∈ Finset.range k, coeff ℝ i S * t^i) =
        ∑ i ∈ Finset.range k, coeff ℝ i T * t^i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i (Finset.mem_range.mp hi)]
    rw [polyEval, polyEval, Finset.sum_range_succ, Finset.sum_range_succ, h,
        add_sub_add_left_eq_sub, sub_mul]
  have lim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have bound : Tendsto (fun t : ℝ => (C+D)*t) (𝓝[>] 0) (𝓝 ((C+D)*0)) :=
    tendsto_const_nhds.mul lim
  rw [mul_zero] at bound
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto bound
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hε] with t h₁ h₂
  apply le_of_mul_le_mul_right _ (pow_pos h₁.1 k)
  have h := abs_sub_le (polyEval S k t) (f t) (polyEval T k t)
  rw [hp, abs_mul, abs_pow, abs_of_pos h₁.1, abs_sub_comm (polyEval S k t)] at h
  refine (h.trans (add_le_add (hc t h₁.1 h₁.2.le) (hd t h₂.1 h₂.2.le))).trans ?_
  rw [← add_mul, pow_succ', mul_assoc]

/-- Every real function has at most one such expansion as t tends to 0⁺. -/
theorem TimeExpansion.unique (hs : TimeExpansion f S) (ht : TimeExpansion f T) :
    S = T := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h k ih => exact time_last (hs k) (ht k) ih

end Ramanujan.Analytic
