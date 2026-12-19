import Ramanujan.Normalize

namespace Ramanujan.Analytic

/-- A bound by one exponentially small function near zero from the right. -/
def Tiny (f : ℝ → ℝ) : Prop :=
  ∃ c M δ : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    |f t| ≤ M * Real.exp (-(c/t))

/-- The tail of the Poisson-transformed theta series. The index starts at m=1. -/
noncomputable def thetaTerm (r : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  Real.cos ((2*((n : ℝ)+1)+1)*r*Real.pi/10) / Real.cos (r*Real.pi/10) *
  Real.exp (-(Real.pi^2/(5*t)) * ((n : ℝ)+1) * ((n : ℝ)+2))

noncomputable def thetaTail (r : ℕ) (t : ℝ) : ℝ :=
  ∑' n, thetaTerm r t n

theorem exp_power {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (n : ℕ) :
    Real.exp (-(c/t)) ≤ ((n.factorial:ℝ) / c^n) * t^n := by
  have hp : (0:ℝ) < n.factorial := by positivity
  have h := Real.pow_div_factorial_le_exp _ (div_pos hc ht).le n
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [inv_div,div_pow,div_div_eq_mul_div,div_mul_eq_mul_div]

theorem Tiny.flat {f : ℝ → ℝ} (h : Tiny f) : TimeExpansion f 0 := by
  obtain ⟨c,M,δ,hc,hM,hd,hb⟩ := h
  intro k
  refine ⟨M * ((k+1).factorial / c^(k+1)),by positivity,δ,hd,?_⟩
  intro t ht ht'
  simp only [polyEval,map_zero,zero_mul,Finset.sum_const_zero,sub_zero]
  exact (hb t ht ht').trans ((mul_le_mul_of_nonneg_left
    (exp_power hc ht (k+1)) hM).trans_eq (mul_assoc _ _ _).symm)

end Ramanujan.Analytic
