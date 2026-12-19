import Ramanujan.Transfer
import Ramanujan.Arithmetic

/-!
# The concrete series constructed in Round 03 is the analytic half shift
under one explicitly stated asymptotic input about the first integral shift.

This module also states the unconditional interpolation error for the
explicit real series and the exact weights used by the arithmetic proof.
-/

namespace Ramanujan.Analytic
open PowerSeries Model

noncomputable def alpha : ℝ := realEmb a
noncomputable def weights : PowerSeries ℝ := PowerSeries.map realEmb (halfRoot h2)
noncomputable def shifts (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.map realEmb (intSeries a h5 j)
noncomputable def actualHalf (q : ℝ) := B 1 q / B 0 q / Real.sqrt alpha

theorem alpha_eq : alpha = (Real.sqrt 5 - 1)/2 := realEmb_a
theorem alpha_lower : 1/2 ≤ alpha := by
  rw [alpha_eq]
  have h : 2 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem alpha_pos : 0 < alpha := by linarith [alpha_lower]
theorem alpha_rel : alpha + alpha^2 = 1 := by
  simpa only [alpha,map_add,map_pow,map_one] using congrArg realEmb ha

private theorem const_map_one {S : PowerSeries Base} (h : constantCoeff Base S = 1) :
    constantCoeff ℝ (PowerSeries.map realEmb S) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h, map_one]

theorem weights_spec : constantCoeff ℝ weights = 1 ∧ weights^2 = 1+X := by
  obtain ⟨h0,hs⟩ := halfRoot_spec h2
  exact ⟨const_map_one h0, by rw [weights, ← map_pow,hs,map_add,map_one,map_X]⟩

theorem shifts_spec :
    shifts 0 = 1 ∧ constantCoeff ℝ (shifts 1) = 1 ∧
    shifts 1 ^ 5 * (1+X) = 1 ∧
    ∀ j : ℕ, shifts j = C ℝ alpha * shifts (j+1) +
      C ℝ (alpha^2) * (1+X)^(j+1) * shifts (j+2) := by
  obtain ⟨g0,g1,gc,gs⟩ := intSeries_spec a ha h5
  refine ⟨by rw [shifts, g0, map_one],const_map_one (gc 1),?_,?_⟩
  · simpa only [shifts,map_mul,map_pow,map_add,map_one,map_X] using
      congrArg (PowerSeries.map realEmb) g1
  · intro j
    simpa only [shifts,alpha,map_add,map_mul,map_pow,map_one,map_X,map_C] using
      congrArg (PowerSeries.map realEmb) (gs j)

theorem actualHalf_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < actualHalf q :=
  div_pos (div_pos (B_pos hq hq1 _) (B_pos hq hq1 _)) (Real.sqrt_pos.mpr alpha_pos)

/-- Unconditional bound for each order m on the entire open unit interval. -/
theorem actual_interpolation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q < 1 →
      |actualHalf q - interp weights alpha (2*m+2) q| ≤ C * (1-q^2)^(m+1) := by
  obtain ⟨K,hK,h⟩ := interpolation_bound weights weights_spec.1 weights_spec.2 m
  exact ⟨K,hK,fun q => h alpha q alpha_lower alpha_rel⟩

/-- The remaining input for the half-shift theorem, written without formal series.
It refers only to two true sums B₂ and B₀, not the unknown half shift B₁. -/
def ShiftFlat : Prop :=
  ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 1/2 ≤ q → q < 1 →
    |(B 2 q / B 0 q / alpha)^5 * q^2 - 1| ≤ M * (1-q^2)^(k+1)

theorem first_expansion (h : ShiftFlat) : Approximates (J alpha 1) (shifts 1) := by
  apply fifth_approx shifts_spec.2.1 shifts_spec.2.2.1
  · exact fun q hq hq1 => (J_one_pos alpha_pos (by linarith) hq1).le
  intro k
  obtain ⟨K,hK,hb⟩ := h k
  refine ⟨K,hK,fun q hq hq1 => ?_⟩
  have e : polyEval 1 k (q^2-1) = 1 := by simpa using polyEval_C 1 k (q^2-1)
  simp only [e, J, mul_one, pow_one]
  exact hb q hq hq1

theorem integral_expansion (h : ShiftFlat) : ∀ j, Approximates (J alpha j) (shifts j) :=
  int_approx alpha_pos shifts shifts_spec.1 shifts_spec.2.2.2 (first_expansion h)

/-- H is the very same power series used by Ramanujan.main. -/
theorem half_expansion (h : ShiftFlat) :
    Approximates actualHalf (PowerSeries.map realEmb H) := by
  rw [H,halfSeries_map]
  exact transfer_half alpha_lower alpha_rel weights_spec.1 weights_spec.2 (integral_expansion h)

/-- Every real power-series approximation of the actual half ratio agrees with H. -/
theorem half_unique (h : ShiftFlat) {S : PowerSeries ℝ} (hs : Approximates actualHalf S) :
    S = PowerSeries.map realEmb H :=
  hs.unique (half_expansion h)

end Ramanujan.Analytic
