import Ramanujan.Euler
import Ramanujan.Alternating
import Ramanujan.Lattice
import Ramanujan.WatsonDefs
import Ramanujan.Normalize

/-! The two orders of summation give the Euler product times the
original F, and the single series for B 1, respectively. -/
namespace Ramanujan.Analytic

variable {q : ℝ}

private theorem even_tri (m : ℕ) : tri (2*m) = m*(2*m+1) := by
  rw [tri, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem even_odd_sum (hq : 0 < q) (hq1 : q < 1)
    (he : ∀ m : ℕ, alternating q (2*m) = (qDen q m)⁻¹)
    (ho : ∀ m : ℕ, alternating q (2*m+1) = 0) :
    HasSum (fun m => q^(tri m) * alternating q m) (B 1 q) := by
  have h0 : HasSum (fun m => q^(tri (2*m)) * alternating q (2*m)) (B 1 q) := by
    simp only [he,even_tri,← div_eq_mul_inv]
    exact (qTerm_summable hq hq1 1).hasSum
  have h1 : HasSum (fun m => q^(tri (2*m+1)) * alternating q (2*m+1)) 0 := by
    simp only [ho,mul_zero]
    exact hasSum_zero
  rw [← add_zero (B 1 q)]
  exact HasSum.even_add_odd h0 h1

private theorem row_sum (hs : Summable (lattice q))
    (h : ∀ n, (∑' k, eulerTerm q n k) = etaProduct q / poch q n) :
    (∑' p, lattice q p) = original q * etaProduct q := by
  rw [hs.tsum_prod,original,← tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [lattice, tsum_mul_left, h, vTerm, fTerm, tri]
  simp only [div_eq_mul_inv,inv_pow,sq]
  ring

/-- Watson's transformation on the full open unit interval. -/
theorem watson : WatsonIdentity := by
  intro q hq hq1
  have h := lattice_group hq hq1
  have h' := even_odd_sum hq hq1 (alternating_even hq hq1) (alternating_odd hq hq1)
  apply (eq_div_iff (etaProduct_pos hq hq1).ne').mpr
  exact (row_sum (lattice_summable hq hq1) (euler_sum hq hq1)).symm.trans (h.unique h')

end Ramanujan.Analytic
