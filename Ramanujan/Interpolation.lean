import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Newton interpolation at one half. Degrees 1 and 2 require just six
moments, but we define the entire integral series. -/
namespace Ramanujan
open PowerSeries
noncomputable section
variable {R F : Type*} [CommRing R] [Field F] [CharP F 3]

/-- The j-th forward difference evaluated at n. -/
noncomputable def diff (f : ℕ → R) : ℕ → ℕ → R
  | 0, n => f n
  | j + 1, n => diff f j (n+1) - diff f j n

/-- W expands the square root of 1+X. Taylor degree 2m+1 at order
m, using m=2 also for the first two orders. -/
def halfSeries (W : PowerSeries R) (G : ℕ → PowerSeries R) : PowerSeries R :=
  mk fun k => ∑ i ∈ Finset.range (2 * max 2 k + 2),
    coeff R i W * diff (fun j => coeff R k (G j)) i 0

theorem half_const (W : PowerSeries R) (hw : constantCoeff R W = 1)
    (G : ℕ → PowerSeries R) (hg : ∀ j, constantCoeff R (G j) = 1) :
    constantCoeff R (halfSeries W G) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, halfSeries, coeff_mk]
  change (∑ i ∈ Finset.range 6, coeff R i W *
    diff (fun j => coeff R 0 (G j)) i 0) = _
  simp [Finset.sum_range_succ, diff, coeff_zero_eq_constantCoeff_apply, hw, hg]

private theorem six_weights (ρ : R →+* F) (W : PowerSeries R)
    (hw : constantCoeff R W = 1) (hs : W ^ 2 = 1 + X) :
    ρ (coeff R 0 W) = 1 ∧ ρ (coeff R 1 W) = -1 ∧ ρ (coeff R 2 W) = 1 ∧
    ρ (coeff R 3 W) = 1 ∧ ρ (coeff R 4 W) = -1 ∧ ρ (coeff R 5 W) = 1 := by
  have h3 : (3:F) = 0 := by simpa using (CharP.cast_eq_zero F 3)
  have hh (n : ℕ) :
      (∑ i ∈ Finset.range n.succ, ρ (coeff R i W) * ρ (coeff R (n-i) W)) =
        ρ (coeff R n (1 + X)) := by
    rw [← hs, sq, coeff_mul, map_sum]
    simp only [map_mul]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ρ (coeff R i W) * ρ (coeff R j W)) n).symm
  have h0 : ρ (coeff R 0 W) = 1 := by rw [coeff_zero_eq_constantCoeff_apply,hw,map_one]
  have h1 : ρ (coeff R 1 W) = -1 := by
    have e := hh 1
    norm_num [Finset.sum_range_succ, coeff_X, coeff_one, h0, hw] at e
    linear_combination -e + (ρ (coeff R 1 W)) * h3
  have h2 : ρ (coeff R 2 W) = 1 := by
    have e := hh 2
    norm_num [Finset.sum_range_succ, coeff_X, coeff_one, h0,h1,hw] at e
    linear_combination -e + (ρ (coeff R 2 W)) * h3
  have h3' : ρ (coeff R 3 W) = 1 := by
    have e := hh 3
    norm_num [Finset.sum_range_succ, coeff_X, coeff_one, h0,h1,h2,hw] at e
    linear_combination -e + (ρ (coeff R 3 W)-1) * h3
  have h4 : ρ (coeff R 4 W) = -1 := by
    have e := hh 4
    norm_num [Finset.sum_range_succ, coeff_X, coeff_one, h0,h1,h2,h3',hw] at e
    linear_combination -e + (ρ (coeff R 4 W)) * h3
  have h5 : ρ (coeff R 5 W) = 1 := by
    have e := hh 5
    norm_num [Finset.sum_range_succ, coeff_X, coeff_one, h0,h1,h2,h3',h4,hw] at e
    linear_combination -e + (ρ (coeff R 5 W)+1) * h3
  exact ⟨h0,h1,h2,h3',h4,h5⟩

theorem half_low (ρ : R →+* F) (W : PowerSeries R)
    (hw : constantCoeff R W = 1) (hs : W ^ 2 = 1 + X)
    (G : ℕ → PowerSeries R) (k : ℕ) (hk : k ≤ 2) :
    ρ (coeff R k (halfSeries W G)) = ρ (coeff R k (G 5)) := by
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := six_weights ρ W hw hs
  have h3 : (3:F) = 0 := by simpa using (CharP.cast_eq_zero F 3)
  rw [halfSeries, coeff_mk, max_eq_left hk]
  change ρ (∑ i ∈ Finset.range 6, coeff R i W *
    diff (fun j => coeff R k (G j)) i 0) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
    w0,w1,w2,w3,w4,w5,diff,map_sub]
  norm_num
  linear_combination (3 * ρ (coeff R k (G 1)) - 6 * ρ (coeff R k (G 2)) +
    5 * ρ (coeff R k (G 3)) - 2 * ρ (coeff R k (G 4))) * h3
end
end Ramanujan

