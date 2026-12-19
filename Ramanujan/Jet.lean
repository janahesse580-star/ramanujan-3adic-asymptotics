import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The Euler derivation acts on the first three reduced coefficients in characteristic
three. This permits a proof of the residues for all orders, even for an arbitrary
integral tail of the power series. The variable in this module is X = Q - 1.
-/

namespace Ramanujan

open PowerSeries

variable {R F : Type*} [CommRing R] [Field F] [CharP F 3]

/-- Differentiation with respect to log Q in the variable X = Q - 1. -/
noncomputable def eulerD (f : PowerSeries R) : PowerSeries R :=
  (1 + X) * PowerSeries.derivative R f

theorem eulerD_zero (f : PowerSeries R) :
    constantCoeff R (eulerD f) = coeff R 1 f := by
  rw [eulerD, map_mul, map_add, constantCoeff_one, constantCoeff_X, add_zero, one_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp

theorem eulerD_one (f : PowerSeries R) :
    coeff R 1 (eulerD f) = coeff R 1 f + 2 * coeff R 2 f := by
  rw [eulerD, add_mul, one_mul, map_add, coeff_succ_X_mul 0, coeff_derivative,
    coeff_derivative]
  norm_num
  ring

theorem eulerD_two (f : PowerSeries R) :
    coeff R 2 (eulerD f) = 2 * coeff R 2 f + 3 * coeff R 3 f := by
  rw [eulerD, add_mul, one_mul, map_add, coeff_succ_X_mul 1, coeff_derivative,
    coeff_derivative]
  norm_num
  ring

theorem jetCoeffTwoMul (f g : PowerSeries R) :
    coeff R 2 (f * g) =
    constantCoeff R f * coeff R 2 g + coeff R 1 f * coeff R 1 g +
      coeff R 2 f * constantCoeff R g := by
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by rfl
  rw [coeff_mul, h, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [coeff_zero_eq_constantCoeff, add_assoc]
  · decide
  · decide

private theorem residueThree : (3 : F) = 0 := by
  simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero F 3

private theorem residueTwo : (2 : F) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  rw [show (2:F) + 1 = 3 by ring, residueThree]

/-- No bound on the number of iterations. In the reduction the first three
    coefficients transform as (x,y,z) ↦ (y, y-z, -z). -/
theorem eulerD_period (ρ : R →+* F) (f : PowerSeries R) (n : ℕ) :
    ρ (constantCoeff R (eulerD^[n+3] f)) =
      ρ (constantCoeff R (eulerD^[n+1] f)) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', eulerD_zero, eulerD_one, eulerD_one, eulerD_two,
    eulerD_zero]
  simp only [map_add, map_mul, map_ofNat, residueThree, residueTwo]
  ring

/-- All-order residue theorem for the Euler logarithmic derivative U of H.
    The power (-2)^k changes variables from log Q to t for Q = exp(-2t). -/
theorem logJet (ρ : R →+* F) (d : F) (hd : d^2 = -1) (H U : PowerSeries R)
    (h0 : constantCoeff R H = 1) (h1 : ρ (coeff R 1 H) = d)
    (h2 : ρ (coeff R 2 H) = d) (hu : H * U = eulerD H) (n : ℕ) :
    ρ ((-2:R)^(n+2) * constantCoeff R (eulerD^[n+1] U)) =
      if n % 2 = 0 then 1 else -d := by
  have hdd : d * d = -1 := by rwa [← pow_two]
  have u0 : ρ (constantCoeff R U) = d := by
    have e : ρ (constantCoeff R (H * U)) = ρ (constantCoeff R (eulerD H)) := by rw [hu]
    rw [map_mul, h0, one_mul, eulerD_zero, h1] at e
    exact e
  have u1 : ρ (coeff R 1 U) = 1 := by
    have e : ρ (coeff R 1 (H * U)) = ρ (coeff R 1 (eulerD H)) := by rw [hu]
    rw [coeff_one_mul, h0, mul_one, eulerD_one, map_add, map_mul, h1, u0, hdd,
      map_add, h1, map_mul, map_ofNat, residueTwo, h2, neg_one_mul, add_neg_cancel] at e
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at e
    exact e
  have u2 : ρ (coeff R 2 U) = d + 1 := by
    have e : ρ (coeff R 2 (H * U)) = ρ (coeff R 2 (eulerD H)) := by rw [hu]
    rw [jetCoeffTwoMul, h0, one_mul, eulerD_two] at e
    simp only [map_add, map_mul, h1, h2, u0, u1, mul_one, hdd, map_ofNat, residueThree,
      residueTwo, neg_one_mul, zero_mul, add_zero] at e
    calc
      _ = ρ (coeff R 2 U) + d + -1 - d + 1 := by ring
      _ = -d - d + 1 := by rw [e]
      _ = d + 1 := by rw [show -d - d = -(2:F)*d by ring, residueTwo, neg_neg, one_mul]
  rw [map_mul, map_pow, map_neg, map_ofNat, residueTwo, neg_neg, one_pow, one_mul]
  induction n using Nat.twoStepInduction with
  | zero =>
      change ρ (constantCoeff R (eulerD U)) = 1
      rw [eulerD_zero, u1]
  | one =>
      change ρ (constantCoeff R (eulerD (eulerD U))) = -d
      rw [eulerD_zero, eulerD_one, map_add, u1, map_mul, map_ofNat, residueTwo, u2]
      ring
  | more n ih _ =>
      rw [Nat.add_mod_right, eulerD_period]
      exact ih

end Ramanujan
