import Ramanujan.Roots

/-!
# Canonical integral series for the integer shifts

The initial fifth root and interpolation square root are normalized at
the origin.  The recurrence is solved forwards using the explicit inverse
of a and the power-series inverse of 1 + X.  These constructions only
require the indicated integers to be units in the coefficient ring.
-/

namespace Ramanujan
open PowerSeries

variable {R : Type*} [CommRing R]

/-- Formal square root of 1 + X with constant term 1. -/
noncomputable def halfRoot (h2 : IsUnit (2 : R)) : PowerSeries R :=
  (root_exists 2 (by simpa using h2) (1 + X : PowerSeries R) (by simp)).choose

theorem halfRoot_spec (h2 : IsUnit (2 : R)) :
    constantCoeff R (halfRoot h2) = 1 ∧ halfRoot h2 ^ 2 = 1 + X :=
  (root_exists 2 (by simpa using h2) (1 + X : PowerSeries R) (by simp)).choose_spec

private noncomputable def firstShift (h5 : IsUnit (5 : R)) : PowerSeries R :=
  (root_exists 5 (by simpa using h5) (invOfUnit (1 + X : PowerSeries R) 1)
    (by simp [constantCoeff_invOfUnit])).choose

private theorem firstShift_spec (h5 : IsUnit (5 : R)) :
    constantCoeff R (firstShift h5) = 1 ∧ firstShift h5 ^ 5 * (1 + X) = 1 := by
  have h : constantCoeff R (firstShift h5) = 1 ∧
      firstShift h5 ^ 5 = invOfUnit (1 + X) 1 :=
    (root_exists 5 (by simpa using h5) (invOfUnit (1 + X : PowerSeries R) 1)
      (by simp [constantCoeff_invOfUnit])).choose_spec
  refine ⟨h.1, ?_⟩
  rw [h.2, invOfUnit_mul _ _ (by simp)]

/-- Integer shifts, starting at 1 and the normalized fifth root of (1+X)⁻¹.
For a + a² = 1 one has a⁻¹ = 1 + a. -/
noncomputable def intSeries (a : R) (h5 : IsUnit (5 : R)) : ℕ → PowerSeries R
  | 0 => 1
  | 1 => firstShift h5
  | n+2 => (C R ((1 + a) ^ 2) * (invOfUnit (1 + X) 1) ^ (n + 1)) *
      (intSeries a h5 n - C R a * intSeries a h5 (n+1))

theorem intSeries_spec (a : R) (ha : a + a ^ 2 = 1) (h5 : IsUnit (5 : R)) :
    let G := intSeries a h5
    G 0 = 1 ∧ G 1 ^ 5 * (1 + X) = 1 ∧ (∀ j, constantCoeff R (G j) = 1) ∧
    (∀ n : ℕ, G n = C R a * G (n+1) + C R (a ^ 2) * (1 + X) ^ (n+1) * G (n+2)) := by
  have hai : a * (1 + a) = 1 := by rw [mul_add, mul_one, ← sq, ha]
  have hai2 : a ^ 2 * (1 + a) ^ 2 = 1 := by rw [← mul_pow, hai, one_pow]
  have haq : (1 : R) - a = a ^ 2 := sub_eq_iff_eq_add.mpr (by rw [add_comm, ha])
  refine ⟨by rw [intSeries], by rw [intSeries]; exact (firstShift_spec h5).2, ?_, ?_⟩
  · intro j
    induction j using Nat.twoStepInduction with
    | zero => rw [intSeries, constantCoeff_one]
    | one => rw [intSeries]; exact (firstShift_spec h5).1
    | more n ih ih' =>
      rw [intSeries.eq_3]
      simp only [map_mul, map_pow, map_sub, constantCoeff_C, constantCoeff_invOfUnit,
        inv_one, Units.val_one, one_pow, mul_one, ih, ih', haq]
      rw [mul_comm, hai2]
  · intro n
    have hcancel : (C R (a ^ 2) * (1 + X) ^ (n+1)) *
        (C R ((1+a) ^ 2) * (invOfUnit (1 + X) 1) ^ (n+1)) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul, hai2, map_one, one_mul, ← mul_pow,
        mul_invOfUnit _ _ (by simp), one_pow]
    rw [intSeries.eq_3, ← mul_assoc, hcancel, one_mul, add_sub_cancel]

end Ramanujan
