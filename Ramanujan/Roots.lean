import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Normalized roots of formal series

For every commutative ring in which m is a unit, every series of
constant term 1 has a unique m-th root of constant term 1.
This applies to the interpolation weights (m = 2) and the first
Rogers–Ramanujan ratio (m = 5).
-/

namespace Ramanujan
open PowerSeries

variable {R : Type*} [CommRing R]

private theorem coeff_at_order (v : R⟦X⟧) (n : ℕ) :
    coeff R n (X ^ n * v) = constantCoeff R v := by
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul v n 0

private theorem geom_const (m : ℕ) (A B : R⟦X⟧)
    (a : constantCoeff R A = 1) (b : constantCoeff R B = 1) :
    constantCoeff R (∑ i ∈ Finset.range m, A ^ i * B ^ (m - 1 - i)) = (m : R) := by
  simp [a, b]

/-- If two normalized series first differ in degree n, their m-th powers
differ there by m times the original difference. -/
private theorem root_step (m n : ℕ) (A B : R⟦X⟧)
    (a : constantCoeff R A = 1) (b : constantCoeff R B = 1)
    (h : ∀ i < n, coeff R i A = coeff R i B) :
    coeff R n (A ^ m) - coeff R n (B ^ m) = (m : R) * (coeff R n A - coeff R n B) := by
  obtain ⟨v, hv⟩ : X ^ n ∣ A - B :=
    X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, h i hi, sub_self]
  rw [← map_sub, ← geom_sum₂_mul, ← map_sub, hv, mul_left_comm, coeff_at_order,
      coeff_at_order, map_mul, geom_const m A B a b]

private noncomputable def rootCoeff (m : ℕ) (hm : IsUnit (m : R)) (P : R⟦X⟧) :
    ℕ → R
  | 0 => 1
  | n+1 =>
    let B : R⟦X⟧ := mk fun i => if _hi : i < n+1 then rootCoeff m hm P i else 0
    (↑(hm.unit⁻¹) : R) * (coeff R (n+1) P - coeff R (n+1) (B ^ m))
termination_by n => n

theorem root_exists (m : ℕ) (hm : IsUnit (m : R)) (P : R⟦X⟧)
    (hp : constantCoeff R P = 1) :
    ∃ W : R⟦X⟧, constantCoeff R W = 1 ∧ W ^ m = P := by
  let W : R⟦X⟧ := mk (rootCoeff m hm P)
  have hw : constantCoeff R W = 1 := by
    unfold W
    rw [constantCoeff_mk, rootCoeff]
  refine ⟨W, hw, PowerSeries.ext ?_⟩
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        map_pow, hw, one_pow, hp]
  | succ n =>
    let B : R⟦X⟧ := mk fun i => if _hi : i < n+1 then rootCoeff m hm P i else 0
    have h : ∀ i < n+1, coeff R i W = coeff R i B := by
      intro i hi
      simp only [W, B, coeff_mk, dif_pos hi]
    have hb : constantCoeff R B = 1 := by
      simpa only [coeff_zero_eq_constantCoeff_apply, hw] using (h 0 (Nat.succ_pos n)).symm
    have cb : coeff R (n+1) B = 0 := by simp [B]
    have cw : coeff R (n+1) W =
        (↑(hm.unit⁻¹) : R) * (coeff R (n+1) P - coeff R (n+1) (B ^ m)) := by
      unfold W
      rw [coeff_mk, rootCoeff]
    have hi : (m : R) * (↑(hm.unit⁻¹) : R) = 1 := by
      exact hm.unit.mul_inv
    have hs := root_step m (n+1) W B hw hb h
    rw [cw, cb, sub_zero, ← mul_assoc, hi, one_mul] at hs
    exact sub_left_inj.mp hs

theorem root_unique (m : ℕ) (hm : IsUnit (m : R)) (A B : R⟦X⟧)
    (ha : constantCoeff R A = 1) (hb : constantCoeff R B = 1)
    (hpow : A ^ m = B ^ m) : A = B := by
  have hu : IsUnit (∑ i ∈ Finset.range m, A ^ i * B ^ (m - 1 - i)) :=
    isUnit_iff_constantCoeff.mpr ((geom_const m A B ha hb).symm ▸ hm)
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [geom_sum₂_mul, hpow, sub_self, mul_zero]

end Ramanujan
