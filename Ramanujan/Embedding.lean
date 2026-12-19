import Ramanujan.Model
import Mathlib.Data.Real.Sqrt

/-! Embedding of the explicit coefficient ring via the positive square root. -/
namespace Ramanujan.Model
noncomputable section

private def posRoot : { r : ℝ // r * r = ((5 : ℤ) : ℝ) } :=
  ⟨Real.sqrt 5, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

private def posMap : Zsqrtd 5 →+* ℝ := Zsqrtd.lift posRoot

private theorem nonsquare (n : ℤ) : (5 : ℤ) ≠ n * n := by
  intro h
  have h' : (5 : ℕ) = n.natAbs * n.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs h
  by_cases p : n.natAbs ≤ 2
  · have := Nat.mul_self_le_mul_self p
    omega
  · have := Nat.mul_self_le_mul_self (show 3 ≤ n.natAbs by omega)
    omega

private theorem ten : IsUnit (posMap 10) := by
  rw [map_ofNat]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

def realEmb : Base →+* ℝ := IsLocalization.Away.lift (10 : Zsqrtd 5) ten

theorem realEmb_injective : Function.Injective realEmb := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (10 : Zsqrtd 5)) realEmb).2
  intro x y
  refine ⟨congrArg realEmb, ?_⟩
  intro h
  rw [realEmb, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  exact congrArg _ (Zsqrtd.lift_injective posRoot nonsquare h)

theorem realEmb_root : realEmb root5 = Real.sqrt 5 := by
  rw [root5, realEmb, IsLocalization.Away.lift_eq, posMap, Zsqrtd.lift_apply_apply]
  simp [Zsqrtd.sqrtd,posRoot]

theorem realEmb_a : realEmb a = (Real.sqrt 5 - 1)/2 := by
  have e := congrArg realEmb two_a
  rw [map_mul, map_ofNat, map_sub, map_one, realEmb_root] at e
  linear_combination e / 2

end
end Ramanujan.Model

