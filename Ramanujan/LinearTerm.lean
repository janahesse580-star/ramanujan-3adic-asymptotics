import Ramanujan.Arithmetic

/-! The first coefficient of each integer shift is quadratic in the shift.
    Newton interpolation then gives the exact linear term of the regular log. -/
namespace Ramanujan
open PowerSeries Model

private noncomputable def firstPoly (x t : ℝ) : ℝ :=
  -t/5 + (x-2)/10*t*(t-1)

private theorem firstPoly_step (x t : ℝ) (hx : x + x^2 = 1) :
    firstPoly x t = x * firstPoly x (t+1) + x^2 * (t+1+firstPoly x (t+2)) := by
  unfold firstPoly
  linear_combination -(t^2*x-2*t^2+3*t*x+2*x)/10 * hx

private theorem shift_linear (j : ℕ) :
    realEmb (coeff Base 1 (intSeries a h5 j)) = firstPoly (realEmb a) j := by
  obtain ⟨h₀,h₁,hc,hs⟩ := intSeries_spec a ha h5
  induction j using Nat.twoStepInduction with
  | zero => simp [h₀, coeff_one, firstPoly]
  | one =>
    have e := congrArg (fun F => realEmb (coeff Base 1 F)) h₁
    norm_num [coeff_one_mul, coeff_one_pow, hc, coeff_one, coeff_X] at e
    rw [map_ofNat] at e
    norm_num [firstPoly]
    linear_combination e/5
  | more n ih ih' =>
    have hx := congrArg realEmb ha
    rw [map_add, map_pow, map_one] at hx
    have hn : (realEmb a)^2 ≠ 0 := by
      apply pow_ne_zero
      intro hz
      norm_num [hz] at hx
    have e := congrArg (fun F => realEmb (coeff Base 1 F)) (hs n)
    dsimp only at e
    rw [mul_assoc (C Base (a^2)), map_add, coeff_C_mul, coeff_C_mul] at e
    simp only [map_add, coeff_one_mul,
      coeff_one_pow, hc, constantCoeff_one, constantCoeff_X, add_zero, one_pow, mul_one,
      map_mul, map_pow, map_one, coeff_one, coeff_X, if_neg (by decide : (1:ℕ) ≠ 0),
      if_true, zero_add, map_natCast, ih, ih'] at e
    have hp := firstPoly_step (realEmb a) n hx
    rw [Nat.cast_add, Nat.cast_ofNat]
    apply mul_left_cancel₀ hn
    rw [Nat.cast_succ] at e
    linear_combination hp - e

private theorem root_weights :
    realEmb (coeff Base 1 (halfRoot h2)) = 1/2 ∧
    realEmb (coeff Base 2 (halfRoot h2)) = -1/8 := by
  obtain ⟨hc, h⟩ := halfRoot_spec h2
  rw [sq] at h
  have e₁ := congrArg (fun F => realEmb (coeff Base 1 F)) h
  have e₂ := congrArg (fun F => realEmb (coeff Base 2 F)) h
  norm_num [coeff_one_mul, hc, coeff_X, coeff_one] at e₁
  have v : realEmb (coeff Base 1 (halfRoot h2)) = 1/2 := by linear_combination e₁/2
  refine ⟨v, ?_⟩
  norm_num [jetCoeffTwoMul, hc, coeff_X, coeff_one, v] at e₂
  linear_combination e₂/2

private theorem half_linear : realEmb (coeff Base 1 H) = -(3 + Real.sqrt 5)/80 := by
  rw [H, halfSeries, coeff_mk, max_eq_left (by decide : 1 ≤ (2:ℕ))]
  change realEmb (∑ i ∈ Finset.range 6, coeff Base i (halfRoot h2) *
    diff (fun j => coeff Base 1 (intSeries a h5 j)) i 0) = _
  obtain ⟨w₁,w₂⟩ := root_weights
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_mul,
    w₁, w₂, diff, map_sub, shift_linear, firstPoly, realEmb_a, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem regular_linear : coeff ℝ 1 regularLog = Real.sqrt 5 / 40 := by
  have h := congrArg (constantCoeff Base) HU
  rw [map_mul, H_data.1, one_mul, eulerD_zero] at h
  rw [regularLog, map_sub, coeff_C_mul, coeff_X, if_pos rfl, coeff_logSeries 1 (by decide),
      cleared, pow_one, Nat.sub_self, Function.iterate_zero_apply, h, map_mul, half_linear]
  norm_num [map_ofNat]
  ring

/-- The degree-one numerator has the opposite sign to the later odd degrees. -/
theorem regular_one_residue :
    ∃ u : Base, coeff ℝ 1 regularLog = realEmb u ∧ rho u = d := by
  have h40 : IsUnit (40 : Base) := by
    rw [show (40 : Base) = 2^3 * 5 by ring]
    exact (h2.pow 3).mul h5
  let u := (↑(h40.unit⁻¹) : Base) * root5
  have hu : (40 : Base) * u = root5 := by
    have hi : (40 : Base) * (↑(h40.unit⁻¹) : Base) = 1 := h40.unit.mul_inv
    rw [show u = (↑(h40.unit⁻¹) : Base) * root5 from rfl, ← mul_assoc, hi, one_mul]
  refine ⟨u, ?_, ?_⟩
  · have hr := congrArg realEmb hu
    rw [map_mul, map_ofNat, realEmb_root] at hr
    rw [regular_linear]
    linear_combination -hr/40
  · have hr := congrArg rho hu
    have h3 : (3 : Res) = 0 := by simpa using (CharP.cast_eq_zero Res 3)
    have hi : (40 : Res) = 1 := by linear_combination 13*h3
    rw [map_mul, map_ofNat, rho_root5, hi, one_mul] at hr
    exact hr

theorem regular_one_order :
    coeff ℝ 1 regularLog ≠ 0 ∧ ∀ z : ℤ, HasThreeOrder (coeff ℝ 1 regularLog) z ↔ z = 0 := by
  obtain ⟨u,hu,hr⟩ := regular_one_residue
  have hn : rho u ≠ 0 := by
    rw [hr]
    intro e
    have h := hd
    rw [e, zero_pow (by decide), eq_comm] at h
    exact neg_ne_zero.mpr one_ne_zero h
  have ho : ExactOrder rho realEmb (coeff ℝ 1 regularLog) 0 := by
    refine ⟨u, 1, hn, by simp, ?_⟩
    rw [hu, map_one, zpow_zero]
  refine ⟨?_, fun z => ?_⟩
  · rw [regular_linear]
    exact div_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num)
  · rw [order_iff]
    exact ⟨fun hz => exact_unique rho realEmb realEmb_injective hz ho, fun hz => hz.symm ▸ ho⟩

end Ramanujan
