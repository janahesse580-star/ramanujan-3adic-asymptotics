import Ramanujan.Arithmetic

/-! Clear the power of ten in a residue witness to obtain two integer coordinates. -/
namespace Ramanujan
open Model

private theorem realEmb_coords (z : Zsqrtd 5) :
    realEmb (algebraMap (Zsqrtd 5) Base z) = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 5 := by
  rw [realEmb, IsLocalization.Away.lift_eq]
  rfl

/-- Express the residue in the positive real embedding, with an ordinary integer
pair and a power of ten as the only data in the correction term. -/
theorem explicit_residue (u : Model.Base) (k : ℕ)
    (h : Model.rho u = (if k % 2 = 0 then 1 else -Model.d)) :
    ∃ a b : ℤ, ∃ N : ℕ, Model.realEmb u =
      (if k % 2 = 0 then (1:ℝ) else -Real.sqrt 5) +
        3 * ((a:ℝ) + (b:ℝ) * Real.sqrt 5) / (10:ℝ)^N := by
  let r : Base := if k % 2 = 0 then 1 else -root5
  have hr : rho u = rho r := by
    rw [h]
    unfold r
    split <;> simp [rho_root5]
  have he : realEmb r = (if k % 2 = 0 then (1:ℝ) else -Real.sqrt 5) := by
    unfold r
    split <;> simp [realEmb_root]
  obtain ⟨w, hw⟩ := (rho_kernel (u-r)).mp (by rw [map_sub, hr, sub_self])
  obtain ⟨N,z,hz⟩ := IsLocalization.Away.surj (10 : Zsqrtd 5) w
  refine ⟨z.re, z.im, N, ?_⟩
  have hm := congrArg realEmb hz
  rw [map_mul, map_pow, map_ofNat, map_ofNat, realEmb_coords] at hm
  have hs := congrArg realEmb hw
  rw [map_sub, map_mul, map_ofNat, he] at hs
  rw [← hm, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (10:ℝ) ≠ 0))]
  exact sub_eq_iff_eq_add'.mp hs

end Ramanujan
