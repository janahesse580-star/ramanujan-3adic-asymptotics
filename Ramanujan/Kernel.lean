import Ramanujan.Model

/-!
# Kernel of reduction at the inert prime 3

A vanishing residue forces the sum of the squares of both integral
coordinates to vanish modulo 3. This forces each coordinate to vanish
separately. Localizing at 10 leaves the same divisibility criterion.
-/

namespace Ramanujan.Model

private theorem anisotropic :
    ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  decide

/-- The reduction on ℤ[√5] has kernel the principal ideal (3). -/
theorem red_kernel (z : Zsqrtd 5) : red z = 0 ↔ (3 : Zsqrtd 5) ∣ z := by
  constructor
  · intro hz
    rw [red_apply] at hz
    have hs : ((z.re ^ 2 + z.im ^ 2 : ℤ) : Res) = 0 := by
      rw [Int.cast_add, Int.cast_pow, Int.cast_pow]
      linear_combination ((z.re : Res) - (z.im : Res)*d)*hz + (z.im : Res)^2*hd
    have ht : ((z.re ^ 2 + z.im ^ 2 : ℤ) : ZMod 3) = 0 :=
      (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mpr
        ((CharP.intCast_eq_zero_iff Res 3 _).mp hs)
    rw [Int.cast_add, Int.cast_pow, Int.cast_pow] at ht
    have h := anisotropic _ _ ht
    rw [CharP.intCast_eq_zero_iff (ZMod 3) 3, CharP.intCast_eq_zero_iff (ZMod 3) 3] at h
    simpa using (Zsqrtd.intCast_dvd (↑(3 : ℕ)) z).mpr h
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_ofNat, CharP.ofNat_eq_zero Res 3, zero_mul]

/-- A residue vanishes exactly on multiples of 3 in ℤ[√5, 1/10]. -/
theorem rho_kernel (x : Base) : rho x = 0 ↔ (3 : Base) ∣ x := by
  constructor
  · intro hx
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (10 : Zsqrtd 5) x
    have hred : red z = 0 := by rw [← rho_map, ← hz, map_mul, hx, zero_mul]
    have hu := IsLocalization.Away.algebraMap_pow_isUnit (S := Base) (10 : Zsqrtd 5) n
    apply hu.dvd_mul_right.mp
    rw [hz]
    have hv := map_dvd (algebraMap (Zsqrtd 5) Base) ((red_kernel z).mp hred)
    rwa [map_ofNat] at hv
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_ofNat, CharP.ofNat_eq_zero Res 3, zero_mul]

end Ramanujan.Model
