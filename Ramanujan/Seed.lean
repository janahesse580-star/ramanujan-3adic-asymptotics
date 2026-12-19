import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The initial coefficients at the fifth integer shift

This file works from the exact initial identities and the shift recurrence.
Only the first three coefficients are needed. All displayed coefficients
are reduced by the given ring homomorphism, including constant terms.
-/

namespace Ramanujan
open PowerSeries

variable {R F : Type*} [CommRing R] [Field F]

private structure Low (ρ : R →+* F) (f : PowerSeries R) (x y : F) : Prop where
  c0 : ρ (constantCoeff R f) = 1
  c1 : ρ (coeff R 1 f) = x
  c2 : ρ (coeff R 2 f) = y

private theorem secondProduct (f g : PowerSeries R) :
    coeff R 2 (f * g) = constantCoeff R f * coeff R 2 g +
      (coeff R 1 f * coeff R 1 g + coeff R 2 f * constantCoeff R g) := by
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [coeff_mul, h, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, coeff_zero_eq_constantCoeff]

variable {ρ : R →+* F} {f g : PowerSeries R} {x y z w : F}

private theorem Low.mul (hf : Low ρ f x y) (hg : Low ρ g z w) :
    Low ρ (f * g) (x + z) (y + x*z + w) := by
  constructor
  · rw [map_mul, map_mul, hf.c0, hg.c0, mul_one]
  · rw [coeff_one_mul, map_add, map_mul, map_mul, hf.c0, hf.c1, hg.c0, hg.c1,
      mul_one, mul_one]
  · rw [secondProduct, map_add, map_add, map_mul, map_mul, map_mul,
      hf.c0, hf.c1, hf.c2, hg.c0, hg.c1, hg.c2]
    ring

private theorem Low.restate (hf : Low ρ f x y) (hx : x = z) (hy : y = w) :
    Low ρ f z w := hx ▸ hy ▸ hf

private theorem lowQ (ρ : R →+* F) : Low ρ (1 + X) 1 0 := by
  constructor <;> simp [coeff_X]

variable [CharP F 3]

private theorem lowFirst (ρ : R →+* F) (hp : f ^ 5 * (1 + X) = 1)
    (hc : constantCoeff R f = 1) : Low ρ f 1 0 := by
  let t := ρ (coeff R 1 f)
  let u := ρ (coeff R 2 f)
  have base : Low ρ f t u := ⟨by rw [hc, map_one], rfl, rfl⟩
  have sq := base.mul base
  have fifth := ((sq.mul sq).mul base).mul (lowQ ρ)
  rw [show f * f * (f * f) * f = f ^ 5 by ring, hp] at fifth
  have test : Low ρ (1 : PowerSeries R) (5*t+1) (5*u+10*t^2+5*t) :=
    fifth.restate (by ring) (by ring)
  have e1 := test.c1.symm
  have e2 := test.c2.symm
  simp only [coeff_one, if_neg (by decide : (1:ℕ) ≠ 0),
    if_neg (by decide : (2:ℕ) ≠ 0), map_zero] at e1 e2
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have ht : t = 1 := by linear_combination -e1 + 2*t*h3
  rw [ht] at e2
  have hu : u = 0 := by linear_combination -e2 + (2*u+5)*h3
  exact base.restate ht hu

/-- Given the old two shifts, check the proposed coefficients of the next.
The constant coefficient is solved first, and the two remaining equations
are triangular with leading coefficient d. -/
private theorem lowNext {d : F} (hd : d ^ 2 = -1) {a : R}
    (ha : ρ a = 1 - d) {p q : PowerSeries R} {b c s t : F}
    (step : f = C R a * g + C R (a ^ 2) * p * q)
    (hf : Low ρ f x y) (hg : Low ρ g z w) (hp : Low ρ p b c)
    (e1 : x = (1 - d)*z + d*(s + b))
    (e2 : y = (1 - d)*w + d*(t + (b*s + c))) :
    Low ρ q s t := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have ha2 : ρ (a^2) = d := by
    rw [map_pow, ha]
    linear_combination hd - d*h3
  have dn : d ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
  rw [mul_assoc (C R (a ^ 2))] at step
  have eq0 := congrArg (fun r => ρ (constantCoeff R r)) step
  simp only [map_add, map_mul, constantCoeff_C, hf.c0, hg.c0, hp.c0,
    ha, ha2, one_mul, mul_one] at eq0
  have h0 : ρ (constantCoeff R q) = 1 := by
    apply mul_left_cancel₀ dn
    linear_combination -eq0
  have eq1 := congrArg (fun r => ρ (coeff R 1 r)) step
  simp only [map_add, coeff_C_mul, coeff_one_mul, map_mul, hf.c1, hg.c1, hp.c1,
    hp.c0, h0, ha, ha2, mul_one] at eq1
  have h1 : ρ (coeff R 1 q) = s := by
    apply mul_left_cancel₀ dn
    linear_combination e1 - eq1
  have eq2 := congrArg (fun r => ρ (coeff R 2 r)) step
  simp only [map_add, coeff_C_mul, secondProduct, map_mul, hf.c2, hg.c2,
    hp.c0, hp.c1, hp.c2, h0, h1, ha, ha2, one_mul, mul_one] at eq2
  have h2 : ρ (coeff R 2 q) = t := by
    apply mul_left_cancel₀ dn
    linear_combination e2 - eq2
  exact ⟨h0, h1, h2⟩

/-- The normalized fifth shift has residue 1 + d X + d X² modulo X³. -/
theorem seed (ρ : R →+* F) (d : F) (hd : d ^ 2 = -1) (a : R) (ha : ρ a = 1 - d)
    (G : ℕ → PowerSeries R) (g0 : G 0 = 1)
    (g1pow : G 1 ^ 5 * (1 + X) = 1) (g1 : constantCoeff R (G 1) = 1)
    (gstep : ∀ n : ℕ, G n = C R a * G (n + 1) +
      C R (a ^ 2) * (1 + X) ^ (n + 1) * G (n + 2)) :
    ρ (coeff R 1 (G 5)) = d ∧ ρ (coeff R 2 (G 5)) = d := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have q1 : Low ρ ((1 + X) ^ 1) 1 0 := by rw [pow_one]; exact lowQ ρ
  have q2 : Low ρ ((1 + X) ^ 2) 2 1 := by
    rw [pow_succ]
    exact (q1.mul (lowQ ρ)).restate (by ring) (by ring)
  have q3 : Low ρ ((1 + X) ^ 3) 0 0 := by
    rw [pow_succ]
    exact (q2.mul (lowQ ρ)).restate (by linear_combination h3) (by linear_combination h3)
  have q4 : Low ρ ((1 + X) ^ 4) 1 0 := by
    rw [pow_succ]
    exact (q3.mul (lowQ ρ)).restate (by ring) (by ring)
  have h0 : Low ρ (G 0) 0 0 := by rw [g0]; constructor <;> simp
  have h1 := lowFirst ρ g1pow g1
  have h2 : Low ρ (G 2) d (-d) :=
    lowNext hd ha (gstep 0) h0 h1 q1 (by linear_combination -hd) (by ring)
  have h3' : Low ρ (G 3) 0 (-d) :=
    lowNext hd ha (gstep 1) h1 h2 q2 (by linear_combination hd - d*h3) (by ring)
  have h4 : Low ρ (G 4) 1 (-d) :=
    lowNext hd ha (gstep 2) h2 h3' q3 (by ring) (by ring)
  have h5 : Low ρ (G 5) d d :=
    lowNext hd ha (gstep 3) h3' h4 q4 (by linear_combination -hd)
      (by linear_combination -d^2*h3)
  exact ⟨h5.c1, h5.c2⟩

end Ramanujan
