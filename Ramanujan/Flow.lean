import Ramanujan.Jet

/-!
# Change from X = Q - 1 to the time variable t

The exponential generating series for iterated Euler derivatives is
multiplicative and satisfies the chain rule.  In particular it sends
1 + X to the series for exp(-2t).  No convergence assumption is used.
-/

namespace Ramanujan
open PowerSeries

variable {R K : Type*} [CommRing R] [Field K]

/-- Taylor transport in the direction -2(1 + X) d/dX. -/
noncomputable def flow (ι : R →+* K) (f : PowerSeries R) : PowerSeries K :=
  mk fun n => ι ((-2 : R)^n * constantCoeff R (eulerD^[n] f)) / (n.factorial : K)

theorem flow_coeff (ι : R →+* K) (f : PowerSeries R) (n : ℕ) :
    coeff K n (flow ι f) =
      ι ((-2 : R)^n * constantCoeff R (eulerD^[n] f)) / (n.factorial : K) :=
  coeff_mk _ _

theorem flow_const (ι : R →+* K) (f : PowerSeries R) :
    constantCoeff K (flow ι f) = ι (constantCoeff R f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, flow_coeff]
  simp

private theorem iter_eulerD_add (f g : PowerSeries R) (n : ℕ) :
    eulerD^[n] (f + g) = eulerD^[n] f + eulerD^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
    simp only [eulerD, map_add, mul_add]

theorem flow_add (ι : R →+* K) (f g : PowerSeries R) :
    flow ι (f + g) = flow ι f + flow ι g := by
  apply PowerSeries.ext
  intro n
  rw [map_add, flow_coeff, flow_coeff, flow_coeff, iter_eulerD_add, map_add,
    mul_add, map_add, add_div]

variable [CharZero K]

private theorem ne_succ (n : ℕ) : (n : K) + 1 ≠ 0 := by
  rw [← Nat.cast_succ, Nat.cast_ne_zero]
  exact Nat.succ_ne_zero n

theorem flow_deriv (ι : R →+* K) (f : PowerSeries R) :
    PowerSeries.derivative K (flow ι f) = C K (-2) * flow ι (eulerD f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_C_mul, flow_coeff, flow_coeff, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div_swap, div_mul_cancel₀ _ (ne_succ n),
    Function.iterate_succ_apply, pow_succ]
  simp only [map_mul, map_neg, map_ofNat]
  ring

theorem eulerD_mul (f g : PowerSeries R) :
    eulerD (f * g) = f * eulerD g + g * eulerD f := by
  simp only [eulerD, Derivation.leibniz, smul_eq_mul]
  ring

/-- Multiplicativity, by induction on the coefficient of the derivative. -/
theorem flow_mul (ι : R →+* K) (f g : PowerSeries R) :
    flow ι (f*g) = flow ι f * flow ι g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      flow_const, map_mul, map_mul, map_mul, flow_const, flow_const]
  | succ n ih =>
    apply mul_right_cancel₀ (ne_succ (K := K) n)
    rw [← coeff_derivative, ← coeff_derivative, flow_deriv, eulerD_mul, flow_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, flow_deriv, flow_deriv,
      mul_left_comm (flow ι f), mul_left_comm (flow ι g),
      ← mul_add, coeff_C_mul, coeff_C_mul, map_add, map_add,
      ih f (eulerD g), ih g (eulerD f)]

omit [CharZero K] in
theorem flow_one_add_X (ι : R →+* K) :
    flow ι (1 + X) = mk (fun n => (-2 : K)^n / (n.factorial : K)) := by
  have h : eulerD (1 + X : PowerSeries R) = 1 + X := by
    rw [eulerD, map_add, Derivation.map_one_eq_zero, derivative_X, zero_add, mul_one]
  apply PowerSeries.ext
  intro n
  rw [flow_coeff, coeff_mk, Function.iterate_fixed h, map_add, constantCoeff_X,
    constantCoeff_one, add_zero, mul_one, map_pow, map_neg, map_ofNat]

omit [CharZero K] in
theorem flow_C (ι : R →+* K) (a : R) : flow ι (C R a) = C K (ι a) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        flow_const, constantCoeff_C, constantCoeff_C]
  | succ n =>
    have hc : eulerD (C R a) = 0 := by simp [eulerD]
    have h0 : eulerD (0 : PowerSeries R) = 0 := by simp [eulerD]
    rw [flow_coeff, Function.iterate_succ_apply, hc, Function.iterate_fixed h0,
      map_zero, mul_zero, map_zero, zero_div, coeff_succ_C]

omit [CharZero K] in
theorem flow_X (ι : R →+* K) :
    flow ι X = mk (fun n => (-2 : K)^n / (n.factorial : K)) - 1 := by
  have h := flow_one_add_X ι
  have ho : flow ι 1 = 1 := by simpa using flow_C ι 1
  rw [flow_add, ho, add_comm] at h
  exact eq_sub_of_add_eq h

/-- Taylor transport as a ring map. -/
noncomputable def flowHom (ι : R →+* K) : PowerSeries R →+* PowerSeries K where
  toFun := flow ι
  map_one' := by simpa using flow_C ι 1
  map_zero' := by simpa using flow_C ι 0
  map_add' := flow_add ι
  map_mul' := flow_mul ι

/-- The change of variable respects every finite truncation. -/
theorem flow_congr (ι : R →+* K) (f g : PowerSeries R) (N : ℕ)
    (h : ∀ n < N, coeff R n f = coeff R n g) :
    ∀ n < N, coeff K n (flow ι f) = coeff K n (flow ι g) := by
  have hx : X ∣ flowHom ι X := by
    apply X_dvd_iff.mpr
    change constantCoeff K (flow ι X) = 0
    rw [flow_const, constantCoeff_X, map_zero]
  have hf : X ^ N ∣ f - g :=
    X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, h i hi, sub_self]
  have h' := map_dvd (flowHom ι) hf
  rw [map_sub, map_pow] at h'
  intro n hn
  have e := X_pow_dvd_iff.mp ((pow_dvd_pow_of_dvd hx N).trans h') n hn
  rw [map_sub, sub_eq_zero] at e
  exact e

end Ramanujan
