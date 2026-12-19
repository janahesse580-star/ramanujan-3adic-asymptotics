import Ramanujan.TimeCalc
import Ramanujan.Bridge
import Ramanujan.TimeUnique

namespace Ramanujan.Analytic
open PowerSeries Model

theorem time_exp (k : ℕ) :
    TimeAt (fun t => Real.exp (-t)^2) (flow realEmb 1 + flow realEmb X) k := by
  rw [← flow_add, flow_one_add_X]
  let A := ((k+1).succ : ℝ) / (((k+1).factorial : ℝ) * ((k+1:ℕ) : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2^(k+1) * A, by positivity, 1/4, by norm_num, ?_⟩
  intro t ht h1
  have hx : |(-2:ℝ)*t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := Real.exp_bound hx (Nat.succ_pos k)
  rw [abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos ht,mul_pow] at hb
  have ep : Real.exp (-t)^2 = Real.exp (-2*t) := by
    rw [sq, ← Real.exp_add, show -t + -t = -2*t by ring]
  simp only [ep]
  simp only [polyEval,coeff_mk,div_mul_eq_mul_div,← mul_pow]
  exact hb.trans_eq (mul_right_comm _ _ A)


theorem time_powers {f : ℝ → ℝ} {S : PowerSeries ℝ} {k : ℕ} (hf : TimeAt f S k)
    (w : ℕ → ℝ) (N : ℕ) :
    TimeAt (fun t => ∑ j ∈ Finset.range N, w j * (f t)^j)
      (∑ j ∈ Finset.range N, C ℝ (w j) * S^j) k := by
  induction N with
  | zero => simpa using TimeAt.const 0 k
  | succ n ih =>
    simpa only [Finset.sum_range_succ] using ih.add ((TimeAt.const (w n) k).mul (hf.pow n))

theorem poly_coeff {R : Type*} [CommRing R] (S : PowerSeries R) (k i : ℕ) (hi : i ≤ k) :
    coeff R i (∑ j ∈ Finset.range (k+1), C R (coeff R j S) * X^j) = coeff R i S := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,if_neg (Ne.symm hj)]

theorem time_eval (S : PowerSeries ℝ) (k : ℕ) :
    TimeAt (fun t => polyEval S k t) S k :=
  ((time_powers (TimeAt.id k) (fun i => coeff ℝ i S) (k+1))).same (poly_coeff S k)


/-- Substitute q = exp(-t) into the finite jet and then into its remainder.
In particular no restriction on derivatives of the remainder is needed. -/
theorem approx_time {f : ℝ → ℝ} {S : PowerSeries Base}
    (hf : Approximates f (PowerSeries.map realEmb S)) :
    TimeExpansion (fun t => f (Real.exp (-t))) (flow realEmb S) := by
  intro k
  have one : flow realEmb 1 = 1 := by simpa using flow_C realEmb 1
  have hx : TimeAt (fun t => Real.exp (-t)^2-1) (flow realEmb X) k := by
    simpa only [one, map_one, add_sub_cancel_left] using (time_exp k).sub (TimeAt.const 1 k)
  let P : PowerSeries Base := ∑ j ∈ Finset.range (k+1), C Base (coeff Base j S) * X^j
  have hp : TimeAt
      (fun t => polyEval (PowerSeries.map realEmb S) k (Real.exp (-t)^2-1))
      (flow realEmb P) k := by
    have hp' := time_powers hx (fun i => realEmb (coeff Base i S)) (k+1)
    have ee : flow realEmb P = ∑ j ∈ Finset.range (k+1),
        C ℝ (realEmb (coeff Base j S)) * (flow realEmb X)^j := by
      change flowHom realEmb P = _
      unfold P
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,map_pow]
      change flow realEmb (C Base _) * _ = _
      rw [flow_C]
      rfl
    rw [ee]
    simpa only [polyEval, coeff_map] using hp'
  have ht := hp.same (T := flow realEmb S) (fun n hn =>
    flow_congr realEmb P S (k+1)
      (fun i hi => poly_coeff S k i (Nat.le_of_lt_succ hi)) n (Nat.lt_succ_of_le hn))
  obtain ⟨M,hM,hb⟩ := hf k
  refine ht.of_error (C := M * 2^(k+1)) (δ := 1/4) (by positivity) (by norm_num) ?_
  intro t ht hd
  have hq : 1/2 ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu : 1-Real.exp (-t)^2 ≤ 2*t := by
    rw [sq, ← Real.exp_add]
    linarith [Real.add_one_le_exp (-t + -t)]
  have h0 := sub_nonneg.mpr (show Real.exp (-t)^2 ≤ 1 from
    pow_le_one₀ (Real.exp_pos _).le hq1.le)
  exact (hb _ hq hq1).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 hu _) hM).trans_eq (by rw [mul_pow, mul_assoc]))

theorem transported_expansion (h : ShiftFlat) :
    TimeExpansion (fun t => actualHalf (Real.exp (-t))) transported :=
  approx_time (half_expansion h)

end Ramanujan.Analytic
