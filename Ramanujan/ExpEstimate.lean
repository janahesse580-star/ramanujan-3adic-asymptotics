import Ramanujan.TimeDefs

/-!
# Exponential remainder and logarithmic transfer

The input to the real exponential is a polynomial vanishing at zero.
The Taylor bound is applied to the full polynomial, without interchanging
infinite series. The logarithm is used only on arguments at least 1/2.
-/

namespace Ramanujan.Analytic
open PowerSeries

private theorem poly_variation (S : PowerSeries ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      |polyEval S k t - constantCoeff ℝ S| ≤ M*t := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun t _ _ => ?_⟩
    rw [polyEval_zero, coeff_zero_eq_constantCoeff_apply, sub_self, abs_zero, zero_mul]
  | succ k ih =>
    obtain ⟨M,hM,ub⟩ := ih
    refine ⟨M + |coeff ℝ (k+1) S|, by positivity, fun t ht ht' => ?_⟩
    rw [polyEval_succ, add_sub_right_comm, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (ub t ht ht') ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ht.le ht' (Nat.succ_ne_zero _)) (abs_nonneg _)

private theorem half_radius {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (h : t ≤ (1/2)/(M+1)) : M*t ≤ 1/2 := by
  have e := (le_div_iff₀ (show 0 < M+1 by positivity)).mp h
  linarith

/-- Taylor remainder for the exponential of a finite polynomial whose
constant term vanishes. -/
theorem exp_estimate (S : PowerSeries ℝ) (hs : constantCoeff ℝ S = 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      |Real.exp (polyEval S k t) - ∑ i ∈ Finset.range (k+1),
        ((i.factorial : ℝ)⁻¹) * (polyEval S k t)^i| ≤ C*t^(k+1) := by
  obtain ⟨M,hM,ub⟩ := poly_variation S k
  let A : ℝ := ((k+1).succ : ℝ) / (((k+1).factorial : ℝ) * ((k+1 : ℕ) : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨M^(k+1)*A, by positivity, min 1 ((1/2)/(M+1)), by positivity, ?_⟩
  intro t ht hδ
  obtain ⟨ht1,ht2⟩ := le_min_iff.mp hδ
  have hm := ub t ht ht1
  rw [hs, sub_zero] at hm
  have hh : |polyEval S k t| ≤ 1 :=
    hm.trans ((half_radius hM ht ht2).trans (by norm_num))
  have hsum : (∑ i ∈ Finset.range (k+1), (i.factorial : ℝ)⁻¹ * (polyEval S k t)^i) =
      ∑ i ∈ Finset.range (k+1), (polyEval S k t)^i / (i.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, mul_comm]
  rw [hsum]
  refine (Real.exp_bound hh (Nat.succ_pos k)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hm (k+1)) hA).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

private theorem log_upper {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    Real.log x - Real.log y ≤ 2 * |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [← Real.log_div hx0.ne' hy0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
  rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
  have he := mul_le_mul_of_nonneg_left hy (abs_nonneg (x-y))
  linarith only [he, le_abs_self (x-y)]

private theorem log_local {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  apply abs_sub_le_iff.mpr
  refine ⟨log_upper hx hy, ?_⟩
  rw [abs_sub_comm x y]
  exact log_upper hy hx

/-- Two order-k approximations to T give a logarithmic approximation to S
if the second approximand is the exponential of the truncation of S. -/
theorem log_transfer {f : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hs : constantCoeff ℝ S = 0) (ht : constantCoeff ℝ T = 1)
    (k : ℕ) (hf : TimeAt f T k)
    (he : TimeAt (fun t => Real.exp (polyEval S k t)) T k) :
    TimeAt (fun t => Real.log (f t)) S k := by
  obtain ⟨A,hA,δA,hδA,fa⟩ := hf
  obtain ⟨B,hB,δB,hδB,eb⟩ := he
  obtain ⟨M,hM,us⟩ := poly_variation S k
  obtain ⟨L,hL,ut⟩ := poly_variation T k
  let δ := min (min δA δB) (min 1 (min ((1/2)/(M+1)) ((1/2)/(A+L+1))))
  refine ⟨2*(A+B), by positivity, δ, by unfold δ; positivity, ?_⟩
  intro t hp hδ
  simp only [δ, le_min_iff] at hδ
  obtain ⟨⟨ha,hb⟩,ht1,hmt,hlt⟩ := hδ
  have fx := fa t hp ha
  have ex := eb t hp hb
  have hft : 1/2 ≤ f t := by
    have hv := ut t hp ht1
    rw [ht] at hv
    have hu := fx.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hp.le ht1 (Nat.succ_ne_zero _)) hA)
    have hw := half_radius (add_nonneg hA hL) hp hlt
    linarith only [hw,(abs_le.mp hu).1,(abs_le.mp hv).1]
  have het : 1/2 ≤ Real.exp (polyEval S k t) := by
    have hv := us t hp ht1
    rw [hs, sub_zero] at hv
    have hu := hv.trans (half_radius hM hp hmt)
    exact le_trans (by linarith only [(abs_le.mp hu).1]) (Real.add_one_le_exp _)
  have hl := log_local hft het
  rw [Real.log_exp] at hl
  refine hl.trans ?_
  rw [mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sub_le _ (polyEval T k t) _).trans ?_
  rw [abs_sub_comm (polyEval T k t)]
  exact add_le_add fx ex

end Ramanujan.Analytic
