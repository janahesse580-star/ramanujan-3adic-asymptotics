import Ramanujan.Approx

/-!
# Extracting the normalized fifth root at all orders

The comparison is uniform in the two real arguments. In particular the
truncation of the formal series need not be assumed positive. The proof
uses polynomial divisibility and an explicit sum-of-squares identity.
-/

namespace Ramanujan.Analytic
open PowerSeries

private theorem fifth_compare (x y q : ℝ) (hx : 0 ≤ x) (hq : 1/2 ≤ q) (hq' : q < 1) :
    |x-y| ≤ 128 * (|x^5 * q^2 - 1| + |y^5 * q^2 - 1|) := by
  have hq0 : 0 ≤ q := by linarith
  have hu : q^2 ≤ 1 := pow_le_one₀ hq0 hq'.le
  by_cases hsmall : x ≤ 1/2 ∧ |y| ≤ 1/2
  · have hx5 : x^5 * q^2 ≤ (1/2 : ℝ)^5 :=
      (mul_le_of_le_one_right (pow_nonneg hx _) hu).trans (pow_le_pow_left₀ hx hsmall.1 5)
    have hx1 : |x-y| ≤ 1 := by
      have h := abs_sub x y
      rw [abs_of_nonneg hx] at h
      linarith [hsmall.1,hsmall.2]
    linarith [neg_le_abs (x^5*q^2 - 1), abs_nonneg (y^5*q^2 - 1)]
  let D := x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4
  have hsq : x^4 + y^4 ≤ 2*D := by
    have h := mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg (x+y))
    unfold D
    linarith only [h]
  have hd : (1/32 : ℝ) ≤ D := by
    by_cases hx' : x ≤ 1/2
    · have hy : 1/2 ≤ |y| := le_of_not_ge (fun e => hsmall ⟨hx', e⟩)
      have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hy 4
      rw [show |y|^4 = y^4 from (by decide : Even 4).pow_abs y] at h4
      have he := (h4.trans (le_add_of_nonneg_left (show 0 ≤ x^4 by positivity))).trans hsq
      norm_num at he
      linarith only [he]
    · have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge hx') 4
      have he := (h4.trans (le_add_of_nonneg_right (show 0 ≤ y^4 by positivity))).trans hsq
      norm_num at he
      linarith only [he]
  have hq2 : (1/4 : ℝ) ≤ q^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hq 2]
  have hl : (1:ℝ) ≤ 128 * (D * q^2) := by
    calc
      (1:ℝ) = 128 * ((1/32) * (1/4)) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hd hq2 (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/32).trans hd))
        (by norm_num)
  have ident : (D * q^2) * (x-y) = x^5*q^2 - y^5*q^2 := by unfold D; ring
  calc
    |x-y| ≤ 128 * |D*q^2| * |x-y| := by
      apply le_mul_of_one_le_left (abs_nonneg _)
      exact hl.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    _ = 128 * |x^5*q^2 - y^5*q^2| := by rw [mul_assoc, ← abs_mul, ident]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [abs_sub_comm (y^5*q^2)]
      exact abs_sub_le _ _ _

private theorem fifth_dvd (S : PowerSeries ℝ) (h0 : constantCoeff ℝ S = 1)
    (hs : S ^ 5 * (1 + X) = 1) (k : ℕ) :
    Polynomial.X ^ (k+1) ∣
      ((trunc (k+1) S)^5 * (1 + Polynomial.X) - 1 : Polynomial ℝ) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  cases i with
  | zero =>
    have ht : (trunc (k+1) S).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc, if_pos hi,
        coeff_zero_eq_constantCoeff_apply, h0]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [ht]
  | succ j =>
    have ht : trunc (k+1) ((trunc (k+1) S : PowerSeries ℝ)^5 * (1 + X)) = 1 := by
      rw [← trunc_trunc_mul, trunc_trunc_pow, trunc_trunc_mul, hs, trunc_one]
    rw [Polynomial.coeff_sub, ← Polynomial.coeff_coe, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      ← coeff_coe_trunc_of_lt hi, ht, Polynomial.coeff_coe, sub_self]

private theorem eval_fifth (S : PowerSeries ℝ) (h0 : constantCoeff ℝ S = 1)
    (hs : S ^ 5 * (1 + X) = 1) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 1/2 ≤ q → q < 1 →
      |(polyEval S k (q^2 - 1))^5 * q^2 - 1| ≤ M * (1-q^2)^(k+1) := by
  obtain ⟨P,hp⟩ := fifth_dvd S h0 hs k
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro q hq hq'
  have ht : q^2 ≤ 1 := pow_le_one₀ (by linarith) hq'.le
  have he : |q^2-1| = 1-q^2 := by rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
  have hb : |P.eval (q^2-1)| ≤ ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, abs_pow]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact pow_le_one₀ (abs_nonneg _) (by rw [he]; linarith [sq_nonneg q])
  have ev : (trunc (k+1) S).eval (q^2-1) = polyEval S k (q^2-1) :=
    eval₂_trunc_eq_sum_range (q^2-1) (RingHom.id ℝ) (k+1) S
  have hh := congrArg (Polynomial.eval (q^2 - 1)) hp
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, ev, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, add_sub_cancel, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at hh
  rw [hh, abs_mul, abs_pow, he, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr ht) _)

/-- The fifth-power identity with error smaller than every fixed power of
1−q² gives the expansion of f to all orders. -/
theorem fifth_approx {f : ℝ → ℝ} {S : PowerSeries ℝ}
    (h0 : constantCoeff ℝ S = 1) (hs : S^5 * (1+X) = 1)
    (hf : ∀ q : ℝ, 1/2 ≤ q → q < 1 → 0 ≤ f q)
    (h : Approximates (fun q => f q ^ 5 * q^2) 1) :
    Approximates f S := by
  intro k
  obtain ⟨C,hC,uc⟩ := h k
  obtain ⟨M,hM,um⟩ := eval_fifth S h0 hs k
  refine ⟨128 * (C+M), by positivity, ?_⟩
  intro q hq hq'
  have one : polyEval 1 k (q^2-1) = 1 := by
    unfold polyEval
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
    · simp
    · intro i _ hi
      simp [coeff_one, hi]
  have hc : |f q ^ 5 * q^2 - 1| ≤ C * (1 - q^2)^(k+1) := by
    simpa only [one] using uc q hq hq'
  refine (fifth_compare (f q) (polyEval S k (q^2 - 1)) q (hf q hq hq') hq hq').trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hc (um q hq hq')) (by norm_num)

end Ramanujan.Analytic
