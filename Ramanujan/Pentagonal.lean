import Ramanujan.PentStep

/-!
# Euler's pentagonal number identity on the real radius

The remainder after the first k pairs is the (k+1)st positive
pentagonal term times the bounded diagonal sum of PentStep.
-/

namespace Ramanujan.Analytic
open Real Filter Topology

private noncomputable def pentP (t : ℝ) (n : ℕ) :=
  (-1:ℝ)^n * exp (-(3*t/2) * (n:ℝ)^2 + (t/2)*n)

private theorem pentP_step (t : ℝ) (n : ℕ) :
    pentP t (n+1) = -pentP t n * exp (-t)^(3*n+1) := by
  unfold pentP
  rw [← exp_nat_mul, pow_succ, neg_mul (((-1:ℝ)^n)*_), mul_assoc ((-1:ℝ)^n) (exp _), ← exp_add]
  push_cast
  rw [show -(3*t/2)*((n:ℝ)+1)^2 + t/2*((n:ℝ)+1) =
    -(3*t/2)*(n:ℝ)^2 + t/2*(n:ℝ) + (3*n+1)*(-t) by ring]
  ring

private theorem pentP_bound {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖pentP t n‖ ≤ exp (-t)^n := by
  induction n with
  | zero => simp [pentP]
  | succ n ih =>
    rw [pentP_step, norm_mul, norm_neg, Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _),
      pow_succ (exp (-t)) n]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    simpa using pow_le_pow_of_le_one (exp_pos (-t)).le
       (exp_lt_one_iff.mpr (neg_neg_of_pos ht)).le (show 1 ≤ 3*n+1 by omega)

private theorem pentP_partial {t : ℝ} (ht : 0 < t) (k : ℕ) :
    etaProduct (exp (-t)) = 1 +
      (∑ n ∈ Finset.range k, (pentP t (n+1) + pentP t (n+1)*exp (-t)^(n+1))) +
      pentP t (k+1) * pentR (exp (-t)) k := by
  have hq := exp_pos (-t)
  have hq1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  induction k with
  | zero =>
    rw [pent_init hq hq1, pentP_step]
    simp [pentP, sub_eq_add_neg]
  | succ k ih =>
    rw [Finset.sum_range_succ, pentP_step t (k+1),
      show 3*(k+1)+1=3*k+4 by omega, ih, pent_step hq hq1 k]
    ring

private theorem pentP_rem {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => pentP t (k+1) * pentR (exp (-t)) k) atTop (𝓝 0) := by
  have hq := exp_pos (-t)
  have hq1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb (k : ℕ) : ‖pentP t (k+1) * pentR (exp (-t)) k - 0‖ ≤
       exp (-t)^k * (1-exp (-t))⁻¹ := by
    rw [sub_zero, norm_mul]
    exact mul_le_mul ((pentP_bound ht _).trans (pow_le_pow_of_le_one hq.le hq1.le (by omega)))
      (pent_bound hq hq1 _) (norm_nonneg _) (by positivity)
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (1-exp (-t))⁻¹

theorem pentagonal {t : ℝ} (ht : 0 < t) :
    etaProduct (exp (-t)) =
    ∑' n : ℤ, (-1:ℝ)^n * exp (-(3*t/2) * (n:ℝ)^2 + (t/2)*n) := by
  have hq := exp_pos (-t)
  have hq1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  let f := pentP t
  let g := fun n : ℕ => f (n+1) * exp (-t)^(n+1)
  have hf : Summable f := Summable.of_norm_bounded _
    (summable_geometric_of_lt_one hq.le hq1) (pentP_bound ht)
  have hfn := (summable_nat_add_iff 1).mpr hf
  have hg : Summable g := by
    refine Summable.of_norm_bounded _ ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one hq.le hq1)) fun n => ?_
    unfold g
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq.le _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq.le hq1.le)).trans
      (pentP_bound ht _)
  have hb : (fun n : ℤ => (-1:ℝ)^n * exp (-(3*t/2)*(n:ℝ)^2 + t/2*n)) =
      fun n => Int.rec f g n := by
    funext n
    cases n with
    | ofNat n => simp [f, pentP]
    | negSucc n =>
      change (-1:ℝ)^Int.negSucc n * exp (-(3*t/2)*((Int.negSucc n:ℤ):ℝ)^2 +
          t/2*((Int.negSucc n:ℤ):ℝ)) = g n
      rw [Int.negSucc_eq, zpow_neg, ← inv_zpow, inv_neg_one,
          show ((n:ℤ)+1) = ((n+1:ℕ):ℤ) by omega, zpow_natCast]
      unfold g f pentP
      rw [← exp_nat_mul, mul_assoc ((-1:ℝ)^(_ : ℕ)) (exp _), ← exp_add]
      push_cast
      congr 2
      ring
  rw [hb, (HasSum.int_rec hf.hasSum hg.hasSum).tsum_eq, hf.tsum_eq_zero_add,
    show f 0 = 1 by simp [f,pentP], add_assoc]
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).add
    (hfn.hasSum.add hg.hasSum).tendsto_sum_nat |>.add (pentP_rem ht)
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => pentP_partial ht k) hlim

end Ramanujan.Analytic
