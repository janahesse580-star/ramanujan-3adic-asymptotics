import Ramanujan.WatsonDefs

/-!
# Euler's identity at positive integral powers of the base

The recurrence for the alternating q-series is obtained by a termwise
subtraction.  A geometric bound on the shifted tail identifies the
constant of the recurrence with the convergent Euler product.
-/

namespace Ramanujan.Analytic

open Filter Topology

variable {q : ℝ}

private theorem euler_weight_bound (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    vTerm q k ≤ fTerm q k := by
  have hp := poch_pos hq hq1 k
  have hu : poch q k ≤ 1 :=
    Finset.prod_le_one (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le))
      (fun _ _ => sub_le_self _ (pow_nonneg hq.le _))
  exact div_le_div_of_nonneg_left (pow_nonneg hq.le _) (pow_pos hp 2)
    (by rw [sq]; exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (mul_one _))

private theorem euler_term_bound (hq : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    ‖eulerTerm q n k‖ ≤ q^(n*k) * fTerm q k := by
  have hp : 0 ≤ vTerm q k := div_nonneg (pow_nonneg hq.le _) (poch_pos hq hq1 k).le
  rw [eulerTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg_one_pow,
    abs_of_nonneg (pow_nonneg hq.le _), abs_of_nonneg hp, one_mul]
  exact mul_le_mul_of_nonneg_left (euler_weight_bound hq hq1 k) (pow_nonneg hq.le _)

private theorem euler_summable (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Summable (eulerTerm q n) := by
  refine Summable.of_norm_bounded _ (fTerm_summable hq hq1) fun k => ?_
  exact (euler_term_bound hq hq1 n k).trans
    ((mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le hq1.le)
      (fTerm_pos hq hq1 k).le).trans_eq (one_mul _))

private theorem euler_zero (q : ℝ) (n : ℕ) : eulerTerm q n 0 = 1 := by
  simp [eulerTerm, vTerm, tri, poch]

private theorem euler_cancel (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    vTerm q (k+1) * (1 - q^(k+1)) = q^(k+1) * vTerm q k := by
  have hp : 0 < 1 - q^(k+1) :=
    sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero _))
  have ht : tri (k+1) = k+1 + tri k := by
    unfold tri
    rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring,
        Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  rw [vTerm, vTerm, poch_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne',
    ht, pow_add, mul_div_assoc]

private theorem euler_difference (hq : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    eulerTerm q n (k+1) - eulerTerm q (n+1) (k+1) =
      -(q^(n+1)) * eulerTerm q (n+1) k := by
  have hs : eulerTerm q (n+1) (k+1) = eulerTerm q n (k+1) * q^(k+1) := by
    unfold eulerTerm
    rw [Nat.add_mul n 1 (k+1), one_mul, pow_add]
    ring
  rw [hs, ← mul_one_sub, eulerTerm, mul_assoc, euler_cancel hq hq1, eulerTerm,
      pow_succ (-1:ℝ), Nat.mul_succ, Nat.succ_mul, pow_add q (n*k) n,
      pow_add q (n*k) k, pow_succ q k, pow_succ q n]
  ring

private theorem euler_recurrence (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∑' k : ℕ, eulerTerm q n k) = (1 - q^(n+1)) * ∑' k : ℕ, eulerTerm q (n+1) k := by
  have h := euler_summable hq hq1 n
  have h' := euler_summable hq hq1 (n+1)
  have hs : (∑' k, eulerTerm q n k) - (∑' k, eulerTerm q (n+1) k) =
      -(q^(n+1)) * (∑' k, eulerTerm q (n+1) k) := by
    rw [← h.tsum_sub h', (h.sub h').tsum_eq_zero_add, euler_zero, euler_zero,
      sub_self, zero_add, ← tsum_mul_left]
    exact tsum_congr (euler_difference hq hq1 n)
  rw [sub_eq_iff_eq_add'.mp hs]
  ring

private theorem euler_limit (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n => ∑' k, eulerTerm q n k) atTop (𝓝 1) := by
  have ht := (summable_nat_add_iff 1).mpr (fTerm_summable hq hq1)
  have hb (n : ℕ) :
      ‖(∑' k, eulerTerm q n k) - 1‖ ≤ q^n * ∑' k, fTerm q (k+1) := by
    rw [(euler_summable hq hq1 n).tsum_eq_zero_add, euler_zero, add_sub_cancel_left]
    refine tsum_of_norm_bounded (ht.hasSum.mul_left (q^n)) fun k => ?_
    refine (euler_term_bound hq hq1 n (k+1)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq.le hq1.le (by rw [Nat.mul_succ]; omega))
      (fTerm_pos hq hq1 _).le
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (∑' k, fTerm q (k+1))

/-- Euler's product expansion at argument q^(n+1), for every n ≥ 0. -/
theorem euler_sum (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∑' k : ℕ, eulerTerm q n k) = etaProduct q / poch q n := by
  let T := fun j : ℕ => (∑' k, eulerTerm q j k) * poch q j
  have hc (j : ℕ) : T j = T 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      apply Eq.trans _ ih
      unfold T
      rw [euler_recurrence hq hq1 j, poch_succ]
      ring
  have ht : Tendsto T atTop (𝓝 (etaProduct q)) := by
    simpa only [one_mul] using (euler_limit hq hq1).mul (poch_tendsto hq hq1)
  apply (eq_div_iff (poch_pos hq hq1 n).ne').mpr
  apply Eq.trans (hc n)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun j => (hc j).symm) ht

end Ramanujan.Analytic
