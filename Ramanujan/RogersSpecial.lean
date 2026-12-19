import Ramanujan.RogersDefs

/-!
# Specializing the two initial Rogers series

Pair nonnegative and negative integer indices.  At the second shift a
telescoping correction with zero initial value changes the summand into
the required pair of signed powers.
-/

namespace Ramanujan.Analytic

open Real

private noncomputable def headPow (q : ℝ) (j n : ℕ) : ℝ :=
  (-1:ℝ)^n * q^(rrExp n + 4*j*n)

private noncomputable def tailPow (q : ℝ) (j n : ℕ) : ℝ :=
  -(headPow q j n * q^((6-4*j)*(2*n+1)))

private noncomputable def corrPow (q : ℝ) (n : ℕ) : ℝ :=
  headPow q 1 n * q^2 * q^(2*n) * (1-q^(2*n))

variable {q : ℝ}

private theorem head_bound (hq : 0 < q) (hq1 : q < 1) (j n : ℕ) :
    ‖headPow q j n‖ ≤ q^n := by
  rw [headPow, Real.norm_eq_abs, abs_mul, abs_neg_one_pow,
    abs_of_nonneg (pow_nonneg hq.le _), one_mul]
  apply pow_le_pow_of_le_one hq.le hq1.le
  have hm : n ≤ n*n := Nat.le_mul_self n
  unfold rrExp
  rw [Nat.mul_assoc 4]
  omega

private theorem head_summable (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Summable (headPow q j) :=
  Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1) (head_bound hq hq1 j)

private theorem tail_summable (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Summable (tailPow q j) := by
  refine Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1) ?_
  intro n
  rw [tailPow, norm_neg, norm_mul, Real.norm_of_nonneg (pow_nonneg hq.le _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq.le hq1.le)).trans (head_bound hq hq1 j n)

private theorem corr_summable (hq : 0 < q) (hq1 : q < 1) :
    Summable (corrPow q) := by
  refine Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1) ?_
  intro n
  have h : 0 ≤ 1-q^(2*n) := sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le)
  rw [corrPow, norm_mul, Real.norm_of_nonneg h]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (pow_nonneg hq.le _))).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq.le _)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq.le hq1.le)).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq.le _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq.le hq1.le)).trans (head_bound hq hq1 1 n)

private theorem head_succ (q : ℝ) (n : ℕ) :
    headPow q 1 (n+1) = -(headPow q 1 n) * (q^(2*n))^5 * q^8 := by
  have h : rrExp (n+1) + 4*1*(n+1) = rrExp n + 4*1*n + 2*n*5 + 8 := by
    cases n with
    | zero => decide
    | succ n => simp only [rrExp, Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  unfold headPow
  rw [h, pow_add q _ 8, pow_add q _ (2*n*5), pow_mul q (2*n), pow_succ (-1:ℝ)]
  ring

private theorem special_zero (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    rrTerm q 0 n = headPow q 0 n + tailPow q 0 n := by
  have hp := (poch_pos (pow_pos hq 2) (pow_lt_one₀ hq.le hq1 (by decide : 2 ≠ 0)) n).ne'
  have h : (6-4*0)*(2*n+1) = 2*n*6 + 6 := by omega
  rw [rrTerm, rrW, Nat.add_zero, div_self hp, tailPow, h, pow_add q _ 6, pow_mul q (2*n)]
  unfold headPow
  ring

private theorem special_one (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    rrTerm q 1 n = (headPow q 1 n + tailPow q 1 n) + (corrPow q (n+1) - corrPow q n) := by
  have hp := (poch_pos (pow_pos hq 2) (pow_lt_one₀ hq.le hq1 (by decide : 2 ≠ 0)) n).ne'
  have hw : rrW q 1 n = headPow q 1 n * (1-q^2*q^(2*n)) := by
    rw [rrW, headPow, poch_succ, pow_succ' (q^2) n, ← pow_mul, mul_div_cancel_left₀ _ hp]
  have h : (6-4*1)*(2*n+1) = 2*n*2 + 2 := by omega
  rw [rrTerm, hw, tailPow, h, pow_add q (2*n*2) 2, pow_mul q (2*n),
    corrPow, corrPow, head_succ, Nat.mul_succ 2 n, pow_add q (2*n) 2]
  ring

private theorem sum_special (hq : 0 < q) (hq1 : q < 1) (j : ℕ) (hj : j ≤ 1) :
    rrSum q j = (∑' n, headPow q j n) + ∑' n, tailPow q j n := by
  unfold rrSum
  rw [← (head_summable hq hq1 j).tsum_add (tail_summable hq hq1 j)]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact tsum_congr (special_zero hq hq1)
  · have hc := corr_summable hq hq1
    have hd := (summable_nat_add_iff 1).mpr hc
    have hz : (∑' n, (corrPow q (n+1) - corrPow q n)) = 0 := by
      have hf := hc.tsum_eq_zero_add
      rw [show corrPow q 0 = 0 by simp [corrPow], zero_add] at hf
      rw [hd.tsum_sub hc, ← hf, sub_self]
    rw [show rrTerm q 1 = _ from funext (special_one hq hq1),
      ((head_summable hq hq1 1).add (tail_summable hq hq1 1)).tsum_add (hd.sub hc),
      hz, add_zero]


private theorem rr_exp_cast (n : ℕ) : (rrExp n : ℝ) = 5 * (n:ℝ)^2 - n := by
  cases n with
  | zero => simp [rrExp]
  | succ n =>
    simp only [rrExp, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring

private theorem index_pair (t : ℝ) (j : ℕ) (hj : j ≤ 1) :
    (fun n : ℤ => (-1:ℝ)^n * exp (-(5*t) * (n:ℝ)^2 + ((1-4*(j:ℝ))*t)*n)) =
    fun n => Int.rec (headPow (exp (-t)) j) (tailPow (exp (-t)) j) n := by
  funext n
  cases n with
  | ofNat m =>
    change (-1:ℝ)^(m:ℤ) * exp (-(5*t) * ((m:ℤ):ℝ)^2 + ((1-4*(j:ℝ))*t)*(m:ℤ)) =
      headPow (exp (-t)) j m
    rw [zpow_natCast, Int.cast_natCast, headPow, ← exp_nat_mul]
    push_cast
    rw [rr_exp_cast]
    congr 2
    ring
  | negSucc m =>
    change (-1:ℝ)^(Int.negSucc m) *
      exp (-(5*t) * ((Int.negSucc m:ℤ):ℝ)^2 + ((1-4*(j:ℝ))*t)*(Int.negSucc m:ℤ)) =
      tailPow (exp (-t)) j m
    rw [Int.negSucc_eq, zpow_neg, ← inv_zpow, inv_neg, inv_one,
      zpow_add_one₀ (by norm_num), zpow_natCast, tailPow, headPow, mul_assoc ((-1:ℝ)^m) ((exp (-t))^_),
      ← pow_add, ← exp_nat_mul]
    push_cast
    rw [rr_exp_cast, Nat.cast_sub (show 4*j ≤ 6 by omega)]
    push_cast
    rw [mul_neg_one, neg_mul]
    congr 3
    ring

/-- The two initial sums are bilateral Gaussians with shifts 1 and 3. -/
theorem rr_special {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 1) :
    rrSum (exp (-t)) j =
    (∑' n : ℤ, (-1:ℝ)^n * exp (-(5*t) * (n:ℝ)^2 + (((2*j+1:ℕ):ℝ)*t)*n)) := by
  have hq := exp_pos (-t)
  have hq1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  rw [sum_special hq hq1 j hj,
    ← (HasSum.int_rec (head_summable hq hq1 j).hasSum (tail_summable hq hq1 j).hasSum).tsum_eq,
    ← index_pair t j hj]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp
  · rw [← (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ => (-1:ℝ)^n * exp (-(5*t) * (n:ℝ)^2 + (((2*1+1:ℕ):ℝ)*t)*n))]
    apply tsum_congr
    intro n
    simp only [Equiv.neg_apply, zpow_neg, ← inv_zpow, inv_neg, inv_one, Int.cast_neg]
    push_cast
    congr 2
    ring

end Ramanujan.Analytic
