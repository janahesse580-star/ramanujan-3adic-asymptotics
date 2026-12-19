import Ramanujan.Original

/-!
# The recurrence for Euler's pentagonal series

For fixed parameters a and b, sum a geometric weight against a shifted
finite product.  Factoring the first or last factor of that product
gives the two relations needed to shift both parameters together.
-/

namespace Ramanujan.Analytic

open Filter Topology

private noncomputable def pentTerm (q : ℝ) (a b n : ℕ) : ℝ :=
  q^((a+1)*n) * (poch q (b+n) / poch q b)

private noncomputable def pentSum (q : ℝ) (a b : ℕ) : ℝ :=
  ∑' n, pentTerm q a b n

/-- The series on the diagonal of the two-parameter family. -/
noncomputable def pentR (q : ℝ) (k : ℕ) : ℝ := pentSum q k k

variable {q : ℝ}

private theorem pentTerm_bound (hq : 0 < q) (hq1 : q < 1) (a b n : ℕ) :
    ‖pentTerm q a b n‖ ≤ q^n := by
  have hb : poch q (b+n) ≤ poch q b := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [← Nat.add_assoc, poch_succ]
      exact (mul_le_of_le_one_right (poch_pos hq hq1 _).le
        (sub_le_self _ (pow_nonneg hq.le _))).trans ih
  have hp := poch_pos hq hq1 b
  have ht := poch_pos hq hq1 (b+n)
  unfold pentTerm
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (pow_nonneg hq.le _) ((div_le_one hp).mpr hb)).trans ?_
  exact pow_le_pow_of_le_one hq.le hq1.le (by rw [Nat.succ_mul]; omega)

private theorem pent_summable (hq : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    Summable (pentTerm q a b) :=
  Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1)
    (pentTerm_bound hq hq1 a b)

theorem pent_bound (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    ‖pentR q k‖ ≤ (1-q)⁻¹ :=
  tsum_of_norm_bounded (hasSum_geometric_of_lt_one hq.le hq1) (pentTerm_bound hq hq1 k k)

private theorem pent_zero (hq : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    pentTerm q a b 0 = 1 := by
  simp [pentTerm, (poch_pos hq hq1 b).ne']

private theorem pent_first (hq : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    pentSum q a b = 1 + q^(a+1) * (1 - q^(b+1)) * pentSum q a (b+1) := by
  unfold pentSum
  rw [(pent_summable hq hq1 a b).tsum_eq_zero_add, pent_zero hq hq1, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  have hp := (poch_pos hq hq1 b).ne'
  have hf := (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero b))).ne'
  unfold pentTerm
  rw [show b+(n+1) = b+1+n by omega, poch_succ q b, Nat.mul_succ, pow_add]
  field_simp
  ring

private theorem pent_last (hq : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    (1 - q^(a+1)) * pentSum q a b =
      1 - q^(a+b+2) * pentSum q (a+1) b := by
  have hs : pentSum q a b =
      1 + (q^(a+1) * pentSum q a b - q^(a+b+2) * pentSum q (a+1) b) := by
    unfold pentSum
    conv_lhs => rw [(pent_summable hq hq1 a b).tsum_eq_zero_add, pent_zero hq hq1]
    -- Rewrite the tail as a difference of two summable series.
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((pent_summable hq hq1 a b).mul_left _).tsum_sub
        ((pent_summable hq hq1 (a+1) b).mul_left _)]
    congr 1
    apply tsum_congr
    intro n
    unfold pentTerm
    rw [← Nat.add_assoc b n 1, poch_succ, Nat.mul_succ, Nat.succ_mul (a+1) n,
      show a+b+2 = a+1+(b+1) by omega, show b+n+1 = b+1+n by omega]
    simp only [pow_add]
    ring
  linarith

theorem pent_step (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    pentR q k = 1 + q^(k+1) - q^(3*k+4) * pentR q (k+1) := by
  unfold pentR
  rw [pent_first hq hq1 k k, mul_assoc, pent_last hq hq1,
    show 3*k+4 = k+1+(k+(k+1)+2) by omega, pow_add q (k+1)]
  ring

theorem pent_init (hq : 0 < q) (hq1 : q < 1) :
    etaProduct q = 1 - q * pentR q 0 := by
  have he (n : ℕ) : poch q n = 1 - q * ∑ j ∈ Finset.range n, pentTerm q 0 0 j := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [poch_succ, Finset.sum_range_succ]
      have ht : pentTerm q 0 0 n = q^n * poch q n := by simp [pentTerm, poch]
      rw [ht, pow_succ]
      linear_combination ih
  exact tendsto_nhds_unique (poch_tendsto hq hq1)
    ((tendsto_const_nhds.sub (((pent_summable hq hq1 0 0).hasSum.tendsto_sum_nat).const_mul q)).congr
      fun n => (he n).symm)

end Ramanujan.Analytic
