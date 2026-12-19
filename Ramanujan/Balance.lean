import Ramanujan.QSum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Exact weighted-average identity

The index shift for G₀ sends V to q² V.  The zero-index contribution
vanishes before shifting, and every series split below is summable.
-/

namespace Ramanujan.Analytic

/-- The random variable Qⁿ/a with Q = q². -/
noncomputable def V (a q : ℝ) (n : ℕ) := q^(2*n) / a

/-- Expectation for the weights in G₀(q²). -/
noncomputable def avg (q : ℝ) (f : ℕ → ℝ) :=
  (∑' n, qTerm 0 q n * f n) / B 0 q

variable {a q : ℝ}

theorem V_bounds (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ V a q n ∧ V a q n ≤ 2 := by
  have hp : 0 < a := by linarith
  exact ⟨div_nonneg (pow_nonneg hq.le _) hp.le,
    (div_le_iff₀ hp).mpr ((pow_le_one₀ hq.le hq1.le).trans (by linarith))⟩

theorem V_succ (a q : ℝ) (n : ℕ) : V a q (n+1) = q^2 * V a q n := by
  unfold V
  rw [show 2*(n+1) = 2 + 2*n by ring, pow_add, mul_div_assoc]

theorem weighted_summable (hq : 0 < q) (hq1 : q < 1) (m : ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ 1) : Summable (fun n => qTerm m q n * f n) := by
  apply Summable.of_norm_bounded _ (qTerm_summable hq hq1 m)
  intro n
  have ht := (qTerm_pos hq hq1 m n).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (hf n) ht).trans_eq (mul_one _)

theorem avg_summable (hq : 0 < q) (hq1 : q < 1) {f : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ 1) : Summable (fun n => qTerm 0 q n * f n) :=
  weighted_summable hq hq1 0 hf

/-- Multiplication by (aV)ᵐ shifts the half-integral index by 2m. -/
theorem qTerm_shift (ha : a ≠ 0) (q : ℝ) (m n : ℕ) :
    qTerm (2*m) q n = qTerm 0 q n * (a * V a q n)^m := by
  unfold qTerm V
  rw [mul_div_cancel₀ _ ha, ← pow_mul, div_mul_eq_mul_div, ← pow_add,
      show n*(2*n+2*m) = n*(2*n+0) + 2*n*m by ring]

/-- Weighted identity valid for every real function bounded by 1 on [0,2]. -/
theorem balance (ha : 1/2 ≤ a) (he : a + a^2 = 1) (hq : 0 < q) (hq1 : q < 1)
    (f : ℝ → ℝ) (hf : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |f x| ≤ 1) :
    avg q (fun n => (1-V a q n)*(1+a^2*V a q n)*f (V a q n)) =
      avg q (fun n => a^2*(V a q n)^2*(q^2*f (q^2*V a q n) - f (V a q n))) := by
  have ha0 : a ≠ 0 := by linarith
  let L := fun n => (qTerm 0 q n - qTerm 2 q n) * f (V a q n)
  let S := fun n => qTerm 4 q n * f (V a q n)
  have hb : ∀ n, |f (V a q n)| ≤ 1 :=
    fun n => hf _ (V_bounds ha hq hq1 n).1 (V_bounds ha hq hq1 n).2
  have hS : Summable S := weighted_summable hq hq1 4 hb
  have hL : Summable L := by
    apply ((avg_summable hq hq1 hb).sub (weighted_summable hq hq1 2 hb)).congr
    intro n
    exact (sub_mul _ _ _).symm
  have htail : Summable (fun n => L (n+1)) := (summable_nat_add_iff 1).mpr hL
  have hsum : (∑' n, L n) = ∑' n, L (n+1) := by
    have hzero : L 0 = 0 := by simp [L, qTerm_zero]
    rw [hL.tsum_eq_zero_add, hzero, zero_add]
  have h2 (n : ℕ) : qTerm 2 q n = qTerm 0 q n * (a * V a q n) := by
    simpa only [pow_one] using qTerm_shift ha0 q 1 n
  have h4 (n : ℕ) : qTerm 4 q n = qTerm 0 q n * (a * V a q n)^2 :=
    qTerm_shift ha0 q 2 n
  unfold avg
  apply congrArg (fun z => z / B 0 q)
  calc
    _ = ∑' n, (L n - S n) := by
      apply tsum_congr
      intro n
      have he' : a^2 = 1-a := by linarith
      unfold L S
      rw [h2, h4, mul_pow, he']
      ring
    _ = ∑' n, (L (n+1) - S n) := by
      rw [hL.tsum_sub hS, htail.tsum_sub hS, hsum]
    _ = _ := by
      apply tsum_congr
      intro n
      unfold L S
      rw [show qTerm 0 q (n+1) - qTerm 2 q (n+1) =
            q^2 * qTerm 4 q n from qTerm_step hq hq1 0 n, h4, V_succ]
      ring

end Ramanujan.Analytic
