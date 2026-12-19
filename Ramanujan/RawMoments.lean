import Ramanujan.Balance
import Ramanujan.IntApprox
import Ramanujan.Interpolation

/-!
# Half-integral and shifted moments of the real q-weights

The random variable V equals q^(2n)/a on index n.  Its square root yields
the half-integral series, while powers of V-1 yield the exact forward
differences of the normalized integral shifts.
-/

namespace Ramanujan.Analytic

variable {a q : ℝ}

theorem hasSum_half (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun n => qTerm 0 q n * Real.sqrt (V a q n)) (B 1 q / Real.sqrt a) := by
  have hterm : (fun n => qTerm 0 q n * Real.sqrt (V a q n)) =
      (fun n => qTerm 1 q n / Real.sqrt a) := by
    funext n
    unfold V qTerm
    have hp : 0 ≤ a := by linarith
    rw [Real.sqrt_div' _ hp, Nat.mul_comm 2 n, pow_mul q n 2,
      Real.sqrt_sq (pow_nonneg hq.le _), ← mul_div_assoc, div_mul_eq_mul_div,
      ← pow_add, show n*(n*2+0)+n = n*(n*2+1) by ring]
  rw [hterm]
  exact (qTerm_summable hq hq1 1).hasSum.div_const _

theorem avg_half (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) :
    avg q (fun n => Real.sqrt (V a q n)) = B 1 q / B 0 q / Real.sqrt a := by
  rw [avg, (hasSum_half ha hq hq1).tsum_eq, div_right_comm]

/-- A normalized HasSum statement retains absolute convergence at each
induction step, so that taking differences commutes with summation. -/
theorem hasSum_mixed (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    HasSum (fun n => qTerm 0 q n * ((V a q n - 1)^i * (V a q n)^j) / B 0 q)
      (Ramanujan.diff (fun k => J a k q) i j) := by
  induction i generalizing j with
  | zero =>
    have ha0 : 0 < a := by linarith
    have hterm : (fun n => qTerm 0 q n * ((V a q n - 1)^0 * (V a q n)^j) / B 0 q) =
        (fun n => qTerm (2*j) q n / B 0 q / a^j) := by
      funext n
      rw [pow_zero, one_mul, qTerm_shift ha0.ne' q, mul_pow]
      apply (eq_div_iff (pow_pos ha0 j).ne').mpr
      rw [div_mul_eq_mul_div]
      ring
    rw [hterm, Ramanujan.diff, J]
    exact ((qTerm_summable hq hq1 (2*j)).hasSum.div_const _).div_const _
  | succ i ih =>
    rw [Ramanujan.diff]
    have h := (ih (j+1)).sub (ih j)
    convert h using 1
    funext n
    rw [pow_succ, pow_succ]
    ring

theorem avg_diff (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) (i : ℕ) :
    avg q (fun n => (V a q n - 1)^i) = Ramanujan.diff (fun j => J a j q) i 0 := by
  simpa only [avg, pow_zero, mul_one, tsum_div_const] using
    (hasSum_mixed ha hq hq1 i 0).tsum_eq

end Ramanujan.Analytic
