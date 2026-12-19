import Ramanujan.Interpolation
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform remainder for the formal square root

For a truncation P of W with W² = 1 + X, the square error
1 + X - P² is divisible by X^(N+1), and 1 - P is divisible by X.
The identity (y+1)(y-P) = (y²-P²) + (1-P)(y-P) for y = √x
raises the order of an error estimate one step at a time. The factor
y+1 is at least one even at x = 0. No smoothness at zero is needed.
-/

namespace Ramanujan.Analytic
open PowerSeries

private theorem unit_interval_bound (P : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ M := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro t ht
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

private theorem square_error_dvd (W : PowerSeries ℝ) (hs : W ^ 2 = 1 + X) (N : ℕ) :
    Polynomial.X ^ (N+1) ∣
      (1 + Polynomial.X - (trunc (N+1) W) ^ 2 : Polynomial ℝ) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  have he := coeff_mul_eq_coeff_trunc_mul_trunc W W hi
  rw [← sq W, hs, ← Polynomial.coe_mul, Polynomial.coeff_coe] at he
  rw [Polynomial.coeff_sub, sq, ← he]
  simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    map_add, coeff_one, coeff_X, eq_comm]

private theorem improve_bound (P A B : Polynomial ℝ) (m : ℕ)
    (ha : 1 + Polynomial.X - P ^ 2 = Polynomial.X ^ m * A)
    (hb : 1 - P = Polynomial.X * B)
    (k : ℕ) (hk : k ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |Real.sqrt x - P.eval (x-1)| ≤ C * |x-1| ^ k := by
  induction k with
  | zero =>
    obtain ⟨M,hM,ub⟩ := unit_interval_bound P
    refine ⟨2+M, by positivity, ?_⟩
    intro x hx hx'
    rw [pow_zero, mul_one]
    have ht : |x-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (abs_sub _ _).trans (add_le_add ?_ (ub _ ht))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  | succ k ih =>
    obtain ⟨C,hC,uc⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨M,hM,um⟩ := unit_interval_bound A
    obtain ⟨L,hL,ul⟩ := unit_interval_bound B
    refine ⟨M+L*C, by positivity, ?_⟩
    intro x hx hx'
    let t := x - 1
    have ht : |t| ≤ 1 := by unfold t; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ea := congrArg (Polynomial.eval t) ha
    have eb := congrArg (Polynomial.eval t) hb
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at ea
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X] at eb
    have ex : (Real.sqrt x + 1) * (Real.sqrt x - P.eval t) =
        t ^ m * A.eval t + (t * B.eval t) * (Real.sqrt x - P.eval t) := by
      rw [← ea, ← eb, show 1 + t = x by unfold t; ring]
      linear_combination Real.sq_sqrt hx
    have abs1 : 1 ≤ |Real.sqrt x + 1| :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg x)).trans (le_abs_self _)
    calc
      |Real.sqrt x - P.eval t| ≤ |Real.sqrt x + 1| * |Real.sqrt x - P.eval t| :=
        le_mul_of_one_le_left (abs_nonneg _) abs1
      _ = |t ^ m * A.eval t + (t * B.eval t) * (Real.sqrt x - P.eval t)| := by
        rw [← abs_mul, ex]
      _ ≤ |t ^ m * A.eval t| + |(t * B.eval t) * (Real.sqrt x - P.eval t)| :=
        abs_add_le _ _
      _ ≤ |t| ^ (k+1) * M + (|t| * L) * (C * |t| ^ k) := by
        rw [abs_mul, abs_pow, abs_mul, abs_mul]
        apply add_le_add
        · exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) ht hk)
            (um _ ht) (abs_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (ul _ ht) (abs_nonneg _))
            (uc x hx hx') (abs_nonneg _) (by positivity)
      _ = (M+L*C) * |x-1| ^ (k+1) := by unfold t; ring

/-- The normalized formal square root at 1 approximates √x uniformly
on [0, 2], with the exact next power as an error factor. -/
theorem sqrt_error (W : PowerSeries ℝ) (h0 : constantCoeff ℝ W = 1)
    (hs : W ^ 2 = 1 + X) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |Real.sqrt x - ∑ i ∈ Finset.range (N+1), coeff ℝ i W * (x-1)^i| ≤
        C * |x-1|^(N+1) := by
  obtain ⟨A,ha⟩ := square_error_dvd W hs N
  have hv : Polynomial.X ∣ (1 - trunc (N+1) W : Polynomial ℝ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, coeff_trunc, if_pos (Nat.succ_pos N),
      coeff_zero_eq_constantCoeff_apply, h0, Polynomial.coeff_one, if_pos rfl, sub_self]
  obtain ⟨B,hb⟩ := hv
  obtain ⟨C,hC,h⟩ := improve_bound _ A B (N+1) ha hb (N+1) le_rfl
  refine ⟨C,hC,?_⟩
  intro x hx hx'
  have ev : (trunc (N+1) W).eval (x-1) =
      ∑ i ∈ Finset.range (N+1), coeff ℝ i W * (x-1)^i :=
    eval₂_trunc_eq_sum_range (x-1) (RingHom.id ℝ) (N+1) W
  rw [← ev]
  exact h x hx hx'

end Ramanujan.Analytic
