import Ramanujan.QSum
import Mathlib.Tactic.Linarith

/-!
A uniform bound for the odd-power test function in the moment recurrence.
We use |1 - Qx| ≤ |1 - x| + (1 - Q), and retain the factor (1 - Q)
in both terms of the difference. The estimate includes r = 0 and Q = 1.
-/

namespace Ramanujan.Analytic

private theorem max_even_bound (r : ℕ) (a b : ℝ) :
    (max |a| b) ^ (2*r) ≤ a ^ (2*r) + b ^ (2*r) := by
  rcases max_choice |a| b with ha | hb
  · rw [ha, (even_two_mul r).pow_abs]
    exact le_add_of_nonneg_right ((even_two_mul r).pow_nonneg b)
  · rw [hb]
    exact le_add_of_nonneg_left ((even_two_mul r).pow_nonneg a)

/-- Difference estimate for f(x) = (1 - x)^(2r+1) on [0,2]. -/
theorem point_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q x : ℝ), 0 ≤ Q → Q ≤ 1 → 0 ≤ x → x ≤ 2 →
      |Q * (1-Q*x)^(2*r+1) - (1-x)^(2*r+1)| ≤
        C * (1-Q) * ((1-x)^(2*r) + (1-Q)^(2*r)) := by
  let m := 2*r+1
  refine ⟨(1 + 2*(m:ℝ)) * 2^(2*r), by positivity, ?_⟩
  intro Q x hQ hQ1 hx hx2
  let A := 1-Q*x
  let B := 1-x
  let t := 1-Q
  let M := max |B| t
  let L := max |A| |B|
  have ht : 0 ≤ t := sub_nonneg.mpr hQ1
  have hB : |B| ≤ M := le_max_left _ _
  have htM : t ≤ M := le_max_right _ _
  have hM : 0 ≤ M := ht.trans htM
  have hA : |A| ≤ 1 := by
    have hi : Q*x ≤ 2 := (mul_le_of_le_one_left hx hQ1).trans hx2
    have lo := mul_nonneg hQ hx
    dsimp [A]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |A-B| ≤ 2*t := by
    rw [show A-B = x*t by dsimp [A, B, t]; ring, abs_mul, abs_of_nonneg hx, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hx2 ht
  have hL : L ≤ 2*M := by
    rw [two_mul]
    refine max_le ?_ (hB.trans (le_add_of_nonneg_right hM))
    calc
      |A| = |Q*B + t| := by rw [show A = Q*B + t by dsimp [A, B, t]; ring]
      _ ≤ |Q*B| + |t| := abs_add_le _ _
      _ ≤ M + M := by
        rw [abs_mul, abs_of_nonneg hQ, abs_of_nonneg ht]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg B) hQ1).trans hB) htM
  have hAL : |A| ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := (abs_nonneg A).trans hAL
  have htail : |A^m| ≤ L^(2*r) := by
    rw [abs_pow, show m = 2*r+1 by rfl, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg A) _) hA).trans
      (pow_le_pow_left₀ (abs_nonneg A) hAL _)
  have hpow : |A^m - B^m| ≤ 2*t*(m:ℝ)*L^(2*r) := by
    refine (abs_pow_sub_pow_le A B m).trans ?_
    rw [show m - 1 = 2*r by exact Nat.add_sub_cancel _ _]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _))
      (pow_nonneg hL0 _)
  calc
    |Q*A^m - B^m| = |(Q-1)*A^m + (A^m - B^m)| := by congr 1; ring
    _ ≤ |(Q-1)*A^m| + |A^m - B^m| := abs_add_le _ _
    _ ≤ t * L^(2*r) + 2*t*(m:ℝ)*L^(2*r) := by
      rw [abs_mul, abs_sub_comm Q, abs_of_nonneg ht]
      exact add_le_add (mul_le_mul_of_nonneg_left htail ht) hpow
    _ = (1 + 2*(m:ℝ)) * t * L^(2*r) := by ring
    _ ≤ (1 + 2*(m:ℝ)) * t * (2*M)^(2*r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL _) (by positivity)
    _ = (1 + 2*(m:ℝ)) * 2^(2*r) * t * M^(2*r) := by rw [mul_pow]; ring
    _ ≤ (1 + 2*(m:ℝ)) * 2^(2*r) * t * (B^(2*r) + t^(2*r)) :=
      mul_le_mul_of_nonneg_left (max_even_bound r B t) (by positivity)

end Ramanujan.Analytic
