import Ramanujan.Approx
import Ramanujan.QSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The normalized ratios with integral shifts satisfy the same recurrence as the
candidate formal expansions. The exact recurrence propagates approximation
from shifts zero and one to all nonnegative integers.
-/

namespace Ramanujan.Analytic

/-- Normalized G_j(q²)/G_0(q²) with its leading factor a^j removed. -/
noncomputable def J (a : ℝ) (j : ℕ) (q : ℝ) : ℝ :=
  B (2*j) q / B 0 q / a^j

theorem J_pos {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 < J a j q :=
  div_pos (div_pos (B_pos hq hq1 _) (B_pos hq hq1 _)) (pow_pos ha _)

theorem J_one_pos {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q < 1) :
    0 < J a 1 q :=
  J_pos ha hq hq1 1

theorem J_recurrence {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    J a j q = a * J a (j+1) q + a^2 * (q^2)^(j+1) * J a (j+2) q := by
  have e0 := B_pos hq hq1 0
  have e := B_recurrence hq hq1 (2*j)
  unfold J
  rw [e, ← pow_mul q 2 (j+1), show 2*(j+1) = 2*j+2 by ring,
    show 2*(j+2) = 2*j+4 by ring, pow_succ a j, pow_add a j 2]
  field_simp
  ring

theorem J_zero {a q : ℝ} (hq : 0 < q) (hq1 : q < 1) : J a 0 q = 1 := by
  rw [J, mul_zero, div_self (B_pos hq hq1 0).ne', pow_zero, div_one]

open PowerSeries

private theorem transfer_approx {f g : ℝ → ℝ} {S : PowerSeries ℝ}
    (hf : Approximates f S)
    (heq : ∀ q : ℝ, 1/2 ≤ q → q < 1 → g q = f q) :
    Approximates g S := by
  intro k
  obtain ⟨C, hc, h⟩ := hf k
  refine ⟨C, hc, ?_⟩
  intro q hlo hhi
  rw [heq q hlo hhi]
  exact h q hlo hhi

/-- Once shift one has its expansion, the exact recurrence propagates the
    expansions to every nonnegative shift. The divisor in each step has
    a positive lower bound on the entire interval [1/2, 1). -/
theorem int_approx {a : ℝ} (ha : 0 < a) (G : ℕ → PowerSeries ℝ)
    (g0 : G 0 = 1)
    (gs : ∀ n : ℕ, G n = C ℝ a * G (n+1) + C ℝ (a ^ 2) * (1 + X) ^ (n + 1) * G (n+2))
    (h1 : Approximates (J a 1) (G 1)) : ∀ j, Approximates (J a j) (G j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
      rw [g0, ← map_one (C ℝ)]
      apply transfer_approx (Approximates.const 1)
      intro q hlo hhi
      exact J_zero (by linarith) hhi
  | one => exact h1
  | more n hn hn1 =>
      have hf := (Approximates.const (a^2)).mul (Approximates.q_sq.pow (n+1))
      have hdiff := hn.sub ((Approximates.const a).mul hn1)
      rw [sub_eq_iff_eq_add'.mpr (gs n)] at hdiff
      have hprod : Approximates (fun q => (a^2 * (q^2)^(n+1)) * J a (n+2) q)
          (C ℝ (a^2) * (1 + X)^(n+1) * G (n+2)) := by
        apply transfer_approx hdiff
        intro q hlo hhi
        exact (sub_eq_iff_eq_add'.mpr (J_recurrence ha (by linarith) hhi n)).symm
      refine Approximates.cancel hprod hf (δ := a^2 * ((1/2)^2)^(n+1)) (by positivity) ?_
      intro q hlo _
      apply le_trans _ (le_abs_self _)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hlo 2) (n+1))
        (sq_nonneg a)

end Ramanujan.Analytic
