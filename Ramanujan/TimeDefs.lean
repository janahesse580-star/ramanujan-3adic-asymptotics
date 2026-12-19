import Ramanujan.Approx
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Ramanujan.Analytic
open PowerSeries

/-- Order k approximation at t = 0 from the right. -/
def TimeAt (f : ℝ → ℝ) (S : PowerSeries ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    |f t - polyEval S k t| ≤ C * t^(k+1)

def TimeExpansion (f : ℝ → ℝ) (S : PowerSeries ℝ) : Prop :=
  ∀ k : ℕ, TimeAt f S k

/-- Exponential truncated in the input, not in its outer coordinate. -/
noncomputable def expPoly (S : PowerSeries ℝ) (k : ℕ) : PowerSeries ℝ :=
  ∑ i ∈ Finset.range (k+1), C ℝ ((i.factorial : ℝ)⁻¹) * S^i

end Ramanujan.Analytic
