import Ramanujan.Eta
import Ramanujan.GaussFive
import Ramanujan.RogersStep
import Ramanujan.RogersLimit
import Ramanujan.RogersSpecial
import Ramanujan.ThetaEnd

/-!
# The two Rogers–Ramanujan series and their real-axis transformations
-/

namespace Ramanujan.Analytic
open Real

/-- The entire integral-shift family, before splitting the two initial sums. -/
theorem rogers_family {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    etaProduct (q^2) * B (2*k) q = rrSum q k :=
  rr_limit_eq hq hq1
    (rr_step hq hq1 (rrTerm_summable hq hq1) (rrW_summable hq hq1)) k

/-- Rogers–Ramanujan in bilateral series form. -/
theorem rogers_bilateral {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 1) :
    etaProduct ((exp (-t))^2) * B (2*j) (exp (-t)) =
      ∑' n : ℤ, (-1:ℝ)^n * exp (-(5*t) * (n:ℝ)^2 + (((2*j+1:ℕ):ℝ)*t)*n) := by
  rw [rogers_family (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos ht))]
  exact rr_special ht j hj

theorem theta_inversions : ThetaZeroIdentity ∧ ThetaOneIdentity := by
  apply theta_both eta_inversion
  intro t ht j hj
  rw [rogers_bilateral ht j hj]
  exact gauss_five ht (2*j+1) (theta_cos_pos j hj).ne'

theorem eta_and_theta : EtaIdentity ∧ ThetaZeroIdentity ∧ ThetaOneIdentity :=
  ⟨eta_inversion, theta_inversions⟩

end Ramanujan.Analytic
