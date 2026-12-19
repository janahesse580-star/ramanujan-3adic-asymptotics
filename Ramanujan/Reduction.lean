import Ramanujan.Inputs
import Ramanujan.Watson
import Ramanujan.EtaTail
import Ramanujan.ThetaTail
import Ramanujan.TinyCalc
import Ramanujan.ShiftDecay

/-!
# Deriving the original asymptotic expansion from the three identities

The separate module Identities supplies all three proofs.
-/

namespace Ramanujan.Analytic
open PowerSeries Model

theorem Tiny.congr {f g : ℝ → ℝ} (hf : Tiny f) (h : ∀ t : ℝ, 0 < t → g t = f t) :
    Tiny g := by
  obtain ⟨c,M,δ,hc,hM,hd,hb⟩ := hf
  refine ⟨c,M,δ,hc,hM,hd,?_⟩
  intro t ht ht'
  rw [h t ht]
  exact hb t ht ht'

theorem eta_error_tiny (he : EtaIdentity) : Tiny etaError := by
  have hp := Real.pi_pos
  exact (eta_tiny (show 0 < 4*Real.pi^2 by positivity)).congr (fun _ ht => eta_remainder he ht)

theorem zero_error_tiny (hz : ThetaZeroIdentity) : Tiny zeroError := by
  have hp := Real.pi_pos
  have p := (theta_tiny 1).log_one_add.sub (eta_tiny (show 0 < 2*Real.pi^2 by positivity))
  exact p.congr (fun _ ht => zero_remainder hz ht)

theorem ratio_flat (hz : ThetaZeroIdentity) (ho : ThetaOneIdentity) : ShiftFlat := by
  have p := ((theta_tiny 3).log_one_add.sub (theta_tiny 1).log_one_add).scale 5
  exact shift_of_tiny (p.exp_sub_one.congr (fun _ ht => ratio_remainder hz ho ht))

theorem expansion_of_identities (he : EtaIdentity)
    (hz : ThetaZeroIdentity) (ho : ThetaOneIdentity) :
    TimeExpansion regular regularLog :=
  original_expansion watson (ratio_flat hz ho) (zero_error_tiny hz).flat (eta_error_tiny he).flat

/-- Existence and uniqueness of the expansion of the original log after
subtracting the singular terms, and the exact order of each coefficient
from degree two on. The assumptions are only three function identities. -/
theorem original_result_of_identities (he : EtaIdentity)
    (hz : ThetaZeroIdentity) (ho : ThetaOneIdentity) :
    (∃! S : PowerSeries ℝ, TimeExpansion regular S) ∧
    ∀ S : PowerSeries ℝ, TimeExpansion regular S →
      ∀ k : ℕ, 2 ≤ k →
        coeff ℝ k S ≠ 0 ∧
        (∀ z : ℤ, HasThreeOrder (coeff ℝ k S) z ↔ z = -(padicValNat 3 k.factorial : ℤ)) ∧
        ∃ u : Base, (k.factorial : ℝ) * coeff ℝ k S = realEmb u ∧
          rho u = (if k % 2 = 0 then 1 else -d) ∧ ¬(3:Base) ∣ u := by
  have ht := expansion_of_identities he hz ho
  refine ⟨⟨regularLog,ht,fun _ h => h.unique ht⟩,?_⟩
  intro S h k hk
  rw [h.unique ht]
  exact ⟨(Ramanujan.main k hk).1, (Ramanujan.main k hk).2, factorial_clearing k hk⟩

end Ramanujan.Analytic
