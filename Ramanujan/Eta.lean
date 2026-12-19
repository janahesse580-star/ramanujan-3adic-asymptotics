import Ramanujan.Pentagonal
import Ramanujan.EtaRegroup
import Ramanujan.GaussPair
import Ramanujan.Inputs

/-!
# Inversion of the Euler product on the positive imaginary axis

The dual sum at the angle π/6 has one vanishing residue class modulo
three. The other two are the halves of the transformed pentagonal sum.
-/

namespace Ramanujan.Analytic
open Real

theorem eta_inversion : EtaIdentity := by
  intro t ht
  have hs : 0 < 4*π^2/t := by positivity
  have ha : 0 < 3*t/2 := by positivity
  have hangle (n : ℕ) : (2*(n:ℝ)+1) * π * (t/2)/(2*(3*t/2)) =
      (2*(n:ℝ)+1) * π/6 := by field_simp; ring
  have hrate : π^2/(3*t/2) = (4*π^2/t)/6 := by ring
  have hlin : (t/2)^2/(4*(3*t/2)) - π^2/(4*(3*t/2)) =
      t/24 - π^2/(6*t) := by field_simp; ring
  have hroot : sqrt (π/(3*t/2)) * sqrt 3 = sqrt (2*π/t) := by
    rw [← sqrt_mul (by positivity), show π/(3*t/2)*3 = 2*π/t by ring]
  rw [pentagonal ht, gauss_pair ha (t/2), hlin, hrate]
  simp_rw [hangle]
  rw [eta_regroup hs, ← pentagonal hs, ← hroot]
  ring

end Ramanujan.Analytic
