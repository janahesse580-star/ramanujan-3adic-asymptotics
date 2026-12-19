import Ramanujan.Transport
import Ramanujan.ExpEstimate
import Ramanujan.ExpFormal
import Ramanujan.Original
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytic logarithm and the normalization of the original series

All statements about real functions are estimates on the positive
punctured half-neighborhood of t=0. The four inputs from classical
q-identities and transformations are explicit propositions.
-/

namespace Ramanujan.Analytic
open PowerSeries

theorem log_expansion {f : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hs : constantCoeff ℝ S = 0) (ht : constantCoeff ℝ T = 1)
    (hd : T * derivative ℝ S = derivative ℝ T) (hf : TimeExpansion f T) :
    TimeExpansion (fun t => Real.log (f t)) S := by
  intro k
  apply log_transfer hs ht k (hf k)
  have he : TimeAt (fun t => Real.exp (polyEval S k t)) (expPoly S k) k := by
    obtain ⟨K,hK,δ,hδ,hb⟩ := exp_estimate S hs k
    exact (time_powers (time_eval S k) (fun i => (i.factorial : ℝ)⁻¹) (k+1)).of_error hK hδ hb
  exact he.same (expPoly_coeff hs ht hd k)

theorem actual_log (h : ShiftFlat) :
    TimeExpansion (fun t => Real.log (actualHalf (Real.exp (-t)))) logSeries := by
  have h0 : constantCoeff ℝ transported = 1 := by
    rw [transported, flow_const, H_data.1, map_one]
  exact log_expansion logSeries_spec.1 h0 logSeries_spec.2 (transported_expansion h)

/-- The exact real q-identity. -/
def WatsonIdentity : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → original q = B 1 q / etaProduct q

noncomputable def zeroError (t : ℝ) : ℝ :=
  Real.log (B 0 (Real.exp (-t))) -
    (Real.pi^2 / (30*t) - t/30 - Real.log (alpha * Real.sqrt 5)/2)

noncomputable def etaError (t : ℝ) : ℝ :=
  Real.log (etaProduct (Real.exp (-t))) -
    (Real.log (2*Real.pi/t)/2 + t/24 - Real.pi^2/(6*t))

/-- Regular part including the linear term. -/
noncomputable def regular (t : ℝ) : ℝ :=
  Real.log (original (Real.exp (-t))) -
    (Real.pi^2/(5*t) + Real.log (t/(2*Real.pi*Real.sqrt 5))/2)

theorem normalization (hw : WatsonIdentity) {t : ℝ} (ht : 0 < t) :
    regular t = Real.log (actualHalf (Real.exp (-t))) - (3/40)*t +
      zeroError t - etaError t := by
  have hq := Real.exp_pos (-t)
  have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he := etaProduct_pos hq hq1
  have hb := B_pos hq hq1 0
  have hc := B_pos hq hq1 1
  have hd : 0 < Real.sqrt 5 := by positivity
  have ha := alpha_pos
  have hp := Real.pi_pos
  have hp2 : 0 < 2*Real.pi := by positivity
  unfold regular actualHalf zeroError etaError
  rw [hw _ hq hq1, Real.log_div hc.ne' he.ne',
    Real.log_div (div_pos hc hb).ne' (Real.sqrt_pos.mpr ha).ne',
    Real.log_div hc.ne' hb.ne', Real.log_sqrt ha.le,
    Real.log_mul ha.ne' hd.ne', Real.log_div hp2.ne' ht.ne',
    Real.log_div ht.ne' (mul_pos hp2 hd).ne', Real.log_mul hp2.ne' hd.ne']
  field_simp
  ring

theorem original_expansion (hw : WatsonIdentity) (hs : ShiftFlat)
    (hg : TimeExpansion zeroError 0) (he : TimeExpansion etaError 0) :
    TimeExpansion regular regularLog := by
  intro k
  have ht := (((actual_log hs k).sub ((TimeAt.const (3/40) k).mul (TimeAt.id k))).add
    (hg k)).sub (he k)
  rw [add_zero, sub_zero] at ht
  exact ht.of_error (g := regular) (C := 0) (δ := 1) le_rfl zero_lt_one
    (by intro t h _; simp only [normalization hw h, sub_self, abs_zero, zero_mul, le_refl])

end Ramanujan.Analytic
