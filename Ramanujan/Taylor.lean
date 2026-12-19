import Ramanujan.Moment
import Ramanujan.SqrtError
import Ramanujan.RawMoments

/-!
# Interpolation of the actual half shift by integral shifts

Only finite polynomials are interchanged with the infinite average.
No regularity of the original series at the boundary is presumed.
-/

namespace Ramanujan.Analytic

open PowerSeries
variable {a q : ℝ}

noncomputable def Jhalf (a q : ℝ) : ℝ :=
  B 1 q / B 0 q / Real.sqrt a

noncomputable def interp (W : PowerSeries ℝ) (a : ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, coeff ℝ i W * Ramanujan.diff (fun j => J a j q) i 0

theorem avg_polynomial (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1)
    (W : PowerSeries ℝ) (N : ℕ) :
    let F := fun n => ∑ i ∈ Finset.range N, coeff ℝ i W * (V a q n - 1)^i
    HasAvg q F ∧ avg q F = interp W a N q := by
  induction N with
  | zero =>
    simp only [interp, Finset.range_zero, Finset.sum_empty]
    exact ⟨hasAvg_const hq hq1 _,avg_const hq hq1 _⟩
  | succ m ih =>
    have hv : HasAvg q (fun n => (V a q n - 1)^m) := by
      apply hasAvg_of_bound hq hq1 1
      intro n
      rw [abs_pow,abs_sub_comm,← abs_pow]
      exact central_bound (V_bounds ha hq hq1 n).1 (V_bounds ha hq hq1 n).2 _
    simp only [Finset.sum_range_succ]
    refine ⟨ih.1.add (hv.scale _),?_⟩
    rw [avg_add ih.1 (hv.scale _),ih.2,avg_scale,avg_diff ha hq hq1]
    exact (Finset.sum_range_succ _ _).symm

/-- With the root and the two algebraic identities fixed, this is unconditional
on the whole open interval (0,1). There is no modular-form input here. -/
theorem interpolation_bound (W : PowerSeries ℝ) (hw : constantCoeff ℝ W = 1)
    (hs : W^2 = 1+X) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : ℝ, 1/2 ≤ a → a+a^2=1 → 0 < q → q < 1 →
      |Jhalf a q - interp W a (2*m+2) q| ≤ C * (1-q^2)^(m+1) := by
  obtain ⟨K,hK,he⟩ := sqrt_error W hw hs (2*m+1)
  obtain ⟨L,hL,hm⟩ := moment_bound (m+1)
  refine ⟨K * L, mul_nonneg hK hL,?_⟩
  intro a q ha hrel hq hq1
  have hp := avg_polynomial ha hq hq1 W (2*m+2)
  have hf : HasAvg q (fun n => Real.sqrt (V a q n)) := (hasSum_half ha hq hq1).summable
  rw [Jhalf, ← avg_half ha hq hq1, ← hp.2, ← avg_sub hf hp.1]
  refine (avg_abs_le hq hq1 ((hasAvg_central ha hq hq1 (2*(m+1))).scale K) ?_).trans ?_
  · intro n
    obtain ⟨h0,h2⟩ := V_bounds ha hq hq1 n
    have h := he _ h0 h2
    rw [abs_sub_comm (V a q n) 1, show 2*m+1+1=2*(m+1) by omega,(even_two_mul _).pow_abs] at h
    rw [show 2*m+2=2*(m+1) by omega]
    exact h
  · rw [avg_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm a q ha hrel hq hq1) hK

end Ramanujan.Analytic
