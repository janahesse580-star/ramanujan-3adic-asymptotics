import Ramanujan.LinearTerm
import Ramanujan.Identities
import Ramanujan.Explicit
import Ramanujan.Reduction

/-!
# The logarithmic asymptotic coefficients of the original q-series

All functional identities are proved in the project.
-/

namespace Ramanujan.Analytic
open PowerSeries Model

theorem full_expansion : TimeExpansion regular regularLog :=
  expansion_of_identities eta_inversion theta_inversions.1 theta_inversions.2

/-- Existence, uniqueness, exact valuation and nonvanishing at every order k ≥ 2. -/
theorem original_result :
    (∃! S : PowerSeries ℝ, TimeExpansion regular S) ∧
    ∀ S : PowerSeries ℝ, TimeExpansion regular S →
      ∀ k : ℕ, 2 ≤ k →
        coeff ℝ k S ≠ 0 ∧
        (∀ z : ℤ, HasThreeOrder (coeff ℝ k S) z ↔ z = -(padicValNat 3 k.factorial : ℤ)) ∧
        ∃ u : Base, (k.factorial : ℝ) * coeff ℝ k S = realEmb u ∧
          rho u = (if k % 2 = 0 then 1 else -d) ∧ ¬(3:Base) ∣ u :=
  original_result_of_identities eta_inversion theta_inversions.1 theta_inversions.2

/-- In ordinary integers, the two residues are 1 and −√5 modulo three
times the ring ℤ[√5,1/10]. -/
theorem integer_residues (S : PowerSeries ℝ) (hs : TimeExpansion regular S)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b : ℤ, ∃ N : ℕ, (k.factorial : ℝ) * coeff ℝ k S =
      (if k % 2 = 0 then (1:ℝ) else -Real.sqrt 5) +
        3 * ((a:ℝ) + (b:ℝ) * Real.sqrt 5) / (10:ℝ)^N := by
  obtain ⟨u,hu,hr,_⟩ := (original_result.2 S hs k hk).2.2
  rw [hu]
  exact explicit_residue u k hr

theorem regular_zero : coeff ℝ 0 regularLog = 0 := by
  rw [regularLog, map_sub, coeff_C_mul, coeff_X, if_neg (by decide), mul_zero, sub_zero,
    coeff_zero_eq_constantCoeff_apply, logSeries_spec.1]

/-- The valuation and nonvanishing also hold in degree one.
The residue in degree one is +√5, unlike the higher odd degrees. -/
theorem positive_orders :
    (∃! S : PowerSeries ℝ, TimeExpansion regular S) ∧
    ∀ S : PowerSeries ℝ, TimeExpansion regular S →
      ∀ k : ℕ, 1 ≤ k → coeff ℝ k S ≠ 0 ∧
        ∀ z : ℤ, HasThreeOrder (coeff ℝ k S) z ↔
           z = -(padicValNat 3 k.factorial : ℤ) := by
  refine ⟨original_result.1, ?_⟩
  intro S hs k hk
  rw [hs.unique full_expansion]
  rcases hk.eq_or_lt with e | h
  · subst k
    simpa using regular_one_order
  · exact Ramanujan.main k h

/-- The statement in ordinary real and integer arithmetic. The only
data are the asymptotic sequence and its integer witnesses. -/
theorem explicit_statement :
    let expands := fun c : ℕ → ℝ => ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        |Real.log (∑' n : ℕ, (Real.exp (-t))^(n*(n+1)/2) /
            (∏ j ∈ Finset.range n, (1 - (Real.exp (-t))^(j+1)))^2) -
          (Real.pi^2/(5*t) + Real.log (t/(2*Real.pi*Real.sqrt 5))/2) -
          ∑ i ∈ Finset.range (k+1), c i * t^i| ≤ C * t^(k+1)
    (∃! c : ℕ → ℝ, expands c) ∧
      ∀ c : ℕ → ℝ, expands c →
        c 0 = 0 ∧ c 1 = Real.sqrt 5 / 40 ∧
        ∀ k : ℕ, 2 ≤ k → c k ≠ 0 ∧
          ∃ a b : ℤ, ∃ N : ℕ, (k.factorial : ℝ) * c k =
            (if k % 2 = 0 then (1:ℝ) else -Real.sqrt 5) +
              3 * ((a:ℝ) + (b:ℝ) * Real.sqrt 5) / (10:ℝ)^N := by
  intro expands
  let c₀ := fun i => coeff ℝ i regularLog
  have hc : expands c₀ := full_expansion
  have hu (c : ℕ → ℝ) (h : expands c) : c = c₀ := by
    have he : TimeExpansion regular (PowerSeries.mk c) := by
      intro k
      unfold TimeAt polyEval
      simp only [coeff_mk]
      exact h k
    have h' := he.unique full_expansion
    funext i
    rw [← coeff_mk i c, h']
  refine ⟨⟨c₀,hc,hu⟩,?_⟩
  intro c h
  rw [hu c h]
  refine ⟨regular_zero,regular_linear,?_⟩
  intro k hk
  exact ⟨(Ramanujan.main k hk).1,integer_residues regularLog full_expansion k hk⟩

end Ramanujan.Analytic
