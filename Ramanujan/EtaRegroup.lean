import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Regrouping the cosine factor at angle π/6

Only indices 0 and 2 modulo 3 contribute. They are respectively the
nonpositive and positive halves of the bilateral pentagonal series.
-/

namespace Ramanujan.Analytic
open Real

private def etaIndex (n : ℤ) : ℕ :=
  if n ≤ 0 then (-3*n).toNat else (3*n-1).toNat

private theorem etaIndex_injective : Function.Injective etaIndex := by
  intro n m
  unfold etaIndex
  split_ifs <;> omega

private theorem etaIndex_support (s : ℝ) :
    Function.support (fun n : ℕ => 2 * cos ((2*(n:ℝ)+1) * π/6) *
      exp (-(s/6) * n * ((n:ℝ)+1))) ⊆ Set.range etaIndex := by
  intro n hn
  by_cases h0 : n % 3 = 0
  · refine ⟨-((n/3 : ℕ) : ℤ), ?_⟩
    unfold etaIndex
    split <;> omega
  by_cases h2 : n % 3 = 2
  · refine ⟨((n/3 : ℕ) : ℤ) + 1, ?_⟩
    unfold etaIndex
    split <;> omega
  let m := n/3
  have he : n = 3 * m + 1 := by unfold m; omega
  apply False.elim
  apply hn
  have hcos : cos ((2*(n:ℝ)+1) * π/6) = 0 := by
    rw [he, show (2*((3*m+1:ℕ):ℝ)+1) * π/6 = π/2 + m * π by push_cast; ring,
      cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
  simp only [hcos, mul_zero, zero_mul]

private theorem etaIndex_term (s : ℝ) (n : ℤ) :
    2 * cos ((2*(etaIndex n:ℝ)+1) * π/6) * exp (-(s/6) * etaIndex n * ((etaIndex n:ℝ)+1)) =
      sqrt 3 * ((-1:ℝ)^n * exp (-(3*s/2) * (n:ℝ)^2 + (s/2)*n)) := by
  by_cases hn : n ≤ 0
  · have hi : (etaIndex n : ℤ) = -3*n := by
      rw [etaIndex, if_pos hn, Int.toNat_of_nonneg (by omega)]
    have hi' : (etaIndex n : ℝ) = -3*n := by exact_mod_cast hi
    rw [hi', show (2*(-3*(n:ℝ))+1) * π/6 = π/6 - n*π by ring,
        cos_sub_int_mul_pi, cos_pi_div_six,
        show -(s/6) * (-3*(n:ℝ)) * (-3*(n:ℝ)+1) = -(3*s/2) * (n:ℝ)^2 + (s/2)*n by ring]
    ring
  · have hi : (etaIndex n : ℤ) = 3*n-1 := by
      rw [etaIndex, if_neg hn, Int.toNat_of_nonneg (by omega)]
    have hi' : (etaIndex n : ℝ) = 3*n-1 := by exact_mod_cast hi
    rw [hi', show (2*(3*(n:ℝ)-1)+1) * π/6 = -(π/6) + n*π by ring,
        cos_add_int_mul_pi, cos_neg, cos_pi_div_six,
        show -(s/6) * (3*(n:ℝ)-1) * (3*(n:ℝ)-1+1) = -(3*s/2) * (n:ℝ)^2 + (s/2)*n by ring]
    ring

theorem eta_regroup {s : ℝ} (_hs : 0 < s) :
    (∑' n : ℕ, 2 * cos ((2*(n:ℝ)+1) * π/6) * exp (-(s/6) * n * ((n:ℝ)+1))) =
      sqrt 3 * (∑' n : ℤ, (-1:ℝ)^n * exp (-(3*s/2) * (n:ℝ)^2 + (s/2)*n)) := by
  rw [← etaIndex_injective.tsum_eq (etaIndex_support s), ← tsum_mul_left]
  exact tsum_congr (etaIndex_term s)

end Ramanujan.Analytic
