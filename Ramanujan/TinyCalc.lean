import Ramanujan.Decay

/-!
# Operations preserving an exponentially small error

The logarithm and exponential estimates use the original exponential rate.
A difference of errors uses the smaller rate on the common interval.
-/

namespace Ramanujan.Analytic

variable {f g : ℝ → ℝ}

theorem Tiny.small (hf : Tiny f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → |f t| ≤ 1/2 := by
  obtain ⟨c, M, d, hc, hM, hd, he⟩ := hf
  have hden : 0 < 2*M+1 := by positivity
  refine ⟨min d (c/(2*M+1)), lt_min hd (div_pos hc hden), fun t ht htd => ?_⟩
  obtain ⟨hd', hm⟩ := le_min_iff.mp htd
  have hu : 2*M+1 ≤ c/t := (le_div_iff₀ ht).mpr ((le_div_iff₀' hden).mp hm)
  refine (he t ht hd').trans ?_
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (c/t)]

private theorem Tiny.twice (hf : Tiny f)
    (h : ∀ t : ℝ, |f t| ≤ 1/2 → |g t| ≤ 2*|f t|) : Tiny g := by
  obtain ⟨a, ha, hs⟩ := hf.small
  obtain ⟨c, M, d, hc, hM, hd, he⟩ := hf
  refine ⟨c, 2*M, min a d, hc, by positivity, lt_min ha hd, fun t ht htd => ?_⟩
  obtain ⟨ht1, ht2⟩ := le_min_iff.mp htd
  rw [mul_assoc]
  exact (h t (hs t ht ht1)).trans
    (mul_le_mul_of_nonneg_left (he t ht ht2) (by norm_num))

private theorem tiny_log_bound {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x)| ≤ 2*|x| := by
  have hb : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hp : 0 < 1+x := by linarith
  have hg : (1+x)⁻¹ ≤ 1 + 2*|x| := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    have hs := mul_le_mul_of_nonneg_left hb (abs_nonneg x)
    linarith [neg_le_abs x]
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hp],
    by linarith [Real.log_le_sub_one_of_pos hp, le_abs_self x, abs_nonneg x]⟩

theorem Tiny.log_one_add (hf : Tiny f) : Tiny (fun t => Real.log (1+f t)) :=
  hf.twice (fun _ h => tiny_log_bound h)

theorem Tiny.exp_sub_one (hf : Tiny f) : Tiny (fun t => Real.exp (f t)-1) :=
  hf.twice (fun _ h => Real.abs_exp_sub_one_le (h.trans (by norm_num)))

theorem Tiny.sub (hf : Tiny f) (hg : Tiny g) : Tiny (fun t => f t - g t) := by
  obtain ⟨a, A, d, ha, hA, hd, he⟩ := hf
  obtain ⟨b, B, e, hb, hB, he', hu⟩ := hg
  refine ⟨min a b, A+B, min d e, lt_min ha hb, add_nonneg hA hB, lt_min hd he',
    fun t ht htd => ?_⟩
  obtain ⟨ht1, ht2⟩ := le_min_iff.mp htd
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add ((he t ht ht1).trans ?_) ((hu t ht ht2).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_left a b) ht.le))) hA
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right (min_le_right a b) ht.le))) hB

theorem Tiny.scale (hf : Tiny f) (c : ℝ) : Tiny (fun t => c*f t) := by
  obtain ⟨a, M, d, ha, hM, hd, he⟩ := hf
  refine ⟨a, |c| * M, d, ha, mul_nonneg (abs_nonneg _) hM, hd, fun t ht htd => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (he t ht htd) (abs_nonneg _)

end Ramanujan.Analytic
