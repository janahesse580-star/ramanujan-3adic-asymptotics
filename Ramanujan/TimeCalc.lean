import Ramanujan.TimeDefs

/-!
# Finite-order calculus in the variable t

The estimates hold on some punctured interval (0,δ].  In a product
it suffices to know both expansions at the single requested order.
-/

namespace Ramanujan.Analytic

open PowerSeries

variable {f g : ℝ → ℝ} {S T : PowerSeries ℝ} {k m : ℕ}

theorem TimeAt.of_error (hf : TimeAt f S k) {C δ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → |g t - f t| ≤ C * t^(k+1)) :
    TimeAt g S k := by
  obtain ⟨A, hA, d, hD, he⟩ := hf
  refine ⟨C+A, add_nonneg hC hA, min δ d, lt_min hd hD, fun t ht htd => ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ (f t) _).trans
    (add_le_add (h t ht (le_min_iff.mp htd).1) (he t ht (le_min_iff.mp htd).2))

theorem TimeAt.const (c : ℝ) (k : ℕ) : TimeAt (fun _ => c) (C ℝ c) k := by
  exact ⟨0, le_rfl, 1, zero_lt_one, fun t _ _ => by simp [polyEval_C]⟩

theorem TimeAt.id (k : ℕ) : TimeAt (fun t => t) X k := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, 1, zero_lt_one, fun t ht _ => ?_⟩
    simp [polyEval_zero, coeff_X, abs_of_pos ht]
  | succ k =>
    exact ⟨0, le_rfl, 1, zero_lt_one, fun t _ _ => by simp [polyEval_X_succ]⟩

theorem TimeAt.add (hf : TimeAt f S k) (hg : TimeAt g T k) :
    TimeAt (fun t => f t + g t) (S+T) k := by
  obtain ⟨A, hA, a, ha, hu⟩ := hf
  obtain ⟨B, hB, b, hb, hv⟩ := hg
  refine ⟨A+B, add_nonneg hA hB, min a b, lt_min ha hb, fun t ht htd => ?_⟩
  rw [polyEval_add, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (hu t ht (le_min_iff.mp htd).1) (hv t ht (le_min_iff.mp htd).2))

theorem TimeAt.sub (hf : TimeAt f S k) (hg : TimeAt g T k) :
    TimeAt (fun t => f t - g t) (S-T) k := by
  obtain ⟨A, hA, a, ha, hu⟩ := hf
  obtain ⟨B, hB, b, hb, hv⟩ := hg
  refine ⟨A+B, add_nonneg hA hB, min a b, lt_min ha hb, fun t ht htd => ?_⟩
  rw [polyEval_sub, sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans
    (add_le_add (hu t ht (le_min_iff.mp htd).1) (hv t ht (le_min_iff.mp htd).2))

/-- A common radius works for all lower orders, independently of their constants. -/
private theorem TimeAt.lower (hf : TimeAt f S k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n : ℕ, n ≤ k → ∃ A : ℝ, 0 ≤ A ∧
      ∀ t : ℝ, 0 < t → t ≤ δ → |f t - polyEval S n t| ≤ A * t^(n+1) := by
  obtain ⟨A, hA, a, ha, he⟩ := hf
  let δ := min a 1
  have hδ : δ ≤ 1 := min_le_right _ _
  let P (n : ℕ) := ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    |f t - polyEval S n t| ≤ B * t^(n+1)
  have hP : P k := ⟨A, hA, fun t ht h => he t ht (le_min_iff.mp h).1⟩
  have hpred (n : ℕ) (hs : P (n+1)) : P n := by
    obtain ⟨B, hB, hv⟩ := hs
    refine ⟨B + |coeff ℝ (n+1) S|, add_nonneg hB (abs_nonneg _), fun t ht htd => ?_⟩
    refine (abs_sub_le _ (polyEval S (n+1) t) _).trans ?_
    rw [add_mul]
    refine add_le_add ((hv t ht htd).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le (htd.trans hδ) (Nat.le_succ _)) hB
    · rw [polyEval_succ, add_sub_cancel_left, abs_mul, abs_pow, abs_of_pos ht]
  refine ⟨δ, lt_min ha zero_lt_one, hδ, fun n hn => ?_⟩
  change P n
  clear he
  induction hn with
  | refl => exact hP
  | step i ih => exact ih (hpred _ hP)

theorem TimeAt.restrict (hf : TimeAt f S k) (hm : m ≤ k) : TimeAt f S m := by
  obtain ⟨δ, hd, _, he⟩ := hf.lower
  obtain ⟨A, hA, hb⟩ := he m hm
  exact ⟨A, hA, δ, hd, hb⟩

theorem TimeAt.bounded (hf : TimeAt f S k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → |f t| ≤ M := by
  obtain ⟨δ, hd, hd1, he⟩ := hf.lower
  obtain ⟨A, hA, hu⟩ := he 0 (Nat.zero_le _)
  refine ⟨A + |coeff ℝ 0 S|, add_nonneg hA (abs_nonneg _), δ, hd, fun t ht htd => ?_⟩
  have h := hu t ht htd
  rw [polyEval_zero, pow_one] at h
  have h' := h.trans (mul_le_of_le_one_right hA (htd.trans hd1))
  have hh := abs_sub_le (f t) (coeff ℝ 0 S) 0
  rw [sub_zero, sub_zero] at hh
  exact hh.trans (add_le_add h' le_rfl)

private theorem TimeAt.mulPoly (hf : TimeAt f S k) (T : PowerSeries ℝ) :
    TimeAt (fun t => f t * polyEval T k t) (S*T) k := by
  obtain ⟨δ, hd, _, he⟩ := hf.lower
  choose A hA hb using fun i : ℕ => he (k-i) (Nat.sub_le _ _)
  refine ⟨∑ i ∈ Finset.range (k+1), |coeff ℝ i T| * A i,
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hA i), δ, hd, fun t ht htd => ?_⟩
  rw [polyEval_mul]
  dsimp only
  conv_lhs => arg 1; arg 1; arg 2; unfold polyEval
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_comm (f t), ← mul_sub, abs_mul, abs_mul, abs_pow, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (hb i t ht htd)
    (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le i))).trans ?_
  have hx : t^(k+1) = t^i * t^(k-i+1) := by
    rw [← pow_add, show i + (k-i+1) = k+1 by omega]
  rw [hx]
  exact le_of_eq (by ring)

theorem TimeAt.mul (hf : TimeAt f S k) (hg : TimeAt g T k) :
    TimeAt (fun t => f t * g t) (S*T) k := by
  obtain ⟨B, hB, b, hb, hv⟩ := hg
  obtain ⟨M, hM, d, hd, hm⟩ := hf.bounded
  refine (hf.mulPoly T).of_error (mul_nonneg hM hB) (lt_min hd hb) (fun t ht htd => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul (hm t ht (le_min_iff.mp htd).1) (hv t ht (le_min_iff.mp htd).2)
    (abs_nonneg _) hM

theorem TimeAt.pow (hf : TimeAt f S k) (n : ℕ) :
    TimeAt (fun t => f t ^ n) (S^n) k := by
  induction n with
  | zero => simpa using TimeAt.const 1 k
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Ramanujan.Analytic
