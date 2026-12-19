import Ramanujan.Approx

/-!
# Uniqueness and diagonal extraction of asymptotic coefficients

Each order k may come from a different finite combination of moments.
The remainder estimate at that order fixes all coefficients through k.
-/
namespace Ramanujan.Analytic

open PowerSeries Filter Topology

variable {f : ℝ → ℝ} {S T : PowerSeries ℝ} {k m : ℕ}

private theorem diagonal_scale {q : ℝ} (h : 1/2 ≤ q) (h' : q < 1) :
    0 < 1-q^2 ∧ 1-q^2 ≤ 1 := by
  constructor
  · exact sub_pos.mpr (pow_lt_one₀ (by linarith : 0 ≤ q) h' (by decide))
  · exact sub_le_self _ (sq_nonneg _)

/-- Dropping the last coefficient costs at most its absolute value in the bound. -/
theorem ApproxAt.pred (ha : ApproxAt f S (k+1)) : ApproxAt f S k := by
  obtain ⟨C,hC,hh⟩ := ha
  refine ⟨C + |coeff ℝ (k+1) S|, by positivity, fun q h h' => ?_⟩
  obtain ⟨hu,hu'⟩ := diagonal_scale h h'
  apply le_trans (abs_sub_le _ (polyEval S (k+1) (q^2-1)) _)
  rw [add_mul]
  refine add_le_add ((hh q h h').trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu.le hu' (Nat.le_succ _)) hC
  · rw [polyEval_succ, add_sub_cancel_left, abs_mul, abs_pow, abs_sub_comm (q^2),
      abs_of_pos hu]

theorem ApproxAt.restrict (ha : ApproxAt f S k) (h : m ≤ k) : ApproxAt f S m := by
  induction h with
  | refl => exact ha
  | step _ ih => exact ih ha.pred

/-- Two expansions having the same lower coefficients must also agree at the
last coefficient. Only a limit of a real inequality is taken. -/
private theorem diagonal_last (hs : ApproxAt f S k) (ht : ApproxAt f T k)
    (he : ∀ x : ℝ, polyEval S k x - polyEval T k x =
        (coeff ℝ k S - coeff ℝ k T)*x^k) :
    coeff ℝ k S = coeff ℝ k T := by
  obtain ⟨C,_,hc⟩ := hs
  obtain ⟨D,_,hd⟩ := ht
  have lim : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun q : ℝ => (C+D)*(1-q^2)) (𝓝[<] 1) (𝓝 ((C+D)*(1-1^2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (lim.pow 2))
  norm_num at t
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num)] with q hq
  have hu := (diagonal_scale hq.1.le hq.2).1
  apply le_of_mul_le_mul_right _ (pow_pos hu k)
  have h := abs_sub_le (polyEval S k (q^2-1)) (f q) (polyEval T k (q^2-1))
  rw [he, abs_mul, abs_pow, abs_sub_comm (q^2), abs_of_pos hu,
      abs_sub_comm (polyEval S k (q^2-1))] at h
  refine (h.trans (add_le_add (hc q hq.1.le hq.2) (hd q hq.1.le hq.2))).trans ?_
  rw [← add_mul, pow_succ', mul_assoc]

theorem ApproxAt.agree (hs : ApproxAt f S k) (ht : ApproxAt f T k) :
    coeff ℝ k S = coeff ℝ k T ∧ ∀ x, polyEval S k x = polyEval T k x := by
  induction k with
  | zero =>
    have h := diagonal_last hs ht (by intro x; simp [polyEval])
    exact ⟨h, fun x => by simp [polyEval, h]⟩
  | succ k ih =>
    have hl := (ih hs.pred ht.pred).2
    have h := diagonal_last hs ht (by
      intro x
      rw [polyEval_succ, polyEval_succ, hl x, add_sub_add_left_eq_sub, sub_mul])
    exact ⟨h, fun x => by rw [polyEval_succ, polyEval_succ, hl x, h]⟩

theorem Approximates.unique (hs : Approximates f S) (ht : Approximates f T) :
    S = T := by
  apply PowerSeries.ext
  exact fun k => ((hs k).agree (ht k)).1

/-- For order k use only the kth coefficient of the kth approximant. -/
theorem diagonal (T : ℕ → PowerSeries ℝ)
    (hc : ∀ k, coeff ℝ k S = coeff ℝ k (T k))
    (ht : ∀ k : ℕ, ApproxAt f (T k) k) : Approximates f S := by
  intro k
  have pe (x : ℝ) : polyEval S k x = polyEval (T k) k x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [hc i, ((ht i).agree ((ht k).restrict hi')).1]
  obtain ⟨C,hC,hr⟩ := ht k
  refine ⟨C,hC,fun q h h' => ?_⟩
  rw [pe]
  exact hr q h h'

end Ramanujan.Analytic
