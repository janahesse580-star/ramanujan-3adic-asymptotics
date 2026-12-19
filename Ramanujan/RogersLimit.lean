import Ramanujan.RogersDefs

/-!
# Identifying the Rogers sum by its boundary value

For a positive second-order recursion, a strict comparison at infinity
propagates to every index. We use this twice with scalar multiples of B.
-/

namespace Ramanujan.Analytic
open Filter Topology

variable {q : ℝ}

private theorem rr_poch_ratio (hq : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    poch q (n+k) / poch q n ≤ 1 := by
  apply (div_le_one (poch_pos hq hq1 n)).mpr
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, poch_succ]
    exact (mul_le_of_le_one_right (poch_pos hq hq1 _).le
      (sub_le_self _ (pow_nonneg hq.le _))).trans ih

private theorem rr_weight_bound (hq : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    ‖rrW q k n‖ ≤ q^(rrExp n + 4*k*n) := by
  have hp := pow_pos hq 2
  have hu := pow_lt_one₀ hq.le hq1 (by decide : (2:ℕ) ≠ 0)
  rw [rrW, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg_one_pow,
    abs_of_nonneg (pow_nonneg hq.le _), one_mul,
    abs_of_pos (div_pos (poch_pos hp hu _) (poch_pos hp hu _))]
  exact mul_le_of_le_one_right (pow_nonneg hq.le _) (rr_poch_ratio hp hu n k)

private theorem rr_term_bound (hq : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    ‖rrTerm q k n‖ ≤ q^(rrExp n + 4*k*n) := by
  have hh : (q^(2*n))^6 * (q^(2*(k+1)))^3 ≤ 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_one₀ hq.le hq1.le
  rw [rrTerm, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hh)]
  apply le_trans _ (rr_weight_bound hq hq1 k n)
  exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _
    (mul_nonneg (pow_nonneg (pow_nonneg hq.le _) _) (pow_nonneg (pow_nonneg hq.le _) _)))

private theorem rr_index (k n : ℕ) : n ≤ rrExp n + 4*k*n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    unfold rrExp
    rw [Nat.mul_succ (4*(n+1)) n]
    omega

theorem rrW_summable (hq : 0 < q) (hq1 : q < 1) (k : ℕ) : Summable (rrW q k) := by
  apply Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1)
  intro n
  exact (rr_weight_bound hq hq1 k n).trans
    (pow_le_pow_of_le_one hq.le hq1.le (rr_index k n))

theorem rrTerm_summable (hq : 0 < q) (hq1 : q < 1) (k : ℕ) : Summable (rrTerm q k) := by
  apply Summable.of_norm_bounded _ (summable_geometric_of_lt_one hq.le hq1)
  intro n
  exact (rr_term_bound hq hq1 k n).trans
    (pow_le_pow_of_le_one hq.le hq1.le (rr_index k n))

private theorem rr_zero_tendsto (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k => rrTerm q k 0) atTop (𝓝 (etaProduct (q^2))) := by
  have ht : Tendsto (fun k : ℕ => q^(2*(k+1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp
      (tendsto_atTop_mono (fun n => show n ≤ 2*(n+1) by omega) tendsto_id)
  have hp := poch_tendsto (pow_pos hq 2) (pow_lt_one₀ hq.le hq1 (by decide : (2:ℕ) ≠ 0))
  have h : (fun k => rrTerm q k 0) =
      (fun k => poch (q^2) k * (1 - (q^(2*(k+1)))^3)) := by
    funext k
    simp [rrTerm, rrW, rrExp, show poch (q^2) 0 = 1 by simp [poch]]
  rw [h]
  simpa using hp.mul ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow 3))

private theorem rr_tendsto (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (rrSum q) atTop (𝓝 (etaProduct (q^2))) := by
  have htail : Tendsto (fun k => ∑' n, rrTerm q k (n+1)) atTop (𝓝 0) := by
    have hb (k : ℕ) :
        ‖∑' n, rrTerm q k (n+1)‖ ≤ q^k * ∑' n : ℕ, q^n := by
      refine tsum_of_norm_bounded
        ((summable_geometric_of_lt_one hq.le hq1).hasSum.mul_left (q^k)) fun n => ?_
      refine (rr_term_bound hq hq1 k (n+1)).trans ?_
      rw [← pow_add]
      apply pow_le_pow_of_le_one hq.le hq1.le
      have h := rr_index 0 (n+1)
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h
      rw [Nat.mul_succ (4*k) n]
      omega
    apply squeeze_zero_norm hb
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (∑' n : ℕ, q^n)
  have h := (rr_zero_tendsto hq hq1).add htail
  rw [add_zero] at h
  exact h.congr fun k => (rrTerm_summable hq hq1 k).tsum_eq_zero_add.symm

private theorem rr_B_tendsto (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k => B (2*k) q) atTop (𝓝 1) := by
  have hs := (summable_nat_add_iff 1).mpr (qTerm_summable hq hq1 0)
  have hb (k : ℕ) :
      ‖B (2*k) q - 1‖ ≤ q^k * ∑' n, qTerm 0 q (n+1) := by
    rw [B, (qTerm_summable hq hq1 (2*k)).tsum_eq_zero_add, qTerm_zero, add_sub_cancel_left]
    refine tsum_of_norm_bounded (hs.hasSum.mul_left (q^k)) fun n => ?_
    rw [Real.norm_of_nonneg (qTerm_pos hq hq1 _ _).le, qTerm, qTerm, ← mul_div_assoc,
      ← pow_add, Nat.mul_add (n+1), Nat.add_zero (2*(n+1)), Nat.succ_mul n (2*k)]
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1.le (by omega))
      (qDen_pos hq hq1 _).le
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (∑' n, qTerm 0 q (n+1))

private theorem rr_compare (hq : 0 < q) {f g : ℕ → ℝ} {a b : ℝ}
    (hf : ∀ k, f k = f (k+1) + q^(2*(k+1)) * f (k+2))
    (hg : ∀ k, g k = g (k+1) + q^(2*(k+1)) * g (k+2))
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto g atTop (𝓝 b))
    (hab : a < b) (k : ℕ) : f k ≤ g k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.eventually_lt hb hab)
  suffices h : ∀ m : ℕ, (∀ n ≥ m, f n ≤ g n) → f k ≤ g k from
    h N (fun n hn => (hN n hn).le)
  intro m
  induction m with
  | zero => exact fun h => h k (Nat.zero_le _)
  | succ m ih =>
    intro h
    apply ih
    intro n hn
    rcases hn.eq_or_lt with hmn|hmn
    · subst n
      rw [hf m, hg m]
      exact add_le_add (h _ le_rfl)
        (mul_le_mul_of_nonneg_left (h _ (by omega)) (pow_nonneg hq.le _))
    · exact h n hmn

/-- The same recursion and limiting value determine the entire Rogers sum. -/
theorem rr_limit_eq (hq : 0 < q) (hq1 : q < 1)
    (hr : ∀ k, rrSum q k = rrSum q (k+1) + q^(2*(k+1)) * rrSum q (k+2)) (k : ℕ) :
    etaProduct (q^2) * B (2*k) q = rrSum q k := by
  have hb (c : ℝ) (n : ℕ) : c * B (2*n) q =
      c * B (2*(n+1)) q + q^(2*(n+1)) * (c * B (2*(n+2)) q) := by
    rw [B_recurrence hq hq1 (2*n), show 2*(n+1) = 2*n+2 by ring,
      show 2*(n+2) = 2*n+4 by ring]
    ring
  have ht (c : ℝ) : Tendsto (fun n => c * B (2*n) q) atTop (𝓝 c) := by
    simpa only [mul_one] using (rr_B_tendsto hq hq1).const_mul c
  have hp := B_pos hq hq1 (2*k)
  apply (eq_div_iff hp.ne').mp
  apply le_antisymm
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    exact (le_div_iff₀ hp).mpr
      (rr_compare hq (hb c) hr (ht c) (rr_tendsto hq hq1) hc k)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    exact (div_le_iff₀ hp).mpr
      (rr_compare hq hr (hb c) (rr_tendsto hq hq1) (ht c) hc k)

end Ramanujan.Analytic
