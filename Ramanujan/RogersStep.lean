import Ramanujan.RogersDefs

namespace Ramanujan.Analytic
open Filter Topology

variable {q : ℝ}

private theorem rr_next_shift (q : ℝ) (k n : ℕ) :
    rrW q (k+1) n = rrW q k n * (q^(2*n))^2 * (1 - q^(2*(k+1))*q^(2*n)) := by
  have h₁ : rrExp n + 4*(k+1)*n = rrExp n + 4*k*n + 2*n*2 := by ring
  have h₂ : (q^2)^(n+k+1) = q^(2*(k+1))*q^(2*n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [rrW, rrW, h₁, Nat.add_assoc n k 1 |>.symm, poch_succ, h₂, pow_add, pow_mul q (2*n)]
  ring

private theorem rr_next_index (hq : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    rrW q k (n+1) * (1 - q^2*q^(2*n)) =
      -rrW q k n * (q^(2*n))^5 * (q^(2*(k+1)))^2 * (1 - q^(2*(k+1))*q^(2*n)) := by
  have h₁ : rrExp (n+1) + 4*k*(n+1) = rrExp n + 4*k*n + 2*n*5 + 2*(k+1)*2 := by
    cases n with
    | zero => simp [rrExp]; ring
    | succ n => simp only [rrExp, Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have h₂ : (q^2)^(n+k+1) = q^(2*(k+1))*q^(2*n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have h₃ : (q^2)^(n+1) = q^2*q^(2*n) := by rw [pow_succ', pow_mul]
  have h₄ : (1 - q^2*q^(2*n)) ≠ 0 := by
    rw [← h₃]
    exact (sub_pos.mpr (pow_lt_one₀ (pow_nonneg hq.le _) (pow_lt_one₀ hq.le hq1 (by decide)) (by omega))).ne'
  rw [rrW, rrW, h₁, show n+1+k=n+k+1 by omega, poch_succ, poch_succ _ n, h₂, h₃,
    pow_add _ _ (2*(k+1)*2), pow_add _ _ (2*n*5), pow_mul q (2*n), pow_mul q (2*(k+1)),
    pow_succ (-1:ℝ), mul_assoc _ (_ / _) _, div_mul_eq_div_div, div_mul_cancel₀ _ h₄]
  ring

private noncomputable def rrG (Q u y : ℝ) :=
  1 + y + u*y^3 + Q*u^2*y^5 - Q*u^3*y^6

private noncomputable def rrCert (q : ℝ) (k n : ℕ) :=
  rrW q k n * (1 - q^(2*n)) * rrG (q^2) (q^(2*(k+1))) (q^(2*n))

private theorem rr_polynomial (w Q u y : ℝ) :
    w * (1 - y^6*u^3) -
    w * y^2 * (1-u*y) * (1 - y^6*(Q*u)^3) -
    u * (w * y^2 * (1-u*y) * y^2 * (1-Q*u*y) * (1 - y^6*(Q*(Q*u))^3)) =
      w * (1-y) * rrG Q u y - (-w * y^5 * u^2 * (1-u*y)) * rrG Q u (Q*y) := by
  unfold rrG
  ring

private theorem rr_telescope (hq : 0 < q) (hq1 : q < 1) (k n : ℕ) :
    rrTerm q k n - rrTerm q (k+1) n - q^(2*(k+1)) * rrTerm q (k+2) n =
      rrCert q k n - rrCert q k (n+1) := by
  have hpow (m : ℕ) : q^(2*(m+1)) = q^2 * q^(2*m) := by
    rw [Nat.mul_succ, Nat.add_comm, pow_add]
  unfold rrTerm rrCert
  rw [rr_next_shift q (k+1) n, rr_next_shift q k n, hpow (k+2), hpow (k+1),
    hpow n, rr_next_index hq hq1]
  exact rr_polynomial _ _ _ _

private theorem rr_cert_limit (hq : 0 < q) (hq1 : q < 1)
    (k : ℕ) (hw : Summable (rrW q k)) :
    Tendsto (rrCert q k) atTop (𝓝 0) := by
  have hy : Tendsto (fun n : ℕ => q^(2*n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp
      (tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id)
  have hg : Continuous (rrG (q^2) (q^(2*(k+1)))) := by
    unfold rrG
    fun_prop
  have hl := (hw.tendsto_atTop_zero.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hy)).mul
    (hg.continuousAt.tendsto.comp hy)
  simpa only [zero_mul, Function.comp_def, rrCert] using hl

theorem rr_step (hq : 0 < q) (hq1 : q < 1) (hs : ∀ k, Summable (rrTerm q k))
    (hw : ∀ k, Summable (rrW q k)) (k : ℕ) :
    rrSum q k = rrSum q (k+1) + q^(2*(k+1)) * rrSum q (k+2) := by
  have h := (((hs k).hasSum.sub (hs (k+1)).hasSum).sub
    ((hs (k+2)).hasSum.mul_left (q^(2*(k+1))))).tendsto_sum_nat
  have hl := (tendsto_const_nhds (x := rrCert q k 0)).sub
    (rr_cert_limit hq hq1 k (hw k))
  simp only [rr_telescope hq hq1, Finset.sum_range_sub'] at h
  have he := tendsto_nhds_unique h hl
  have hz : rrCert q k 0 = 0 := by simp [rrCert]
  rw [hz, sub_zero] at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

end Ramanujan.Analytic
