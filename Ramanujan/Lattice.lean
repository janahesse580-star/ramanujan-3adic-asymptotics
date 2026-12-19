import Ramanujan.WatsonDefs

/-!
# Absolute convergence and regrouping of Watson's double sum

The product of two copies of the positive summand of the original
series majorizes the lattice summand. Reindexing by the sum of the
two coordinates then gives finite alternating convolutions.
-/

namespace Ramanujan.Analytic
variable {q : ℝ}

private theorem lattice_v_le (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < vTerm q n ∧ vTerm q n ≤ fTerm q n := by
  have hp := poch_pos hq hq1 n
  have hu : poch q n ≤ 1 :=
    Finset.prod_le_one
      (fun i _ => sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le))
      (fun i _ => sub_le_self _ (pow_nonneg hq.le _))
  have hl : poch q n ^ 2 ≤ poch q n := by
    rw [sq]
    exact mul_le_of_le_one_right hp.le hu
  exact ⟨div_pos (pow_pos hq _) hp,
    div_le_div_of_nonneg_left (pow_nonneg hq.le _) (pow_pos hp _) hl⟩

/-- Absolute summability on the whole lattice before either regrouping. -/
theorem lattice_summable (hq : 0 < q) (hq1 : q < 1) : Summable (lattice q) := by
  have hs := fTerm_summable hq hq1
  have hp : 0 ≤ fTerm q := fun i => (fTerm_pos hq hq1 i).le
  apply Summable.of_norm_bounded _ (hs.mul_of_nonneg hs hp hp)
  rintro ⟨n,k⟩
  obtain ⟨hn,en⟩ := lattice_v_le hq hq1 n
  obtain ⟨hk,ek⟩ := lattice_v_le hq hq1 k
  change ‖vTerm q n * ((-1 : ℝ)^k * q^(n*k) * vTerm q k)‖ ≤ fTerm q n * fTerm q k
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn, abs_mul, abs_of_pos hk, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hq _)]
  exact mul_le_mul en
    ((mul_le_of_le_one_left hk.le (pow_le_one₀ hq.le hq1.le)).trans ek)
    (mul_pos (pow_pos hq _) hk).le (fTerm_pos hq hq1 n).le

private theorem lattice_tri_add (n k : ℕ) :
    tri (n+k) = tri n + tri k + n*k := by
  have ht (i : ℕ) : 2 * tri i = i*(i+1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [ht, mul_add 2, mul_add 2, ht, ht]
  ring

private theorem lattice_diag_sum (q : ℝ) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m, lattice q p = q^(tri m) * alternating q m := by
  rw [alternating, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, lattice, eulerTerm, vTerm, vTerm,
    lattice_tri_add, pow_add, pow_add, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The diagonal of total index m contributes the triangular power times
a finite alternating convolution. -/
theorem lattice_group (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun m => q^(tri m) * alternating q m) (∑' p, lattice q p) := by
  have hs := Finset.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (lattice_summable hq hq1).hasSum
  apply hs.sigma
  intro m
  change HasSum (fun p : Finset.antidiagonal m => lattice q p.val)
    (q^(tri m) * alternating q m)
  rw [← lattice_diag_sum, ← Finset.sum_finset_coe]
  exact hasSum_fintype _

end Ramanujan.Analytic
