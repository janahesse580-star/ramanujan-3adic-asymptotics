import Ramanujan.QSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# All-order expansions on the left of q = 1

We evaluate a finite truncation at x = q² − 1.  The constants bounding
the remainders are uniform on [1/2,1), and may depend on the order.
-/

namespace Ramanujan.Analytic

open PowerSeries

/-- Evaluate all terms through order k at the real number x. -/
noncomputable def polyEval (S : PowerSeries ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), coeff ℝ i S * x^i

/-- Approximation at one order, with an explicit uniform bound. -/
def ApproxAt (f : ℝ → ℝ) (S : PowerSeries ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1/2 ≤ q → q < 1 →
    |f q - polyEval S k (q^2-1)| ≤ C * (1-q^2)^(k+1)

/-- The function has the specified expansion to every finite order. -/
def Approximates (f : ℝ → ℝ) (S : PowerSeries ℝ) : Prop :=
  ∀ k : ℕ, ApproxAt f S k


variable {f g : ℝ → ℝ} {S T : PowerSeries ℝ}

theorem polyEval_zero (S : PowerSeries ℝ) (x : ℝ) :
    polyEval S 0 x = coeff ℝ 0 S := by
  simp [polyEval]

theorem polyEval_succ (S : PowerSeries ℝ) (k : ℕ) (x : ℝ) :
    polyEval S (k+1) x = polyEval S k x + coeff ℝ (k+1) S * x^(k+1) :=
  Finset.sum_range_succ _ _

theorem polyEval_add (S T : PowerSeries ℝ) (k : ℕ) (x : ℝ) :
    polyEval (S+T) k x = polyEval S k x + polyEval T k x := by
  simp only [polyEval, map_add, add_mul, Finset.sum_add_distrib]

theorem polyEval_sub (S T : PowerSeries ℝ) (k : ℕ) (x : ℝ) :
    polyEval (S-T) k x = polyEval S k x - polyEval T k x := by
  simp only [polyEval, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem polyEval_C (c : ℝ) (k : ℕ) (x : ℝ) :
    polyEval (C ℝ c) k x = c := by
  simp [polyEval, coeff_C, ite_mul]

theorem polyEval_X_succ (k : ℕ) (x : ℝ) :
    polyEval X (k+1) x = x := by
  simp [polyEval, coeff_X, ite_mul]

theorem Approximates.const (c : ℝ) : Approximates (fun _ => c) (C ℝ c) := by
  intro k
  exact ⟨0, le_rfl, fun q _ _ => by simp [polyEval_C]⟩

theorem Approximates.add (hf : Approximates f S) (hg : Approximates g T) :
    Approximates (fun q => f q + g q) (S+T) := by
  intro k
  obtain ⟨A, hA, hu⟩ := hf k
  obtain ⟨B, hB, hv⟩ := hg k
  refine ⟨A+B, add_nonneg hA hB, fun q hq hq1 => ?_⟩
  rw [polyEval_add, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu q hq hq1) (hv q hq hq1))

theorem Approximates.sub (hf : Approximates f S) (hg : Approximates g T) :
    Approximates (fun q => f q - g q) (S-T) := by
  intro k
  obtain ⟨A, hA, hu⟩ := hf k
  obtain ⟨B, hB, hv⟩ := hg k
  refine ⟨A+B, add_nonneg hA hB, fun q hq hq1 => ?_⟩
  rw [polyEval_sub, sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu q hq hq1) (hv q hq hq1))

private theorem square_le {q : ℝ} (hq : 1/2 ≤ q) (hq1 : q < 1) : q^2 ≤ 1 :=
  pow_le_one₀ (by linarith) hq1.le

theorem Approximates.shift : Approximates (fun q => q^2-1) X := by
  intro k
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun q hq hq1 => ?_⟩
    simp only [polyEval_zero, coeff_X, zero_ne_one, if_false, sub_zero, abs_sub_comm _ (1 : ℝ), Nat.zero_add,
      abs_of_nonneg (sub_nonneg.mpr (square_le hq hq1)), pow_one, one_mul, le_refl]
  | succ k => exact ⟨0, le_rfl, fun q _ _ => by simp [polyEval_X_succ]⟩

theorem Approximates.q_sq : Approximates (fun q => q^2) (1+X) := by
  simpa using (Approximates.const 1).add Approximates.shift

theorem Approximates.bounded (hf : Approximates f S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1/2 ≤ q → q < 1 → |f q| ≤ C := by
  obtain ⟨A, hA, hu⟩ := hf 0
  refine ⟨A + |coeff ℝ 0 S|, add_nonneg hA (abs_nonneg _), fun q hq hq1 => ?_⟩
  have h := hu q hq hq1
  rw [polyEval_zero, pow_one] at h
  have h' := h.trans (mul_le_of_le_one_right hA (sub_le_self _ (sq_nonneg _)))
  have hh := abs_sub_le (f q) (coeff ℝ 0 S) 0
  rw [sub_zero, sub_zero] at hh
  exact hh.trans (add_le_add h' le_rfl)


/-- Write the truncated product as a triangular sum:
the coefficient of degree i of T only uses terms through k-i of S. -/
theorem polyEval_mul (S T : PowerSeries ℝ) (k : ℕ) (x : ℝ) :
    polyEval (S*T) k x =
      ∑ i ∈ Finset.range (k+1), coeff ℝ i T * x^i * polyEval S (k-i) x := by
  induction k with
  | zero =>
    simp [polyEval_zero, coeff_zero_eq_constantCoeff, mul_comm]
  | succ k ih =>
    rw [polyEval_succ, ih, mul_comm S T, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff ℝ i T * coeff ℝ j S), Finset.sum_mul,
      Finset.sum_range_succ _ (k+1), Finset.sum_range_succ _ (k+1),
      ← add_assoc, ← Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj : k+1-i = k-i+1 := by omega
      have hx : x^(k+1) = x^i * x^(k-i+1) := by
        rw [← pow_add, show i + (k-i+1) = k+1 by omega]
      rw [hj, polyEval_succ, hx]
      ring
    · simp only [Nat.sub_self, polyEval_zero]
      ring

private theorem mulPoly (hf : Approximates f S) (T : PowerSeries ℝ) (k : ℕ) :
    ApproxAt (fun q => f q * polyEval T k (q^2-1)) (S*T) k := by
  unfold Approximates ApproxAt at hf
  choose A hA he using hf
  refine ⟨∑ i ∈ Finset.range (k+1), |coeff ℝ i T| * A (k-i),
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hA (k-i)), fun q hq hq1 => ?_⟩
  rw [polyEval_mul]
  dsimp only
  conv_lhs => arg 1; arg 1; arg 2; unfold polyEval
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb := he (k-i) q hq hq1
  have hu := sub_nonneg.mpr (square_le hq hq1)
  rw [mul_comm (f q), ← mul_sub, abs_mul, abs_mul, abs_pow,
    abs_sub_comm (q^2) 1, abs_of_nonneg hu]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (pow_nonneg hu i))).trans
  have hx : (1-q^2)^(k+1) = (1-q^2)^i * (1-q^2)^(k-i+1) := by
    rw [← pow_add, show i + (k-i+1) = k+1 by omega]
  rw [hx]
  exact le_of_eq (by ring)

theorem Approximates.mul (hf : Approximates f S) (hg : Approximates g T) :
    Approximates (fun q => f q * g q) (S*T) := by
  intro k
  obtain ⟨A, hA, hj⟩ := mulPoly hf T k
  obtain ⟨B, hB, hk⟩ := hg k
  obtain ⟨M, hM, hm⟩ := hf.bounded
  refine ⟨M*B + A, add_nonneg (mul_nonneg hM hB) hA, fun q hq hq1 => ?_⟩
  refine (abs_sub_le _ (f q * polyEval T k (q^2-1)) _).trans ?_
  rw [add_mul, ← mul_sub, abs_mul, mul_assoc]
  exact add_le_add (mul_le_mul (hm q hq hq1) (hk q hq hq1) (abs_nonneg _) hM) (hj q hq hq1)

theorem Approximates.pow (hf : Approximates f S) (n : ℕ) :
    Approximates (fun q => f q ^ n) (S^n) := by
  induction n with
  | zero => simpa using Approximates.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Approximates.cancel (hfg : Approximates (fun q => f q * g q) (S*T))
    (hf : Approximates f S) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ q : ℝ, 1/2 ≤ q → q < 1 → δ ≤ |f q|) :
    Approximates g T := by
  intro k
  obtain ⟨A, hA, hj⟩ := hfg k
  obtain ⟨B, hB, hk⟩ := mulPoly hf T k
  refine ⟨(A+B)/δ, div_nonneg (add_nonneg hA hB) hδ.le, fun q hq hq1 => ?_⟩
  apply le_of_mul_le_mul_left _ hδ
  apply (mul_le_mul_of_nonneg_right (hl q hq hq1) (abs_nonneg _)).trans
  rw [← abs_mul, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hδ.ne', add_mul]
  refine (abs_sub_le _ (polyEval (S*T) k (q^2-1)) _).trans ?_
  exact add_le_add (hj q hq hq1) ((abs_sub_comm _ _).le.trans (hk q hq hq1))

end Ramanujan.Analytic
