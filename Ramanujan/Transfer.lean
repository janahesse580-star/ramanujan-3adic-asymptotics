import Ramanujan.Taylor
import Ramanujan.Diagonal
import Ramanujan.Fifth
import Ramanujan.Family

/-!
# From a single integral shift to the full half-shift expansion

The number of sampled integral shifts grows with the desired order.
Uniqueness at all lower orders is proved before the diagonal is taken.
-/

namespace Ramanujan.Analytic
open PowerSeries

noncomputable def sampled (W : PowerSeries ℝ) (G : ℕ → PowerSeries ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, C ℝ (coeff ℝ i W) * Ramanujan.diff G i 0

theorem approx_diff {a : ℝ} {G : ℕ → PowerSeries ℝ}
    (h : ∀ j, Approximates (J a j) (G j)) (i j : ℕ) :
    Approximates (fun q => Ramanujan.diff (fun l => J a l q) i j) (Ramanujan.diff G i j) := by
  induction i generalizing j with
  | zero => exact h j
  | succ i ih => exact (ih (j+1)).sub (ih j)

theorem approx_interp {a : ℝ} {G : ℕ → PowerSeries ℝ}
    (h : ∀ j, Approximates (J a j) (G j)) (W : PowerSeries ℝ) (N : ℕ) :
    Approximates (interp W a N) (sampled W G N) := by
  induction N with
  | zero => simpa [sampled,interp,funext_iff] using Approximates.const 0
  | succ N ih =>
    have p := ih.add ((Approximates.const (coeff ℝ N W)).mul (approx_diff h N 0))
    unfold interp
    simpa only [sampled, interp, Finset.sum_range_succ] using p

theorem coeff_diff {R : Type*} [CommRing R] (G : ℕ → PowerSeries R) (k i j : ℕ) :
    coeff R k (Ramanujan.diff G i j) =
      Ramanujan.diff (fun n => coeff R k (G n)) i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [Ramanujan.diff, map_sub, ih, ih, Ramanujan.diff]

theorem sample_coeff (W : PowerSeries ℝ) (G : ℕ → PowerSeries ℝ) (k : ℕ) :
    coeff ℝ k (halfSeries W G) =
      coeff ℝ k (sampled W G (2 * max 2 k + 2)) := by
  simp only [halfSeries, coeff_mk, sampled, map_sum, coeff_C_mul, coeff_diff]

/-- The real ratio has the formal interpolated series as its unique expansion
as soon as the integer shifts have their specified expansions. -/
theorem transfer_half {a : ℝ} (ha : 1/2 ≤ a) (he : a+a^2=1)
    {W : PowerSeries ℝ} (hw : constantCoeff ℝ W = 1) (hs : W^2 = 1+X)
    {G : ℕ → PowerSeries ℝ} (h : ∀ j, Approximates (J a j) (G j)) :
    Approximates (Jhalf a) (halfSeries W G) := by
  apply diagonal (fun k => sampled W G (2*max 2 k+2)) (sample_coeff W G)
  intro k
  let m := max 2 k
  obtain ⟨K,hK,hr⟩ := interpolation_bound W hw hs m
  obtain ⟨L,hL,ht⟩ := approx_interp h W (2*m+2) k
  refine ⟨K+L, add_nonneg hK hL, ?_⟩
  intro q hq hq1
  have hp : 0 < q := by linarith
  have hl := sub_nonneg.mpr (show q^2 ≤ 1 from pow_le_one₀ hp.le hq1.le)
  have hu := sub_le_self (1:ℝ) (sq_nonneg q)
  have hm : k+1 ≤ m+1 := Nat.succ_le_succ (le_max_right _ _)
  rw [add_mul]
  apply (abs_sub_le _ (interp W a (2*m+2) q) _).trans
  exact add_le_add ((hr a q ha he hp hq1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl hu hm) hK)) (ht q hq hq1)

theorem diff_map {R : Type*} [CommRing R] (ι : R →+* ℝ) (f : ℕ → R) (i j : ℕ) :
    ι (Ramanujan.diff f i j) = Ramanujan.diff (fun n => ι (f n)) i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [Ramanujan.diff, map_sub, ih, ih, Ramanujan.diff]

theorem halfSeries_map {R : Type*} [CommRing R] (ι : R →+* ℝ)
    (W : PowerSeries R) (G : ℕ → PowerSeries R) :
    PowerSeries.map ι (halfSeries W G) =
      halfSeries (PowerSeries.map ι W) (fun j => PowerSeries.map ι (G j)) := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_map, halfSeries, coeff_mk, map_sum, map_mul, diff_map]

end Ramanujan.Analytic
