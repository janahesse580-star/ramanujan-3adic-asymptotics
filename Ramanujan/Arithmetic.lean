import Ramanujan.QSum
import Ramanujan.Kernel
import Ramanujan.Embedding
import Ramanujan.Family
import Ramanujan.Interpolation
import Ramanujan.Seed
import Ramanujan.Flow
import Ramanujan.Order

/-!
# The formal logarithmic series attached to the Ramanujan recurrence

All objects here are constructed. No assumptions about a tail, finite
verification range, or an abstract residue or valuation map are made.
The identification with the asymptotic expansion of an analytic q-sum
is proved in the analytic modules and the root theorem.
-/

namespace Ramanujan
open PowerSeries Model
noncomputable section

/-- The normalized interpolated series in the coordinate X = Q - 1. -/
def H : PowerSeries Base := halfSeries (halfRoot h2) (intSeries a h5)

theorem H_data :
    constantCoeff Base H = 1 ∧ rho (coeff Base 1 H) = d ∧ rho (coeff Base 2 H) = d := by
  obtain ⟨w0,ws⟩ := halfRoot_spec h2
  obtain ⟨g0,gp,gc,gs⟩ := intSeries_spec a ha h5
  obtain ⟨t1,t2⟩ := seed rho d hd a hmap (intSeries a h5) g0 gp (gc 1) gs
  refine ⟨half_const _ w0 _ gc, ?_, ?_⟩
  · exact (half_low rho _ w0 ws _ 1 (by decide)).trans t1
  · exact (half_low rho _ w0 ws _ 2 (by decide)).trans t2

/-- Euler logarithmic derivative. No division by positive integers occurs here. -/
def U : PowerSeries Base := invOfUnit H 1 * eulerD H

theorem HU : H * U = eulerD H := by
  rw [U, ← mul_assoc, mul_invOfUnit _ _ (by simpa using H_data.1), one_mul]

/-- The numerator of the order k coefficient after clearing k!. -/
def cleared (k : ℕ) : Base :=
  (-2:Base) ^ k * constantCoeff Base (eulerD^[k-1] U)

theorem cleared_residue (k : ℕ) (hk : 2 ≤ k) :
    rho (cleared k) = if k % 2 = 0 then 1 else -d := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k-2, by omega⟩
  rw [cleared, Nat.add_mod_right]
  exact logJet rho d hd H U H_data.1 H_data.2.1 H_data.2.2 HU n

theorem cleared_nonzero (k : ℕ) (hk : 2 ≤ k) : rho (cleared k) ≠ 0 := by
  rw [cleared_residue k hk]
  have hdn : d ≠ 0 := by
    intro e
    have t := hd
    rw [e,zero_pow (by decide),eq_comm] at t
    exact neg_ne_zero.mpr one_ne_zero t
  split
  · exact one_ne_zero
  · exact neg_ne_zero.mpr hdn

/-- The input series in t under Q=exp(-2t). -/
def transported : PowerSeries ℝ := flow realEmb H

/-- The formal logarithm is specified by its constant term and differential equation. -/
def IsNormalizedLog (L : PowerSeries ℝ) : Prop :=
  constantCoeff ℝ L = 0 ∧
    transported * PowerSeries.derivative ℝ L = PowerSeries.derivative ℝ transported

def logSeries : PowerSeries ℝ :=
  mk fun k => if k = 0 then 0 else realEmb (cleared k) / (k.factorial : ℝ)

theorem coeff_logSeries (k : ℕ) (hk : 0 < k) :
    coeff ℝ k logSeries = realEmb (cleared k) / (k.factorial : ℝ) := by
  rw [logSeries, coeff_mk, if_neg (Nat.ne_of_gt hk)]

theorem logSeries_deriv :
    PowerSeries.derivative ℝ logSeries = C ℝ (-2) * flow realEmb U := by
  apply PowerSeries.ext
  intro n
  have hn : (n : ℝ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero n
  rw [coeff_derivative,coeff_logSeries _ (Nat.succ_pos _),coeff_C_mul,flow_coeff,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div_swap,
      div_mul_cancel₀ _ hn, cleared, pow_succ, Nat.succ_sub_one]
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  ring

theorem logSeries_spec : IsNormalizedLog logSeries := by
  constructor
  · rw [logSeries, constantCoeff_mk, if_pos rfl]
  · rw [logSeries_deriv, transported, flow_deriv, ← HU, flow_mul]
    ring

theorem log_unique {L : PowerSeries ℝ} (hL : IsNormalizedLog L) : L = logSeries := by
  have unit : IsUnit transported := by
    rw [isUnit_iff_constantCoeff,transported,flow_const,H_data.1,map_one]
    exact isUnit_one
  apply PowerSeries.derivative.ext
  · exact unit.mul_left_cancel (hL.2.trans logSeries_spec.2.symm)
  · exact hL.1.trans logSeries_spec.1.symm

theorem existsUnique_log : ∃! L, IsNormalizedLog L :=
  ⟨logSeries, logSeries_spec, fun _ h => log_unique h⟩

/-- Exact order at the inert prime above 3, plus nonvanishing, for every
    coefficient of the constructed formal logarithm of order at least 2. -/
theorem all_orders (k : ℕ) (hk : 2 ≤ k) :
    coeff ℝ k logSeries ≠ 0 ∧
    ∀ z : ℤ, ExactOrder rho realEmb (coeff ℝ k logSeries) z ↔
      z = -(padicValNat 3 k.factorial : ℤ) := by
  rw [coeff_logSeries k (by omega)]
  obtain ⟨hne,hord⟩ :=
    order_div_factorial rho realEmb realEmb_injective (cleared k) (cleared_nonzero k hk) k
  refine ⟨hne, fun _ => ⟨fun h => exact_unique rho realEmb realEmb_injective h hord, ?_⟩⟩
  intro hz
  rw [hz]
  exact hord

/-- Interface for any independent construction of the same normalized log series. -/
theorem any_log {L : PowerSeries ℝ} (h : IsNormalizedLog L) (k : ℕ) (hk : 2 ≤ k) :
    coeff ℝ k L ≠ 0 ∧
    ExactOrder rho realEmb (coeff ℝ k L) (-(padicValNat 3 k.factorial : ℤ)) := by
  rw [log_unique h]
  exact ⟨(all_orders k hk).1, ((all_orders k hk).2 _).mpr rfl⟩

/-- Exact order expressed by ordinary divisibility in the explicit coefficient ring.
    The real number x is only used as a carrier for the embedded quadratic field. -/
def HasThreeOrder (x : ℝ) (z : ℤ) : Prop :=
  ∃ u v : Base, ¬(3:Base) ∣ u ∧ ¬(3:Base) ∣ v ∧
    x * realEmb v = realEmb u * (3:ℝ)^z

theorem order_iff (x : ℝ) (z : ℤ) :
    HasThreeOrder x z ↔ ExactOrder rho realEmb x z := by
  simp only [HasThreeOrder, ExactOrder, ne_eq, rho_kernel]

/-- The normalized regular part of the original log, including its linear correction. -/
def regularLog : PowerSeries ℝ := logSeries - C ℝ (3 / 40) * X

theorem regular_coeff (k : ℕ) (hk : 2 ≤ k) :
    coeff ℝ k regularLog = coeff ℝ k logSeries := by
  rw [regularLog, map_sub, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero, sub_zero]

/-- Factorial clearing is an element of ℤ[√5,1/10] with specified reduction. -/
theorem factorial_clearing (k : ℕ) (hk : 2 ≤ k) :
    ∃ u : Base, (k.factorial : ℝ) * coeff ℝ k regularLog = realEmb u ∧
      rho u = (if k % 2 = 0 then 1 else -d) ∧ ¬(3:Base) ∣ u := by
  refine ⟨cleared k, ?_, cleared_residue k hk, (rho_kernel _).not.mp (cleared_nonzero k hk)⟩
  rw [regular_coeff _ hk, coeff_logSeries _ (by omega), mul_comm,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Main result with concrete objects only. No residue map in the statement. -/
theorem main (k : ℕ) (hk : 2 ≤ k) :
    coeff ℝ k regularLog ≠ 0 ∧
    ∀ z : ℤ, HasThreeOrder (coeff ℝ k regularLog) z ↔
      z = -(padicValNat 3 k.factorial : ℤ) := by
  rw [regular_coeff k hk]
  simp only [order_iff]
  exact all_orders k hk

end
end Ramanujan
