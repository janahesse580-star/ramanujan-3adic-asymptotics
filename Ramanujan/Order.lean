import Mathlib.Algebra.CharP.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Exact order certificates relative to a residue homomorphism of characteristic three
and a characteristic-zero embedding. The uniqueness proof does not assume a
valuation or that the ambient ring is a discrete valuation ring.
-/

namespace Ramanujan

variable {R F K : Type*} [CommRing R] [Field F] [Field K]

/-- After multiplying by a denominator nonzero in the residue field,
    x is a power of three times a numerator nonzero in the residue field. -/
def ExactOrder (ρ : R →+* F) (ι : R →+* K) (x : K) (z : ℤ) : Prop :=
  ∃ u v : R, ρ u ≠ 0 ∧ ρ v ≠ 0 ∧ x * ι v = ι u * (3 : K)^z

variable [CharP F 3] [CharZero K]

private theorem exact_not_lt (ρ : R →+* F) (ι : R →+* K) (hi : Function.Injective ι)
    {x : K} {m n : ℤ} (hm : ExactOrder ρ ι x m) (hn : ExactOrder ρ ι x n) : ¬ m < n := by
  intro h
  obtain ⟨a,b,ha,_,e⟩ := hm
  obtain ⟨c,d,_,hd,g⟩ := hn
  let i := (n - m).toNat
  have ip : i ≠ 0 := by dsimp [i]; omega
  have eq : n = (i : ℤ) + m := by dsimp [i]; omega
  have nz : (3 : K) ≠ 0 := by norm_num
  have cross : a * d = c * b * (3 : R)^i := by
    apply hi
    simp only [map_mul, map_pow, map_ofNat]
    apply mul_right_cancel₀ (zpow_ne_zero m nz)
    calc
      ι a * ι d * (3:K)^m = ι a * (3:K)^m * ι d := by ring
      _ = x * ι b * ι d := by rw [e]
      _ = x * ι d * ι b := by ring
      _ = ι c * (3:K)^n * ι b := by rw [g]
      _ = ι c * ι b * (3:K)^i * (3:K)^m := by
        rw [eq, zpow_add₀ nz, zpow_natCast]
        ring
  have r := congrArg ρ cross
  have zero3 : (3:F) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero F 3
  simp only [map_mul, map_pow, map_ofNat, zero3, zero_pow ip, mul_zero] at r
  exact mul_ne_zero ha hd r

/-- A single number cannot carry two distinct exact order certificates. -/
theorem exact_unique (ρ : R →+* F) (ι : R →+* K) (hi : Function.Injective ι)
    {x : K} {m n : ℤ} (hm : ExactOrder ρ ι x m) (hn : ExactOrder ρ ι x n) : m = n :=
  le_antisymm (le_of_not_gt (exact_not_lt ρ ι hi hn hm))
    (le_of_not_gt (exact_not_lt ρ ι hi hm hn))

/-- A numerator with nonzero residue divided by k! has exact order -v₃(k!). -/
theorem order_div_factorial (ρ : R →+* F) (ι : R →+* K) (hi : Function.Injective ι)
    (u : R) (hu : ρ u ≠ 0) (k : ℕ) :
    ι u / (k.factorial : K) ≠ 0 ∧
    ExactOrder ρ ι (ι u / (k.factorial : K)) (-(padicValNat 3 k.factorial : ℤ)) := by
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have huK : ι u ≠ 0 := by
    intro h
    have hz : u = 0 := hi (h.trans (map_zero ι).symm)
    exact hu (by rw [hz, map_zero])
  refine ⟨div_ne_zero huK hk, ?_⟩
  let a := padicValNat 3 k.factorial
  let b := k.factorial / 3^a
  have ha : 3^a ∣ k.factorial := pow_padicValNat_dvd
  have hb : ¬ 3 ∣ b := by
    intro h
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply pow_succ_padicValNat_not_dvd (p := 3) (Nat.factorial_ne_zero k)
    rw [pow_succ]
    exact (Nat.dvd_div_iff_mul_dvd ha).mp h
  refine ⟨u, (b:R), hu, ?_, ?_⟩
  · rw [map_natCast]
    exact (CharP.cast_eq_zero_iff F 3 b).not.mpr hb
  · have hf : (3:K)^a * (b:K) = (k.factorial:K) := by
      have e : 3^a * b = k.factorial := Nat.mul_div_cancel' ha
      exact_mod_cast e
    have n3 : (3:K) ≠ 0 := by norm_num
    rw [map_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_mul_eq_mul_div,
        div_eq_div_iff hk (pow_ne_zero a n3)]
    change ι u * (b:K) * (3:K)^a = ι u * (k.factorial:K)
    rw [← hf]
    ring

end Ramanujan
