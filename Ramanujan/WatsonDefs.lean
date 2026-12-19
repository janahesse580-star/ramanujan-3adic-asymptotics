import Ramanujan.Original

namespace Ramanujan.Analytic
noncomputable def tri (n : ℕ) : ℕ := n*(n+1)/2
noncomputable def vTerm (q : ℝ) (n : ℕ) : ℝ := q^(tri n) / poch q n
noncomputable def eulerTerm (q : ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ)^k * q^(n*k) * vTerm q k
noncomputable def lattice (q : ℝ) (p : ℕ × ℕ) : ℝ :=
  vTerm q p.1 * eulerTerm q p.1 p.2
noncomputable def alternating (q : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal m, (poch q p.1)⁻¹ * ((-1 : ℝ)^p.2 * (poch q p.2)⁻¹)
end Ramanujan.Analytic
