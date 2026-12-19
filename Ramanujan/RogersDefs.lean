import Ramanujan.Original

namespace Ramanujan.Analytic
noncomputable section

def rrExp (n : ℕ) := 4*n*n + n*(n-1)
def rrW (q : ℝ) (k n : ℕ) :=
  (-1:ℝ)^n * q^(rrExp n + 4*k*n) * (poch (q^2) (n+k) / poch (q^2) n)
def rrTerm (q : ℝ) (k n : ℕ) :=
  rrW q k n * (1 - (q^(2*n))^6 * (q^(2*(k+1)))^3)
def rrSum (q : ℝ) (k : ℕ) := ∑' n : ℕ, rrTerm q k n

end
end Ramanujan.Analytic
