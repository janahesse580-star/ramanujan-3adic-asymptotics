import Ramanujan.Balance
import Ramanujan.Point

/-! Uniform bounds on the even central moments of the actual infinite averages. -/

namespace Ramanujan.Analytic
variable {a q : ℝ} {f g : ℕ → ℝ}

def HasAvg (q : ℝ) (f : ℕ → ℝ) : Prop :=
  Summable (fun n => qTerm 0 q n * f n)

theorem hasAvg_of_bound (hq : 0 < q) (hq1 : q < 1) (c : ℝ)
    (hf : ∀ n, |f n| ≤ c) : HasAvg q f := by
  apply Summable.of_norm_bounded _ ((qTerm_summable hq hq1 0).mul_right c)
  intro n
  have ht := (qTerm_pos hq hq1 0 n).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hf n) ht

theorem hasAvg_const (hq : 0 < q) (hq1 : q < 1) (c : ℝ) :
    HasAvg q (fun _ => c) :=
  (qTerm_summable hq hq1 0).mul_right c

theorem HasAvg.scale (hf : HasAvg q f) (c : ℝ) :
    HasAvg q (fun n => c * f n) := by
  unfold HasAvg at *
  exact (hf.mul_left c).congr (fun n => by ring)

theorem HasAvg.add (hf : HasAvg q f) (hg : HasAvg q g) :
    HasAvg q (fun n => f n + g n) := by
  unfold HasAvg at *
  exact (hf.add hg).congr (fun n => (mul_add _ _ _).symm)

theorem avg_const (hq : 0 < q) (hq1 : q < 1) (c : ℝ) :
    avg q (fun _ => c) = c := by
  have h := (B_pos hq hq1 0).ne'
  rw [avg, tsum_mul_right, ← B, mul_comm, mul_div_cancel_right₀ _ h]

theorem avg_scale (q c : ℝ) (f : ℕ → ℝ) :
    avg q (fun n => c * f n) = c * avg q f := by
  simp only [avg, mul_left_comm (qTerm 0 q _) c, tsum_mul_left, mul_div_assoc]

theorem avg_add (hf : HasAvg q f) (hg : HasAvg q g) :
    avg q (fun n => f n + g n) = avg q f + avg q g := by
  unfold HasAvg at hf hg
  simp only [avg, mul_add, hf.tsum_add hg, add_div]

theorem avg_sub (hf : HasAvg q f) (hg : HasAvg q g) :
    avg q (fun n => f n - g n) = avg q f - avg q g := by
  unfold HasAvg at hf hg
  simp only [avg, mul_sub, hf.tsum_sub hg, sub_div]

theorem avg_le (hq : 0 < q) (hq1 : q < 1) (hf : HasAvg q f) (hg : HasAvg q g)
    (hle : ∀ n, f n ≤ g n) : avg q f ≤ avg q g := by
  apply div_le_div_of_nonneg_right _ (B_pos hq hq1 0).le
  exact Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (hle n) (qTerm_pos hq hq1 0 n).le) hf hg

theorem avg_abs_le (hq : 0 < q) (hq1 : q < 1) (hg : HasAvg q g)
    (hle : ∀ n, |f n| ≤ g n) : |avg q f| ≤ avg q g := by
  have h (n : ℕ) : ‖qTerm 0 q n * f n‖ ≤ qTerm 0 q n * g n := by
    have ht := (qTerm_pos hq hq1 0 n).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hle n) ht
  have hs : Summable (fun n => ‖qTerm 0 q n * f n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hg
  rw [avg, abs_div, abs_of_pos (B_pos hq hq1 0), ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    ((norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum h hs hg)) (B_pos hq hq1 0).le

noncomputable def moment (a q : ℝ) (r : ℕ) : ℝ :=
  avg q (fun n => (1 - V a q n) ^ (2*r))

theorem central_bound {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) (m : ℕ) :
    |(1-x)^m| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem hasAvg_central (ha : 1/2 ≤ a) (hq : 0 < q) (hq1 : q < 1) (m : ℕ) :
    HasAvg q (fun n => (1 - V a q n)^m) :=
  hasAvg_of_bound hq hq1 1 fun n =>
    central_bound (V_bounds ha hq hq1 n).1 (V_bounds ha hq hq1 n).2 m

theorem moment_step (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : ℝ, 1/2 ≤ a → a+a^2=1 → 0 < q → q < 1 →
      moment a q (r+1) ≤ C * (1-q^2) * (moment a q r + (1-q^2)^(2*r)) := by
  obtain ⟨C,hC,hd⟩ := point_bound r
  refine ⟨C,hC,?_⟩
  intro a q ha he hq hq1
  have ha' : a^2 ≤ 1 := by linarith
  have hQ : q^2 ≤ 1 := pow_le_one₀ hq.le hq1.le
  let f := fun x : ℝ => (1-x)^(2*r+1)
  let L := fun n => (1-V a q n)*(1+a^2*V a q n)*f (V a q n)
  let R := fun n => a^2*(V a q n)^2*(q^2*f (q^2*V a q n) - f (V a q n))
  let P := fun n => (1-V a q n)^(2*r)
  let b := (1-q^2)^(2*r)
  let c := C*(1-q^2)
  have hL (n : ℕ) : L n = (1-V a q n)^(2*(r+1)) * (1+a^2*V a q n) := by
    dsimp [L,f]
    rw [show 2*(r+1) = 2*r+1+1 by omega, pow_succ _ (2*r+1)]
    ring
  have hLs : HasAvg q L := by
    apply hasAvg_of_bound hq hq1 3
    intro n
    obtain ⟨h0,h2⟩ := V_bounds ha hq hq1 n
    have hm := (mul_le_of_le_one_left h0 ha').trans h2
    have hv := mul_nonneg (sq_nonneg a) h0
    have hp : 0 ≤ 1+a^2*V a q n := by linarith
    rw [hL,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left hp (central_bound h0 h2 _)).trans (by linarith)
  have hR (n : ℕ) : |R n| ≤ c * (P n + b) := by
    obtain ⟨h0,h2⟩ := V_bounds ha hq hq1 n
    have hV : a^2 * (V a q n)^2 ≤ 1 := by
      rw [← mul_pow, V, mul_div_cancel₀ _ (show a ≠ 0 by linarith)]
      exact pow_le_one₀ (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1.le)
    dsimp only [R]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (V a q n)))]
    exact (mul_le_of_le_one_left (abs_nonneg _) hV).trans
      (hd _ _ (sq_nonneg q) hQ h0 h2)
  have hP : HasAvg q P := hasAvg_central ha hq hq1 _
  have hb := hasAvg_const hq hq1 b
  calc
    moment a q (r+1) ≤ avg q L := by
      apply avg_le hq hq1 (hasAvg_central ha hq hq1 _) hLs
      intro n
      rw [hL, mul_add _ (1 : ℝ), mul_one]
      exact le_add_of_nonneg_right (mul_nonneg ((even_two_mul _).pow_nonneg _)
        (mul_nonneg (sq_nonneg _) (V_bounds ha hq hq1 n).1))
    _ = avg q R := balance ha he hq hq1 f (fun _ h0 h2 => central_bound h0 h2 _)
    _ ≤ |avg q R| := le_abs_self _
    _ ≤ avg q (fun n => c * (P n + b)) := avg_abs_le hq hq1 ((hP.add hb).scale c) hR
    _ = _ := by rw [avg_scale, avg_add hP hb, avg_const hq hq1]; rfl

/-- A uniform all-orders estimate for the actual infinite averages. -/
theorem moment_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a q : ℝ, 1/2 ≤ a → a+a^2=1 → 0 < q → q < 1 →
      moment a q r ≤ C * (1-q^2)^r := by
  induction r with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro a q ha he hq hq1
    simp only [moment,mul_zero,pow_zero,avg_const hq hq1,mul_one,le_refl]
  | succ r ih =>
    obtain ⟨K,hK,hb⟩ := ih
    obtain ⟨C,hC,hs⟩ := moment_step r
    refine ⟨C * (K+1),by positivity,?_⟩
    intro a q ha he hq hq1
    have h0 := sub_nonneg.mpr (show q^2 ≤ 1 from pow_le_one₀ hq.le hq1.le)
    have h1 := sub_le_self (1:ℝ) (sq_nonneg q)
    refine (hs a q ha he hq hq1).trans ?_
    have ht := pow_le_pow_of_le_one h0 h1 (show r ≤ 2*r by omega)
    exact (mul_le_mul_of_nonneg_left (add_le_add (hb a q ha he hq hq1) ht)
      (mul_nonneg hC h0)).trans_eq (by ring)

end Ramanujan.Analytic
