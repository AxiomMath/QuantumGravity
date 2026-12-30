import QG.ScalarModel.BlackHoles.Barriers
import Mathlib.Analysis.SpecificLimits.Normed

/-! The four-term scaled majorant and the two certified Taylor remainders. -/

noncomputable section

namespace QG.Scalar.Barriers

def frobeniusScale (d : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℝ := ‖d n‖ * t ^ n

/-- The four coefficients known at the end of the degree-`N` truncation. -/
def frobeniusEdge (d : ℕ → ℂ) (h : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 4, frobeniusScale d h (N - i)

theorem frobeniusEdge_nonneg (d : ℕ → ℂ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    0 ≤ frobeniusEdge d h N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hh _)

theorem frobeniusScale_le_edge {d : ℕ → ℂ} {h : ℝ} (hh : 0 ≤ h) {N m : ℕ}
    (hm₁ : N - 3 ≤ m) (hm₂ : m ≤ N) :
    frobeniusScale d h m ≤ frobeniusEdge d h N := by
  have h := Finset.single_le_sum
    (f := fun i => frobeniusScale d h (N - i))
    (fun i (_ : i ∈ Finset.range 4) => mul_nonneg (norm_nonneg _) (pow_nonneg hh _))
    (Finset.mem_range.mpr (show N - m < 4 by omega))
  simpa only [show N - (N - m) = m by omega, frobeniusEdge] using h

/-- A scaled recurrence carrying bounds on its preceding four coefficients. -/
def FrobeniusTailStep (d : ℕ → ℂ) (t : ℝ) (N : ℕ) : Prop :=
  ∀ m > N, ∀ C ≥ (0 : ℝ),
    (∀ i, m - 4 ≤ i → i < m → frobeniusScale d t i ≤ C) →
    frobeniusScale d t m ≤ C

theorem frobenius_scaled_bound {d : ℕ → ℂ} {h : ℝ} {N : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) {m : ℕ} (hm : N - 3 ≤ m) :
    frobeniusScale d (4 * h / 3) m ≤
      frobeniusEdge d h N / (3 / 4 : ℝ) ^ N := by
  let C := frobeniusEdge d h N / (3 / 4 : ℝ) ^ N
  have hB : 0 ≤ frobeniusEdge d h N := frobeniusEdge_nonneg d hh.le N
  have hC : 0 ≤ C := by positivity
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hle : m ≤ N
    · have hr : 4 * h / 3 = h / (3 / 4 : ℝ) := by ring
      rw [hr]
      calc
        _ = frobeniusScale d h m / (3 / 4 : ℝ) ^ m := by
          simp [frobeniusScale, div_pow, mul_div_assoc]
        _ ≤ frobeniusEdge d h N / (3 / 4 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (frobeniusScale_le_edge hh.le hm hle) (by positivity)
        _ ≤ C := div_le_div_of_nonneg_left hB (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
    · apply hstep m (by omega) C hC
      intro i hi₁ hi₂
      exact ih i hi₂ (by omega)

theorem frobenius_coefficient_remainder {d : ℕ → ℂ} {h : ℝ} {N m : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) (hm : N ≤ m) :
    ‖d m‖ * h ^ m ≤ frobeniusEdge d h N * (3 / 4 : ℝ) ^ (m - N) := by
  calc
    _ = frobeniusScale d (4 * h / 3) m * (3 / 4 : ℝ) ^ m := by
      rw [frobeniusScale, mul_assoc, ← mul_pow]
      ring
    _ ≤ (frobeniusEdge d h N / (3 / 4 : ℝ) ^ N) * (3 / 4 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (frobenius_scaled_bound hh hstep (by omega)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ N * (3 / 4 : ℝ) ^ (m - N) by
        rw [← pow_add, show N + (m - N) = m by omega]]
      field_simp

private theorem frobenius_tsum_geometric :
    (∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1)) = 3 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem frobenius_tsum_derivative (N : ℕ) :
    (∑' n : ℕ, ((N : ℝ) + 1 + n) * (3 / 4 : ℝ) ^ (n + 1)) = 3 * N + 12 := by
  let r : ℝ := 3 / 4
  have hr : ‖r‖ < 1 := by norm_num [r]
  have h₀ : Summable fun n : ℕ => ((N : ℝ) + 1) * r ^ n :=
    (summable_geometric_of_norm_lt_one hr).mul_left _
  have h₁ : Summable fun n : ℕ => (n : ℝ) * r ^ n :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  calc
    _ = ((∑' n : ℕ, ((N : ℝ) + 1) * r ^ n) + ∑' n : ℕ, (n : ℝ) * r ^ n) * r := by
      rw [← h₀.tsum_add h₁, ← tsum_mul_right]
      congr 1
      funext n
      simp only [r, pow_succ]
      ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr,
        tsum_coe_mul_geometric_of_norm_lt_one hr]
      norm_num [r]
      ring

/-- The remainder estimates hold throughout the closed complex step disk. -/
theorem frobenius_taylor_remainders {d : ℕ → ℂ} {h : ℝ} {N : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) {x : ℂ} (hx : ‖x‖ ≤ h) :
    let v := fun n : ℕ => d (N + 1 + n) * x ^ (N + 1 + n)
    let v' := fun n : ℕ => (↑(N + 1 + n) : ℂ) * d (N + 1 + n) * x ^ (N + n)
    Summable v ∧ Summable v' ∧
      ‖∑' n, v n‖ ≤ 3 * frobeniusEdge d h N ∧
      ‖∑' n, v' n‖ ≤ (3 * N + 12) * frobeniusEdge d h N / h := by
  let r : ℝ := 3 / 4
  let B := frobeniusEdge d h N
  let v := fun n : ℕ => d (N + 1 + n) * x ^ (N + 1 + n)
  let v' := fun n : ℕ => (↑(N + 1 + n) : ℂ) * d (N + 1 + n) * x ^ (N + n)
  change Summable v ∧ Summable v' ∧ ‖∑' n, v n‖ ≤ 3 * B ∧
    ‖∑' n, v' n‖ ≤ (3 * N + 12) * B / h
  have hr : ‖r‖ < 1 := by norm_num [r]
  have hs := summable_geometric_of_norm_lt_one hr
  have hm := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hu : Summable fun n : ℕ => B * r ^ (n + 1) := by
    simpa only [pow_succ, ← mul_assoc] using (hs.mul_left B).mul_right r
  have hu' : Summable fun n : ℕ => (B / h) * ((N : ℝ) + 1 + n) * r ^ (n + 1) := by
    convert (((hs.mul_left ((N : ℝ) + 1)).add hm).mul_right r).mul_left (B / h) using 1
    funext n
    simp only [pow_succ]
    ring
  have hv (n : ℕ) : ‖v n‖ ≤ B * r ^ (n + 1) := by
    simp only [v, norm_mul, norm_pow]
    calc
      _ ≤ ‖d (N + 1 + n)‖ * h ^ (N + 1 + n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [show N + 1 + n - N = n + 1 by omega, B, r] using
          frobenius_coefficient_remainder (m := N + 1 + n) hh hstep (by omega)
  have hv' (n : ℕ) : ‖v' n‖ ≤ (B / h) * ((N : ℝ) + 1 + n) * r ^ (n + 1) := by
    simp only [v', norm_mul, norm_pow, Complex.norm_natCast]
    push_cast
    calc
      _ ≤ (((N : ℝ) + 1 + n) * ‖d (N + 1 + n)‖) * h ^ (N + n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity)
      _ = (((N : ℝ) + 1 + n) / h) * (‖d (N + 1 + n)‖ * h ^ (N + 1 + n)) := by
        rw [show N + 1 + n = N + n + 1 by omega, pow_succ]
        field_simp
      _ ≤ _ := by
        have hterm := frobenius_coefficient_remainder (m := N + 1 + n) hh hstep (by omega)
        rw [show N + 1 + n - N = n + 1 by omega] at hterm
        calc
          _ ≤ (((N : ℝ) + 1 + n) / h) * (B * r ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
          _ = _ := by ring
  refine ⟨Summable.of_norm_bounded hu hv, Summable.of_norm_bounded hu' hv', ?_, ?_⟩
  · calc
      _ ≤ ∑' n, B * r ^ (n + 1) := tsum_of_norm_bounded hu.hasSum hv
      _ = _ := by rw [tsum_mul_left, frobenius_tsum_geometric]; ring
  · calc
      _ ≤ ∑' n : ℕ, (B / h) * ((N : ℝ) + 1 + n) * r ^ (n + 1) :=
        tsum_of_norm_bounded hu'.hasSum hv'
      _ = _ := by
        simp_rw [mul_assoc]
        rw [tsum_mul_left, frobenius_tsum_derivative]
        ring

end QG.Scalar.Barriers
