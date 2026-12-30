import QG.Scalar.Geometry.Flow.CommutatorBound
import QG.Scalar.Geometry.Flow.EnergyGrowth

/-! Cubic growth at order six, uniform in the Fourier cutoff. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1500000

variable {c : Constants} {B : StationaryEnergy c}

/-- The order-six energy has a derivative everywhere on the projected
solution interval, with a cubic bound where the order-six norm is at most one. -/
theorem PhaseGradient.six_growth (G : PhaseGradient B) {r : ℝ} (hr : 0 < r)
    (h : G.TameRemainders r) :
    ∃ r₆ > 0, r₆ ≤ G.radius ∧ ∃ L > 0,
      ∀ {s T : ℝ} {N : ℕ} {y : Amp} {f : ℝ → Amp}, s ≤ r₆ →
        solves s (fun z => energyCutoff N (G.grad z)) y f T → ∀ t, |t| ≤ T →
          ∃ d, HasDerivAt (fun u => B.sobolevEnergy 6 (f u)) d t ∧
            (xNorm 6 (f t) ≤ 1 → |d| ≤ L * xNorm 6 (f t) ^ 3) := by
  obtain ⟨rE, hrE, hrEG, hE⟩ := G.sobolev_growth
  obtain ⟨C, hC, hCgrowth⟩ := hE 6
  obtain ⟨M, hM, hrem⟩ := h 6 le_rfl
  refine ⟨min r rE, lt_min hr hrE, (min_le_right _ _).trans hrEG,
    C * (1 + M), mul_pos hC (by linarith), ?_⟩
  intro s T N y f hs hf t ht
  have hsol := hf.2 t (abs_le.mp ht)
  have hy : inBall r (f t) := ⟨hsol.1.1, hsol.1.2.trans_le (hs.trans (min_le_left _ _))⟩
  have hyS := hsol.2.1
  let x := xNorm 6 (f t)
  let R := M * (max 1 (xNorm 5 (f t))) ^ 7 * xNorm 5 (f t) * x
  have hR : 0 ≤ R := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hM.le
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) (xNorm_nonneg _ _))
      (xNorm_nonneg _ _)
  obtain ⟨d, hd, hb⟩ := hCgrowth (hs.trans (min_le_right _ _)) hf t ht R hR
    (fun n hn a => hrem (f t) hy hyS n hn a N)
  refine ⟨d, hd, fun hx => hb.trans ?_⟩
  have h₃ : xNorm 3 (f t) ≤ x := (lower_X (by decide : 3 ≤ 6) (hyS 6)).2
  have h₅ : xNorm 5 (f t) ≤ x := (lower_X (by decide : 5 ≤ 6) (hyS 6)).2
  have h₅' : xNorm 5 (f t) ≤ 1 := h₅.trans hx
  have hR' : R ≤ M * x ^ 2 := by
    unfold R
    rw [max_eq_left h₅', one_pow, mul_one, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ hM.le) (xNorm_nonneg _ _)
  calc
    _ ≤ C * (x * x ^ 2 + (M * x ^ 2) * x) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hR' (xNorm_nonneg _ _))) hC.le
    _ = _ := by ring

end QG.Scalar.Geometry.Dirichlet
