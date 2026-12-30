import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A smaller ball strictly inside a convergent power-series ball works
for uniform bounds on every fixed iterated derivative. -/

noncomputable section
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.Dirichlet

universe u

/-- Every iterated derivative is uniformly bounded on a fixed smaller
closed ball. Differentiating the power series preserves its outer radius. -/
theorem iteratedFDeriv_bound_of_powerSeries {𝕜 E F : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {R : ℝ≥0∞}
    {r : ℝ≥0} (hp : HasFPowerSeriesOnBall f p 0 R) (hr : (r : ℝ≥0∞) < R) (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : E, ‖x‖ ≤ (r : ℝ) → ‖iteratedFDeriv 𝕜 n f x‖ ≤ C := by
  induction n generalizing F with
  | zero =>
    let C := ∑' k : ℕ, ‖p k‖ * (r : ℝ) ^ k
    have hC : 0 ≤ C := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
    refine ⟨C + 1, by linarith, ?_⟩
    intro x hx
    have hx' : x ∈ Metric.eball (0 : E) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr hx).trans_lt hr
    have hs : HasSum (fun k : ℕ => p k fun _ => x) (f x) := by
      simpa only [zero_add] using hp.hasSum hx'
    have hsum := p.summable_norm_mul_pow (hr.trans_le hp.r_le)
    have hterm (k : ℕ) : ‖p k fun _ => x‖ ≤ ‖p k‖ * (r : ℝ) ^ k := calc
      _ ≤ ‖p k‖ * ∏ _ : Fin k, ‖x‖ := (p k).le_opNorm _
      _ = ‖p k‖ * ‖x‖ ^ k := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)
    have hnorm : Summable (fun k : ℕ => ‖p k fun _ => x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
    rw [norm_iteratedFDeriv_zero, ← hs.tsum_eq]
    exact ((norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_mono hsum hterm)).trans
      (le_add_of_nonneg_right zero_le_one)
  | succ n ih =>
    obtain ⟨C, hC, hbound⟩ := ih hp.fderiv
    refine ⟨C, hC, fun x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact hbound x hx

end QG.Scalar.Geometry.Dirichlet
