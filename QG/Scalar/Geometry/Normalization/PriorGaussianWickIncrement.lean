import QG.Scalar.Geometry.Normalization.PriorGaussianWickUniform
import QG.Boson.PhaseLimit

/-! Square-summed increments of the Wick action in the normal preparation. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

variable {p : Prior} {n : ℕ} {S : Tangent}

theorem state_bounded_sub_sq {H : Hilbert} {X : Type} [MeasurableSpace X]
    (ρ : State H) (B : ScalarModel.Spectral H X) {f g : X → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    (∑' j, ‖B.bounded f (ρ.vec j) - B.bounded g (ρ.vec j)‖ ^ 2) =
      ∫ x, ‖f x - g x‖ ^ 2 ∂QG.Witness.stateLaw ρ B := by
  have h := sqInt ((bbLp (QG.Witness.stateLaw ρ B) hf).sub
    (bbLp (QG.Witness.stateLaw ρ B) hg))
  change Integrable (fun x => ‖f x - g x‖ ^ 2) (Measure.sum fun j => B.law (ρ.vec j)) at h
  rw [QG.Witness.stateLaw, integral_sum_measure h]
  exact tsum_congr (fun j => bounded_sub_sq B hf hg (ρ.vec j))

theorem state_wave_increment {H : Hilbert} {X : Type} [MeasurableSpace X]
    (ρ : State H) (B : ScalarModel.Spectral H X) {f : X → ℝ} (hf : Measurable f)
    (h₂ : MemLp f 2 (QG.Witness.stateLaw ρ B)) (t : ℝ) :
    (∑' j, ‖B.bounded (wave t ∘ f) (ρ.vec j) - ρ.vec j‖ ^ 2) ≤
      t ^ 2 * ∫ x, f x ^ 2 ∂QG.Witness.stateLaw ρ B := by
  have hbb := bb_comp (waveBB t) hf
  have he (j : ℕ) : B.bounded 1 (ρ.vec j) = ρ.vec j := boundedOne B _
  rw [show (∑' j, ‖B.bounded (wave t ∘ f) (ρ.vec j) - ρ.vec j‖ ^ 2) =
      ∑' j, ‖B.bounded (wave t ∘ f) (ρ.vec j) - B.bounded 1 (ρ.vec j)‖ ^ 2 by simp only [he],
      state_bounded_sub_sq ρ B hbb bbOne, ← integral_const_mul]
  apply integral_mono (sqInt ((bbLp _ hbb).sub (bbLp _ bbOne))) (h₂.integrable_sq.const_mul _)
  intro x
  have h := wave_sub_bound t (f x) 0
  rw [show wave t 0 = 1 by simp [wave], sub_zero] at h
  simpa only [Function.comp_apply, Pi.sub_apply, Pi.one_apply, mul_pow, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem unitary_increment_sq_le {H : Hilbert} (U : Unitary H H) (v : H.E) :
    ‖U v - v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U v) v) 2
  rw [U.norm_map] at h
  convert h using 1
  ring

/-- The full phase has a square-summed increment on the actual prior,
with the same bound as the finite spectral cutoffs. -/
theorem white_prior_wickAction_increment {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (P : WickForm) (t : ℝ) :
    let C := whiteCovarianceBound D L
    (∑' j, ‖P.action F b t (ρ.vec j) - ρ.vec j‖ ^ 2) ≤
      t ^ 2 * (2 * C ^ 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) + C * ‖P.L‖ ^ 2 +
        (|P.r| + ‖P.B‖ * (C - 1)) ^ 2) := by
  intro C
  have hlim : Tendsto (fun k => ∑' j, ‖P.step F b t k (ρ.vec j) - ρ.vec j‖ ^ 2) atTop
      (𝓝 (∑' j, ‖P.action F b t (ρ.vec j) - ρ.vec j‖ ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (ρ.trace_one.summable.mul_left 4)
      (fun j => ((P.tendsto F b t (ρ.vec j)).sub_const _).norm.pow _) ?_
    exact Eventually.of_forall fun k j => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact unitary_increment_sq_le _ _
  apply le_of_tendsto hlim
  filter_upwards with k
  have hLp : MemLp (P.poly b k) 2 (QG.Witness.stateLaw ρ (F.joint b k)) := by
    rw [white_prior_law F D ρ hL b k hρ]
    exact gaussian_wickPoly_memLp _ (fun i j => P.matrix b i.val j.val) _ _
  have h := state_wave_increment ρ (F.joint b k) (P.measurable b k) hLp t
  exact h.trans
    (mul_le_mul_of_nonneg_left (white_prior_wickSquare_bound F D ρ hL b hρ P k) (sq_nonneg t))

end QG.Scalar.Geometry.PriorGaussian
