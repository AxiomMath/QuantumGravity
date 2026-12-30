import QG.Scalar.Fields.Reconstruction.WaveSmoothCompact

/-! Constant coefficients and compact corrections in the bounded wave
multiplier system. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Fields

open ScalarModel

/-- The spatially and temporally constant real multiplier, with zero
derivatives at every positive order. -/
def WaveSmoothMultiplier.const (c : ℝ) : WaveSmoothMultiplier := by
  let z : WaveCoefficient := (memLp_top_const (μ := (volume : Measure Space3)) (c : ℂ)).toLp _
  have hz : ⇑z =ᵐ[volume] fun _ => (c : ℂ) :=
    (memLp_top_const (μ := (volume : Measure Space3)) (c : ℂ)).coeFn_toLp
  refine
    { point := fun w _ _ => if w = [] then c else 0
      lp := fun w _ => if w = [] then z else 0
      repr := ?_
      smooth := ?_
      spatialDerivative := ?_
      time := fun _ => continuous_const
      bound := ?_ }
  · intro w t
    cases w with
    | nil => exact hz
    | cons j w =>
      change (⇑(0 : WaveCoefficient)) =ᵐ[volume] (0 : Space3 → ℂ)
      exact Lp.coeFn_zero ℂ ∞ volume
  · exact fun _ _ => contDiff_const
  · intro w t j x
    simp [partialD]
  · intro w
    cases w with
    | nil =>
      refine ⟨‖z‖₊ + ‖c‖₊, fun t => ?_, fun t x => ?_⟩
      · simp
      · simp
    | cons j w => exact ⟨0, by simp, by simp⟩

@[simp] theorem WaveSmoothMultiplier.const_point (c : ℝ) (t : ℝ) (x : Space3) :
    (WaveSmoothMultiplier.const c).point [] t x = c := rfl

/-- The symmetric wave system with constant principal and lower reference
matrices and arbitrary jointly smooth compact corrections. -/
def WaveSmoothSystem.ofConstantCompact {ι : Type*}
    (A₀ : Axis → ι → ι → ℝ) (B₀ : ι → ι → ℝ)
    (A : Axis → ι → ι → Function4) (B : ι → ι → Function4)
    (hA : ∀ k i j, ContDiff ℝ ∞ (A k i j)) (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    (hAK : ∀ k i j, HasCompactSupport (A k i j)) (hBK : ∀ i j, HasCompactSupport (B i j))
    (hSymm : ∀ k p, (Matrix.of fun i j => A₀ k i j + A k i j p).IsSymm) : WaveSmoothSystem ι where
  principal := fun k i j => (WaveSmoothMultiplier.const (A₀ k i j)).add
    (WaveSmoothMultiplier.ofCompact _ (hA k i j) (hAK k i j))
  lower := fun i j => (WaveSmoothMultiplier.const (B₀ i j)).add
    (WaveSmoothMultiplier.ofCompact _ (hB i j) (hBK i j))
  symmetric := fun t k x => hSymm k (t,x)

end QG.Scalar.Fields
