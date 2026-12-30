import QG.Scalar.BlackHoles.Binding.Pressure.PressureSymmetricCounts
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFourierCounts

/-! The Fourier threshold on the retained symmetric hard-count sectors. -/

noncomputable section

open MeasureTheory
open scoped ComplexOrder ENNReal
open QG.ScalarModel QG.Recognition QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFourierThreshold QG.Scalar.Binding.PressureHardExterior
open QG.Scalar.Binding.PressureSymmetricCounts

namespace QG.Scalar.Binding.PressureSymmetricCounts

open QG.Scalar.Binding.PressureFourierCounts

set_option maxHeartbeats 600000 in
/-- Supply the Fourier two-count theorem with the canonical sharp-band
embeddings and the physical fixed-count laws. -/
theorem fourierThreshold_symmetricCounts {G : Hilbert} {s t : Set Space3}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμ : volume s < ∞) (hν : volume t < ∞)
    {χ : Space3 → ℝ} (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hMask : ∀ᵐ x ∂volume, x ∉ t → χ x = 1)
    (T : TensorModel ambientSpace) (T₀ : TensorModel (bandSpace s hs))
    (F : CountEmbeddings T G) (β : Op ambientSpace) (E : Op G)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1)
    (hJβ : projector (bandInclusion s hs) * β = projector (bandInclusion s hs))
    {l θ : ℝ} (hl : 0 ≤ l) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hD₈ :
      let X : Op ambientSpace := exteriorMask hχm hχ
      ∀ u, (E * star E) (F.eight u) =
        F.eight (onSymmetric T 8
          (NormedSpace.exp ((-2 * l) • tensorGenerator T (β * X * β) 8)) u))
    (hD₉ :
      let X : Op ambientSpace := exteriorMask hχm hχ
      ∀ u, (E * star E) (F.nine u) =
        F.nine (onSymmetric T 9
          (NormedSpace.exp ((-2 * l) • tensorGenerator T (β * X * β) 9)) u)) :
    let V : Iso (bandSpace s hs) ambientSpace := bandInclusion s hs
    let W := tensorBandEmbedding (T := T) T₀ V
    let F₀ := F.restrictBand T₀ V W (tensorBandEmbedding_pair (T := T) T₀ V)
    let M := (((2 * Real.pi) ^ 3)⁻¹ * (volume s).toReal) * (volume t).toReal / θ
    ∃ P_H : Op G, IsStarProjection P_H ∧ F₀.band * P_H = P_H ∧
      FiniteDimensional ℂ P_H.toLinearMap.range ∧
      (Module.finrank ℂ P_H.toLinearMap.range : ℝ) ≤ M ^ 8 + M ^ 9 ∧
      ‖(F₀.band - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(F₀.band - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  let V : Iso (bandSpace s hs) ambientSpace := bandInclusion s hs
  let W := tensorBandEmbedding (T := T) T₀ V
  let F₀ := F.restrictBand T₀ V W (tensorBandEmbedding_pair (T := T) T₀ V)
  let X : Op ambientSpace := exteriorMask hχm hχ
  let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • (β * X * β)))
  have hE : F₀.band * (E * star E) * F₀.band =
      sandwich F₀.readEight (tensorPower T₀ A 8) +
        sandwich F₀.readNine (tensorPower T₀ A 9) :=
    F.compress_exterior_square T₀ V W (tensorBandEmbedding_pair (T := T) T₀ V)
      (β * X * β) l E hD₈ hD₉
  exact fourierThreshold_twoCounts hs ht hμ hν hχm hχ hMask T₀ β hβ hβ₁ hJβ
    F₀.band E F₀.readEight F₀.readNine F₀.band_project rfl F₀.retained_sector hl hθ hθ₁ hE

end QG.Scalar.Binding.PressureSymmetricCounts
