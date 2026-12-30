import QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrumPrice
import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets

/-! Angular spectra of the actual auxiliary coefficients. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Every decaying auxiliary coefficient has its angular spectrum with
a common gradient price at each fixed commutation order. -/
theorem radial_auxiliary_spectrum_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ q : AuxiliarySlot, ∃ d : Space3 → ℂ,
      Measurable d ∧ Integrable d ∧ Integrable (fun k => ‖k‖ * ‖d k‖) ∧
      auxiliarySlot (A.a t) q = inverseReal d ∧
      let p := fun k => (1 + ‖k‖^2) * ((1 + ‖k‖)^m * (‖k‖ * ‖d k‖))
      MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C := by
  obtain ⟨B, hB, hAux⟩ :=
    continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK (m+3)
  let C : ℝ := (Fintype.card Axis : ℝ) *
    (2^(m+2) * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^(m+2)))) * B
  refine ⟨C, by dsimp only [C]; positivity, fun t ht q => ?_⟩
  let f := auxiliarySlot (A.a t) q
  have hStat := (A.lift t).2.2.2.2.2.1
  obtain ⟨hf, hEnd, _⟩ := hStat.regular f (auxiliarySlot_mem (A.a t) q)
  have hJets (i : Axis) (a : List Axis) (ha : a.length ≤ m+2) :
      let p := spatialDerivative (partialD f i) a
      MemLp p 2 volume ∧ lpNorm p 2 volume ≤ B := by
    have hs := (hAux t ht q (a ++ [i])
      (by simp only [List.length_append, List.length_singleton]; omega)).2.2 (by simp)
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using hs.1
  have H (i : Axis) : SpatialLpJets 2 (m+2) (partialD f i) :=
    ⟨fun n => partialD_smooth (hf (n+1)) i, fun a ha => (hJets i a ha).1⟩
  obtain ⟨d, hd, hd₁, hMoment, hEq, hD⟩ :=
    radial_homogeneous_spectrum (hf 2) hEnd (fun i => (H i).lower (by omega))
  exact ⟨d, hd, hd₁, hMoment, hEq, radial_homogeneous_spectrum_price hd H
    (fun i a ha => (hJets i a ha).2) hD⟩

/-- The conformal coefficient minus its constant end. -/
theorem radial_conformal_spectrum_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      Integrable (fun k => ‖k‖ * ‖d k‖) ∧ (A.a t).1.1 = inverseReal d ∧
      let p := fun k => (1 + ‖k‖^2) * ((1 + ‖k‖)^m * (‖k‖ * ‖d k‖))
      MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C := by
  obtain ⟨C, hC, h⟩ := radial_auxiliary_spectrum_on_compact A hK m
  exact ⟨C, hC, fun t ht => h t ht (false, none)⟩

end QG.Scalar.Geometry.Dirichlet
