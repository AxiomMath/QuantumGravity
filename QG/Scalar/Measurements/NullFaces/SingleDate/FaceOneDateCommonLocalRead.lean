import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationPhysical
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum

/-! One local Hilbert–Schmidt spectral projection for every count. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition Set
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingOccupationLocalization (exterior)
open QG.Scalar.Binding.PressureFillingTensorRead (positionHilbert positionInterior)
open QG.Scalar.Binding.PressureFillingPositionTensorModel (model vacuum vacuum_norm equivalence
  equivalence_eq_positionIsometry)
open QG.Scalar.Binding.PressureFillingLocalRank (halfThreshold_of_hilbertSchmidt)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained)
open QG.Scalar.Binding.PressureFillingClosedTensorRead (Band positionClosure workingBand closed_rejection_of_halfThreshold)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp momentumAmp screened)

/-- The chart at length (2\pi) reads the original Fourier variable without
dilation. Screened annular representatives then certify the exact band
of the one-particle outputs. -/
theorem oneDateWorkingBand_of_physicalAmp {K l u : ℝ} (hK : 0 < K)
    (v : positionHilbert.E)
    (hScreen : ∀ᵐ p ∂volume, Screen p (physicalAmp (2 * Real.pi) v p))
    (hBand : ∀ᵐ p ∂volume,
      ¬ (l * K / (2 * Real.pi) < ‖p‖ ∧ ‖p‖ < u * K / (2 * Real.pi)) →
        physicalAmp (2 * Real.pi) v p = 0) :
    v ∈ workingBand K l u := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hAmp : physicalAmp (2 * Real.pi) v = momentumAmp v := by
    funext p j
    simp [physicalAmp, dilate, hπ.ne']
  rw [hAmp] at hScreen hBand
  refine ⟨hScreen, ?_⟩
  filter_upwards [hBand] with p hp h
  apply hp
  rintro ⟨hl,hu⟩
  apply h
  have hRatio : 0 < (K / (2 * Real.pi)) := div_pos hK hπ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRatio.le), ← div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · exact ((le_div_iff₀ hRatio).2 (by simpa only [mul_div_assoc] using hl.le))
  · exact ((div_le_iff₀ hRatio).2 (by simpa only [mul_div_assoc] using hu.le))

/-- A single half-threshold projection controls every count using the
same sharp exterior defect. The stipulated range of the adjoint supplies
the physical band of the retained one-particle vectors. -/
theorem oneDate_common_halfThreshold (B C : Band) (r : ℝ) (A : Op positionHilbert) (hA : ‖A‖ ≤ 1)
    (hKeep : ∀ v ∈ B, positionInterior r (A v) = positionInterior r v)
    (hAdj : ∀ v, A.adjoint v ∈ C)
    {ι : Type} (basis : HilbertBasis ι ℂ positionHilbert.E) {V : ℝ}
    (hSum : Summable (fun i => ‖A (basis i)‖ ^ 2)) (hTrace : (∑' i, ‖A (basis i)‖ ^ 2) ≤ V) :
    ∃ (κ : Type) (e : HilbertBasis κ ℂ positionHilbert.E) (w : κ → ℝ) (keep : Finset κ),
      (∀ i, (A.adjoint.comp A) (e i) = (w i : ℂ) • e i) ∧
      (∀ i, i ∈ keep ↔ (1 / 2 : ℝ) ≤ w i) ∧
      (Module.finrank ℂ (retained e keep) : ℝ) ≤ 2 * V ∧
      (let P := (retained e keep).starProjection
       (∀ v, P v ∈ C) ∧ ∀ n : ℕ, ∀ v : positionClosure B n,
         ‖(v : _) - oneDatePositionPower P n v‖ ^ 2 ≤ 2 * ‖exterior r n v‖ ^ 2) := by
  obtain ⟨κ, e, w, keep, hEig, hThresh, hRank, hCut, L, _, hInv, _⟩ :=
    halfThreshold_of_hilbertSchmidt A hA basis hSum hTrace
  refine ⟨κ, e, w, keep, hEig, hThresh, hRank, ?_⟩
  let U := retained e keep
  let P := U.starProjection
  refine ⟨fun v => ?_, fun n v => ?_⟩
  · change P v ∈ C
    rw [show P v = (U.orthogonalProjectionOnto v : positionHilbert.E) from rfl, ← hInv]
    exact hAdj _
  · have h := closed_rejection_of_halfThreshold B model n vacuum vacuum_norm r A P
      isStarProjection_starProjection hCut hKeep v
    dsimp only at h
    rw [← equivalence_eq_positionIsometry B n v, ← (equivalence n).symm.norm_map,
      map_sub, LinearIsometryEquiv.symm_apply_apply] at h
    exact h


end QG.Scalar.Laboratory
