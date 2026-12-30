import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLiftLadders

/-! The literal square-root weights for the capped physical probes. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap QG.Boson
open QG.ScalarModel (Amp Amplitude Space3)

namespace QG.Scalar.Laboratory

open private PhysicalMap scalarMultiplier scalarMultiplier_ae multiplies_mul
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedJointSymbol

private def sqrtJointCap (h D : ℝ) (k : Space3) : ℝ :=
  Real.sqrt (min D (1 + h * ‖k‖))

private theorem sqrtJointCap_measurable (h D : ℝ) : Measurable (sqrtJointCap h D) := by
  unfold sqrtJointCap
  fun_prop

private theorem sqrtJointCap_norm {h D : ℝ} (k : Space3) :
    ‖sqrtJointCap h D k‖ ≤ Real.sqrt D := by
  unfold sqrtJointCap
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_left _ _)

/-- The probe of the original amplitude with the literal square-root
one-particle cap. -/
def oneDateCappedLadderWeight (h D : ℝ) (f : Amp) : Amp :=
  weightAmp (sqrtJointCap h D) f

theorem oneDateCappedLadderWeight_valid {f : Amp} (hf : Amplitude f) (h D : ℝ) :
    Amplitude (oneDateCappedLadderWeight h D f) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine ((hf.1 i).const_mul (Real.sqrt D : ℂ)).mono ?_ ?_
    · exact (sqrtJointCap_measurable h D).complex_ofReal.aestronglyMeasurable.mul
        (hf.1 i).aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      change ‖(sqrtJointCap h D k : ℂ) * f k i‖ ≤ ‖(Real.sqrt D : ℂ) * f k i‖
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg D)]
      exact mul_le_mul_of_nonneg_right (sqrtJointCap_norm k) (norm_nonneg _)
  · filter_upwards [hf.2] with k hk using screen_smul (sqrtJointCap h D k : ℂ) hk

/-- The bounded one-particle square root of the actual cap. -/
def oneDateCappedLadderRoot (h D : ℝ) : RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  scalarMultiplier (sqrtJointCap_measurable h D) sqrtJointCap_norm

theorem oneDateCappedLadderWeight_ambient {f : Amp} (hf : Amplitude f) (h D : ℝ) :
    ampLp (oneDateCappedLadderWeight h D f) = oneDateCappedLadderRoot h D (ampLp f) := by
  apply frameRep_ext
  filter_upwards [frameRep_ampLp (oneDateCappedLadderWeight_valid hf h D), frameRep_ampLp hf,
    scalarMultiplier_ae (sqrtJointCap_measurable h D) sqrtJointCap_norm (ampLp f)] with k h₁ h₂ h₃
  ext i
  change frameRep (ampLp (oneDateCappedLadderWeight h D f)) k i =
    (oneDateCappedLadderRoot h D (ampLp f)) k i
  change ((oneDateCappedLadderRoot h D) (ampLp f)) k =
    (sqrtJointCap h D k : ℂ) • (ampLp f) k at h₃
  rw [h₁, h₃]
  change (sqrtJointCap h D k : ℂ) * f k i =
    (sqrtJointCap h D k : ℂ) * frameRep (ampLp f) k i
  rw [h₂]

theorem oneDateCappedLadderRoot_square {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) :
    let R := (oneDateCappedLadderRoot h D).restrictScalars ℝ
    R * R = oneDateJointEnergyCap hh hD := by
  intro R
  have hR (v : RealFrameAmbient) :
      ⇑(R v) =ᵐ[volume] fun k => (sqrtJointCap h D k : ℂ) • v k :=
    scalarMultiplier_ae (sqrtJointCap_measurable h D) sqrtJointCap_norm v
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [multiplies_mul (A := R) (B := R) hR hR v,
    oneDateJointEnergyCap_ae hh hD v] with k h₁ h₂
  rw [h₁, h₂]
  congr 2
  exact Real.mul_self_sqrt
    (le_min (zero_le_one.trans hD) (add_nonneg zero_le_one (mul_nonneg hh (norm_nonneg _))))

end QG.Scalar.Laboratory
