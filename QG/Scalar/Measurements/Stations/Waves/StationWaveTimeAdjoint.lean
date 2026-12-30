import QG.Scalar.Measurements.Stations.Waves.StationWaveProbes
import QG.Scalar.Measurements.Stations.Waves.StationWaveConj
import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The two time signs determine a real-linear operator on screened amplitudes. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (amplitudePoint amplitudeSpace)

set_option autoImplicit false

variable {b t a l : ℝ} {I : Band} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

local instance stationWaveTimeAdjointRadial : InnerProductSpace ℝ Radial := InnerProductSpace.complexToReal
local instance stationWaveTimeAdjointRealFrameAmbient : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

/-- The real adjoint of the two time signs recovers the full radial coefficient. -/
theorem StationWaveProbes.timeAdjoint {c : Constants} {K : StationWaveColumns}
    {P : StationWaveProbes I X b t a l u v g} {ha : a < l}
    (h : P.tests c Geometry.tangentId ha K) (i : ModeIndex × ℤ) :
    ∃ Z : amplitudeSpace →L[ℝ] Lp ℂ 2 (volume : Measure ℝ), ∀ w : Label,
      Z (amplitudePoint (amplitude_valid c.quantum w)) =
        stationWaveCoeff ha (P.path w) i := by
  let incl := (QG.Scalar.Laboratory.faceOneBodyBand (univ : Set Space3)).subtypeL
  let forward : Radial →L[ℝ] RealFrameAmbient := (incl.comp (K i)).restrictScalars ℝ
  let reflected : Radial →L[ℝ] RealFrameAmbient :=
    ((incl.comp (K (i.1,-i.2))).restrictScalars ℝ).comp stationWaveConj.toContinuousLinearMap
  let A : Radial →L[ℝ] RealFrameAmbient :=
    (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I)).comp (forward + reflected)
  refine ⟨A.adjoint.comp (amplitudeSpace.subtypeL.restrictScalars ℝ), fun w => ?_⟩
  apply ext_inner_right ℝ
  intro y
  refine (ContinuousLinearMap.adjoint_inner_left A y
    (amplitudePoint (amplitude_valid c.quantum w)).val).trans ?_
  change (⟪(stationWaveTest c Geometry.tangentId w).val,
    -Complex.I • ((K i y).val + (K (i.1,-i.2) (stationWaveConj y)).val)⟫_ℂ).re =
      (⟪stationWaveCoeff ha (P.path w) i, y⟫_ℂ).re
  simpa only [Submodule.coe_inner, inner_smul_right, inner_add_right, Complex.mul_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
    zero_mul, neg_one_mul, zero_sub, neg_neg] using h w i y

end QG.Scalar.Measurements.Stations
