import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

/-! Screened strong lifts of the original position multiplication with
independent input and output Fourier tapers. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private phaseVectorIso taperedPhase from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private pack phaseRealMul phaseRealMul_norm phaseRealMul_adjoint phaseRealMul_commute
  complexWeight_measurable complexWeight_bound pack_phaseRealMul pack_adjoint_phaseRealMul
  deweight_measurable deweight_bound deweightPhase deweightWave weakHilbert_eq_deweight
  deweightPhase_screen_commute strongFourierRep_deweight deweightWave_strongFourierRep
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev E := ↥freeSpace

private theorem pack_adjoint_norm (p : Wave) : ‖pack.adjoint p‖ ≤ ‖p‖ := by
  have h : ‖pack‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    change ‖phaseVectorIso z‖ ≤ 1 * ‖z‖
    rw [LinearIsometry.norm_map, one_mul]
  exact (pack.adjoint.le_opNorm p).trans
    ((mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map pack).trans_le h)
      (norm_nonneg _)).trans_eq (one_mul _))

private theorem taperedPosition_adjoint {θ : Space3 → ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) (p : Wave) :
    (trialEinsteinTaperedPosition hθ hθ₁).adjoint p =
      phaseRealMul hθ hθ₁ (pack.adjoint ((rotorSpatialInverse V).symm p)) := by
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, ← phaseRealMul_adjoint hθ hθ₁,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have h : ⟪(rotorSpatialInverse V).symm p, pack (phaseRealMul hθ hθ₁ z)⟫_ℝ =
      ⟪p, rotorSpatialInverse V (pack (phaseRealMul hθ hθ₁ z))⟫_ℝ := by
    calc
      _ = ⟪rotorSpatialInverse V ((rotorSpatialInverse V).symm p),
          rotorSpatialInverse V (pack (phaseRealMul hθ hθ₁ z))⟫_ℝ := by
        let T : Wave →ₗᵢ[ℝ] Wave :=
          { toLinearMap := ((rotorSpatialInverse V).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
            norm_map' := (rotorSpatialInverse V).norm_map }
        exact (T.inner_map_map ((rotorSpatialInverse V).symm p) (pack (phaseRealMul hθ hθ₁ z))).symm
      _ = _ := by rw [LinearIsometryEquiv.apply_symm_apply]
  rw [h]
  rfl

/-- The input-tapered Fourier wave, multiplied in Cartesian position by
a real bounded multiplier with two bounded derivatives, has a strong
screened pullback through the output taper. The estimate is uniform
over both tapers with absolute value at most one. -/
theorem trialEinsteinScreenedPositionMultiply {f θ θ' : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1) (x : E) :
    ∃ y : E, weakHilbert y = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply f
          (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x)))) ∧
      ‖phaseEquiv.symm y.val‖ ≤ 13 * B * ‖phaseEquiv.symm x.val‖ := by
  let u := phaseEquiv.symm x.val
  let p := pack (phaseRealMul hθ hθ₁ u)
  let U := rotorSpatialInverse V
  let q := U.symm (trialEinsteinCenterMultiply f (U (deweightWave p)))
  have hp := (Lp.memLp p).ae_eq (strongFourierRep_deweight p).symm
  have hpEq : hp.toLp _ = p := Lp.ext (hp.coeFn_toLp.trans (strongFourierRep_deweight p))
  obtain ⟨hq, hbound⟩ := trialEinsteinStrongPositionMultiply hf (deweightWave p) hp
  change MemLp (trialEinsteinStrongFourierRep q) 2 volume at hq
  change ‖hq.toLp _‖ ≤ 13 * B * ‖hp.toLp _‖ at hbound
  rw [hpEq] at hbound
  let s := phaseRealMul hθ' hθ'₁ (pack.adjoint (hq.toLp _))
  let y : E := ⟨phaseEquiv (hilbertFreeSpace.starProjection s),
    hilbertFreeSpace.starProjection_apply_mem s⟩
  refine ⟨y, ?_, ?_⟩
  · have hIn : trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x) = U (deweightWave p) := by
      change U (pack (phaseRealMul hθ hθ₁ (weakHilbert x))) = _
      rw [weakHilbert_eq_deweight, phaseRealMul_commute, pack_phaseRealMul]
    rw [hIn, taperedPosition_adjoint, weakHilbert_eq_deweight]
    change deweightPhase (phaseEquiv.symm (phaseEquiv (hilbertFreeSpace.starProjection s))) =
      hilbertFreeSpace.starProjection (phaseRealMul hθ' hθ'₁ (pack.adjoint q))
    rw [ContinuousLinearEquiv.symm_apply_apply, deweightPhase_screen_commute]
    congr 1
    dsimp only [s]
    rw [phaseRealMul_commute, pack_adjoint_phaseRealMul, deweightWave_strongFourierRep q hq]
  · change ‖phaseEquiv.symm (phaseEquiv (hilbertFreeSpace.starProjection s))‖ ≤ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hs : ‖s‖ ≤ ‖hq.toLp _‖ :=
      ((phaseRealMul_norm hθ' hθ'₁ _).trans_eq (one_mul _)).trans (pack_adjoint_norm _)
    have hP : ‖p‖ ≤ ‖u‖ := by
      change ‖phaseVectorIso (phaseRealMul hθ hθ₁ u)‖ ≤ ‖u‖
      exact (LinearIsometry.norm_map _ _).trans_le
        ((phaseRealMul_norm hθ hθ₁ u).trans_eq (one_mul _))
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf.2.2 0).1
    exact (hilbertFreeSpace.norm_starProjection_apply_le s).trans
      (hs.trans (hbound.trans (mul_le_mul_of_nonneg_left hP (by positivity))))

/-- Specialization to the two copies of the physical input taper in the
strong wave pullback. -/
theorem trialEinsteinTaperedPosition_strongPullback {f θ : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) (x : E) :
    ∃ y : E, weakHilbert y = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ hθ₁).adjoint
        (trialEinsteinCenterMultiply f
          (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x)))) ∧
      ‖phaseEquiv.symm y.val‖ ≤ 13 * B * ‖phaseEquiv.symm x.val‖ :=
  trialEinsteinScreenedPositionMultiply hf hθ hθ₁ hθ hθ₁ x

end QG.Scalar.Scattering
