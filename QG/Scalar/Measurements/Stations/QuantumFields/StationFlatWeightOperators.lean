import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenMomentumCut

/-! The flat core's weighted estimates as bounded operators on its one-body closure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory

open private faceOneBody_ae_amplitude from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false

/-- Taking a unit phase in the screened one-body carrier commutes with a
real weight and preserves the weighted amplitude norm. -/
theorem stationFlatWeight_unitPhase (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    {f : Amp} (hf : Amplitude f) (W : Space3 → ℝ)
    (hW : Amplitude (weightAmp W f)) :
    let v := ζ • faceOneBodyOfAmp f hf
    Amplitude (weightAmp W (frameRep v)) ∧
      normAmp (weightAmp W (frameRep v)) = normAmp (weightAmp W f) := by
  intro v
  have hv : frameRep v =ᵐ[volume] ζ • f :=
    (frameRep_smul ζ _).trans ((frameRep_ampLp hf).const_smul ζ)
  have he : weightAmp W (frameRep v) =ᵐ[volume] ζ • weightAmp W f := by
    filter_upwards [hv] with k hk
    change (W k : ℂ) • frameRep v k = ζ • ((W k : ℂ) • f k)
    rw [hk, Pi.smul_apply, smul_comm]
  have hWeighted := amplitude_smul ζ hW
  have hRep := faceOneBody_ae_amplitude hWeighted he.symm
  refine ⟨hRep, ?_⟩
  rw [← ampLp_norm hRep, ampLp_congr hRep hWeighted he, ampLp_smul _ hW, norm_smul,
    hζ, one_mul, ampLp_norm hW]

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance stationFlatWeightRealNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance stationFlatWeightSubmoduleInner (N : Submodule ℝ FaceOneBody) :
    InnerProductSpace ℝ N := Submodule.innerProductSpace N

@[reducible] local instance stationFlatWeightSubmoduleNormed (N : Submodule ℝ FaceOneBody) :
    NormedSpace ℝ N := (stationFlatWeightSubmoduleInner N).toNormedSpace

@[reducible] local instance stationFlatWeightOpNorm (N : Submodule ℝ FaceOneBody) :
    Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (stationFlatWeightSubmoduleNormed N) stationFlatWeightRealNormed (RingHom.id ℝ)

private theorem stationFlatWeight_extend (N : Submodule ℝ FaceOneBody)
    (s : Set FaceOneBody) (hDense : (N : Set FaceOneBody) ⊆ closure s)
    (hbar : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hCore : ∀ x ∈ s,
      Amplitude (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ∧
      normAmp (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ≤ K * ‖x‖) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ 1 + K ∧ ∀ v : N,
      frameRep (C v : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep (v : FaceOneBody)) := by
  apply faceGreen_continuousWeight_of_core N s hDense hbar (by linarith)
  intro x hx
  have hValid := faceOneBodyBand_valid x
  have hNorm : normAmp (frameRep x) = ‖x‖ := by
    change normAmp (frameRep x) = ‖(x : RealFrameAmbient)‖
    rw [← ampLp_norm hValid, ampLp_faceOneBodyBand_rep]
  simpa only [hNorm, add_mul, one_mul] using
    faceGreen_continuousWeight_of_inverse hValid (hCore x hx)

private theorem stationFlatWeight_project (N : Submodule ℝ FaceOneBody)
    (C : N →L[ℝ] FaceOneBody) (S : Set Space3) (hS : MeasurableSet S)
    (W : Space3 → ℝ) {A : ℝ} (hA : 0 ≤ A) (hC : ‖C‖ ≤ A)
    (hRep : ∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume]
      weightAmp W (frameRep (v : FaceOneBody))) :
    ∃ T : N →L[ℝ] FaceOneBody, ‖T‖ ≤ A ∧
      T = ((faceOneBodyMomentumSubspace S).starProjection.restrictScalars ℝ).comp C ∧
      ∀ v : N, frameRep (T v : FaceOneBody) =ᵐ[volume]
        S.indicator (weightAmp W (frameRep (v : FaceOneBody))) := by
  let Low := faceOneBodyMomentumSubspace S
  let T : N →L[ℝ] FaceOneBody := (Low.starProjection.restrictScalars ℝ).comp C
  refine ⟨T, ?_, rfl, ?_⟩
  · apply @ContinuousLinearMap.opNorm_le_bound ℝ ℝ N FaceOneBody _ _ _ _
      (stationFlatWeightSubmoduleNormed N) stationFlatWeightRealNormed (RingHom.id ℝ) T A hA
    intro v
    change ‖Low.starProjection (C v)‖ ≤ A * ‖v‖
    have hCv := @ContinuousLinearMap.le_opNorm ℝ ℝ N FaceOneBody _ _ _ _
      (stationFlatWeightSubmoduleNormed N) stationFlatWeightRealNormed (RingHom.id ℝ) _ C v
    exact (Low.norm_starProjection_apply_le (C v)).trans
      (hCv.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v)))
  · intro v
    filter_upwards [faceOneBodyMomentumProjection_rep hS (C v), hRep v] with k hp hk
    change frameRep (Low.starProjection (C v) : FaceOneBody) k = _
    rw [hp]
    by_cases hMem : k ∈ S
    · rw [indicator_of_mem hMem, indicator_of_mem hMem, hk]
    · rw [indicator_of_notMem hMem, indicator_of_notMem hMem]

/-- The inverse half-energy bound on a dense core extends to the real
subspace, including the identity term and every upper energy cut. -/
theorem stationFlatWeight_operators (N : Submodule ℝ FaceOneBody)
    (s : Set FaceOneBody) (hDense : (N : Set FaceOneBody) ⊆ closure s)
    (hbar : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hCore : ∀ x ∈ s,
      Amplitude (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ∧
      normAmp (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep x)) ≤ K * ‖x‖) :
    let W := fun k : Space3 => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ 1 + K ∧
      (∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume] weightAmp W (frameRep (v : FaceOneBody))) ∧
      ∀ R > 0, let S := {k : Space3 | hbar * ‖k‖ ≤ R}
        ∃ T : N →L[ℝ] FaceOneBody, ‖T‖ ≤ 1 + K ∧
          T = ((faceOneBodyMomentumSubspace S).starProjection.restrictScalars ℝ).comp C ∧
          ∀ v : N, frameRep (T v : FaceOneBody) =ᵐ[volume]
            S.indicator (weightAmp W (frameRep (v : FaceOneBody))) := by
  intro W
  obtain ⟨C, hC, hRep⟩ := stationFlatWeight_extend N s hDense hbar hK hCore
  refine ⟨C, hC, hRep, ?_⟩
  intro R _ S
  have hS : MeasurableSet {k : Space3 | hbar * ‖k‖ ≤ R} :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  exact stationFlatWeight_project N C S hS W (by linarith) hC hRep

end QG.Scalar.Measurements.Stations
