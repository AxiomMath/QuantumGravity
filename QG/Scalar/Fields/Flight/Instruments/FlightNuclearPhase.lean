import QG.Scalar.Measurements.Stations.QuantumFields.StationRealNuclear
import QG.Scalar.Measurements.Stations.Ward.StationWardClosure
import QG.Scalar.Measurements.Stations.Rays.StationIncidentSource
import QG.Scalar.Measurements.Stations.Cells.StationSourceTransport

/-! Phase transport of the real trace estimate and the completed positive image. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Measurements.Stations QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1800000

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

private def flightPhaseIsometry (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    FaceOneBody ≃ₗᵢ[ℝ] FaceOneBody where
  toFun v := ζ • v
  invFun v := ζ⁻¹ • v
  left_inv v := inv_smul_smul₀ (norm_pos_iff.mp (hζ ▸ zero_lt_one)) v
  right_inv v := smul_inv_smul₀ (norm_pos_iff.mp (hζ ▸ zero_lt_one)) v
  map_add' := smul_add ζ
  map_smul' a v := smul_comm ζ a v
  norm_map' v := by
    change ‖ζ • v‖ = ‖v‖
    rw [norm_smul, hζ, one_mul]

private theorem flightWeightPhase (W : Space3 → ℝ) (ζ : ℂ) (v : FaceOneBody) :
    weightAmp W (frameRep ((ζ • v : FaceOneBody) : RealFrameAmbient)) =ᵐ[volume]
      ζ • weightAmp W (frameRep v) := by
  filter_upwards [frameRep_smul ζ (v : RealFrameAmbient)] with k hk
  change (W k : ℂ) • frameRep (ζ • (v : RealFrameAmbient)) k =
    ζ • ((W k : ℂ) • frameRep v k)
  rw [hk, Pi.smul_apply, smul_comm]

private theorem flightNuclearSeries_transport
    {E E' F F' : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    (A : E ≃ₗᵢ[ℝ] E') (B : F ≃ₗᵢ[ℝ] F')
    {T : E →L[ℝ] F} {cost : ℝ} (h : StationNuclearSeries T cost) :
    StationNuclearSeries
      (B.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp A.symm.toLinearIsometry.toContinuousLinearMap)) cost := by
  obtain ⟨r, u, v, hu, hv, hCost, hSum⟩ := h.expansion
  refine ⟨r, B ∘ u, A ∘ v, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (B.norm_map (u i)).trans (hu i)
  · simpa only [Function.comp_apply, A.norm_map] using hv
  · simpa only [Function.comp_apply, A.norm_map] using hCost
  · let lift := (A.toContinuousLinearEquiv.arrowCongr B.toContinuousLinearEquiv).toContinuousLinearMap
    refine (hSum.mapL lift).congr_fun fun i => ?_
    ext x
    change InnerProductSpace.rankOne ℝ (B (u i)) (A (v i)) x =
      B (InnerProductSpace.rankOne ℝ (u i) (v i) (A.symm x))
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      A.inner_map_eq_flip, B.map_smul]

/-- Rotating the real input space by a unit phase preserves the same trace budget. -/
theorem flight_nuclear_phase {c : Constants} {N : Submodule ℝ FaceOneBody} {K : ℝ} {m : ℕ}
    (hN : IsClosed (N : Set FaceOneBody)) (h : StationRealNuclear c N K m)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ∃ N' : Submodule ℝ FaceOneBody, IsClosed (N' : Set FaceOneBody) ∧
      StationRealNuclear c N' K m ∧ ∀ v ∈ N, ζ • v ∈ N' := by
  let B := flightPhaseIsometry ζ hζ
  let N' := N.map B.toLinearEquiv.toLinearMap
  let A : N ≃ₗᵢ[ℝ] N' := B.submoduleMap N
  have hClosed : IsClosed (N' : Set FaceOneBody) := B.toHomeomorph.isClosed_image.mpr hN
  have hPhase (x : N') : ζ • ((A.symm x : N) : FaceOneBody) = (x : FaceOneBody) :=
    congrArg (fun y : N' => (y : FaceOneBody)) (A.apply_symm_apply x)
  refine ⟨N', hClosed, ?_, fun v hv => Submodule.mem_map.mpr ⟨v, hv, rfl⟩⟩
  let W : Space3 → ℝ := fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
  obtain ⟨C, hC, hRep, hCut⟩ := h
  let lift (P : N →L[ℝ] FaceOneBody) : N' →L[ℝ] FaceOneBody :=
    B.toLinearIsometry.toContinuousLinearMap.comp
      (P.comp A.symm.toLinearIsometry.toContinuousLinearMap)
  have hCNonneg := @ContinuousLinearMap.opNorm_nonneg ℝ ℝ N FaceOneBody _ _ _ _
    (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ) C
  have hK : 0 ≤ K := hCNonneg.trans hC
  refine ⟨lift C, ?_, ?_, ?_⟩
  · apply @ContinuousLinearMap.opNorm_le_bound ℝ ℝ N' FaceOneBody _ _ _ _
      (faceOneBodySubmoduleNormed N') faceOneBodyRealNormed (RingHom.id ℝ) (lift C) K hK
    intro x
    change ‖B (C (A.symm x))‖ ≤ K * ‖x‖
    rw [B.norm_map, ← A.symm.norm_map x]
    have hBound := @ContinuousLinearMap.le_opNorm ℝ ℝ N FaceOneBody _ _ _ _
      (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ) _ C (A.symm x)
    exact hBound.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg (A.symm x)))
  · intro x
    change frameRep ((ζ • C (A.symm x) : FaceOneBody) : RealFrameAmbient) =ᵐ[volume]
      weightAmp W (frameRep (x : FaceOneBody))
    rw [← hPhase x]
    exact (frameRep_smul ζ _).trans
      (((hRep (A.symm x)).const_smul ζ).trans
        (flightWeightPhase W ζ (A.symm x : FaceOneBody)).symm)
  · intro R hR S
    obtain ⟨T, hProjection, hCutRep, hSeries⟩ := hCut R hR
    refine ⟨lift T, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      change ζ • T (A.symm x) = (faceOneBodyMomentumSubspace S).starProjection (ζ • C (A.symm x))
      rw [hProjection]
      exact ((faceOneBodyMomentumSubspace S).starProjection.map_smul ζ (C (A.symm x))).symm
    · intro x
      change frameRep ((ζ • T (A.symm x) : FaceOneBody) : RealFrameAmbient) =ᵐ[volume]
        S.indicator (weightAmp W (frameRep (x : FaceOneBody)))
      rw [← hPhase x]
      filter_upwards [frameRep_smul ζ (T (A.symm x) : RealFrameAmbient), hCutRep (A.symm x),
        flightWeightPhase W ζ (A.symm x : FaceOneBody)] with k hRotation hCutK hWeight
      change frameRep (ζ • (T (A.symm x) : RealFrameAmbient)) k = _
      change frameRep (T (A.symm x) : RealFrameAmbient) k =
        S.indicator (weightAmp W (frameRep (A.symm x : FaceOneBody))) k at hCutK
      rw [hRotation, Pi.smul_apply, hCutK]
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk, indicator_of_mem hk, hWeight, Pi.smul_apply]
      · rw [indicator_of_notMem hk, indicator_of_notMem hk, smul_zero]
    · exact @flightNuclearSeries_transport N N' FaceOneBody FaceOneBody
        _ (faceOneBodySubmoduleInner N) _ (faceOneBodySubmoduleInner N')
        _ InnerProductSpace.complexToReal _ InnerProductSpace.complexToReal A B T _ hSeries

/-- The rotated completed image lies in a closed real space with the same trace budget. -/
theorem flight_nuclear_image {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z}
    {H : Harmonics} (V : Inverse H D true C) (W : StationEnergyFamily D true)
    {N : Submodule ℝ FaceOneBody} {K : ℝ} {m : ℕ}
    (hN : IsClosed (N : Set FaceOneBody)) (h : StationRealNuclear c N K m)
    (hImage : ∀ J : StationCompactSource D,
      faceOneBodyOfAmp (W.incident J) (W.incident_valid J) ∈ N)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ∃ N' : Submodule ℝ FaceOneBody, IsClosed (N' : Set FaceOneBody) ∧
      StationRealNuclear c N' K m ∧
      ∀ G (hG : completed D.B G), ζ • faceOneBodyOfAmp (V.f G) (V.norm G hG).1 ∈ N' := by
  obtain ⟨N', hN', hNuclear, hRotate⟩ := flight_nuclear_phase hN h ζ hζ
  refine ⟨N', hN', hNuclear, stationWardClosure V ζ N' hN' ?_⟩
  intro J hJ
  let j : StationCompactSource D := ⟨J, hJ⟩
  have hf := (V.norm _ (V.trace J hJ).1.1).1
  have he : V.f (V.read J) =ᵐ[volume] W.incident j :=
    stationDual_unique hf (W.incident_valid j) (V.trace J hJ).2.2 (W.dual j.slab)
  have hOne : faceOneBodyOfAmp (V.f (V.read J)) hf =
      faceOneBodyOfAmp (W.incident j) (W.incident_valid j) :=
    Subtype.ext (ampLp_congr hf (W.incident_valid j) he)
  rw [hOne]
  exact hRotate _ (hImage j)

end QG.Scalar.Fields
