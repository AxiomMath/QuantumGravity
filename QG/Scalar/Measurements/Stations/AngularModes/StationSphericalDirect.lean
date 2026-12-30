import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalRay
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalFlow
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalWard
import QG.Scalar.Measurements.Stations.Variation.StationVaryInitial
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

/-! Orthogonal covariance of the direct tangent along a signed singleton seed history. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (boundedReal_limit energyData_smul)
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian
open private sphericalRay_small from QG.Scalar.Measurements.Stations.AngularModes.StationSphericalWard
open private rotate_sub rotate_smul rotate_L2Limit from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private l2Limit_unique from QG.Scalar.Fields.Peierls.WaitMarkedTangent

private theorem rotate_toAmp (c : Constants) (U : Space3 ≃ₗᵢ[ℝ] Space3) (f : Amp) :
    QG.Scalar.Laboratory.facePastRotateAmp U (toAmp c f) = toAmp c (QG.Scalar.Laboratory.facePastRotateAmp U f) := by
  funext k
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, toAmp, weightedAmp, U.symm.norm_map, Matrix.mulVec_smul]

theorem stationSpherical_direct {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} (hS : Canonical.Linearizes e S)
    {χ : Test} {θ : Param} {z : Label} (hχ : Completion χ) (hz : Seed c χ θ z)
    {d t : ℝ} (hd : d ∈ Ioc 0 e.small) (hs : xNorm 6 (energyData c z) < d)
    (ht : |t| ≤ e.time/d) (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Amp} (hf : Amplitude f) :
    (S [(z,t)]).direct (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp U ((S [(z,t)]).direct f) := by
  have hzSmooth := Canonical.CarrierLabels.smoothLabels c z
  have hReg : Canonical.Regular e [(z,t)] := by
    intro i
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hRestart : Canonical.restart e [(z,t)] i.val = energyData c z := by
      simp [Canonical.restart, Canonical.follow]
    refine ⟨hRestart ▸ hzSmooth, d, hd.1, ?_, ?_, ?_⟩
    · rw [hRestart]
      exact hs.le
    · simpa only [add_zero] using hd.2
    · simpa [hi] using (le_div_iff₀ hd.1).mp ht
  have hBase := stationSpherical_flow e U hd hzSmooth hzSmooth hs.le
    (QG.Scalar.Laboratory.facePast_rotateAmp_seed U hχ hz).symm ht
  have hLabel (w : Label) :
      (S [(z,t)]).direct (QG.Scalar.Laboratory.facePastRotateAmp U (amplitude c.hbar w)) =ᵐ[volume]
        QG.Scalar.Laboratory.facePastRotateAmp U ((S [(z,t)]).direct (amplitude c.hbar w)) := by
    obtain ⟨w', hAmp, hRay⟩ := stationSpherical_ray hχ hz U w
    let quotient (v : Label) (a : ℝ) := toAmp c
      (a⁻¹ • (Canonical.follow e [(z,t)] (a • energyData c v) - Canonical.follow e [(z,t)]))
    have hNear : ∀ᶠ a : ℝ in 𝓝[≠] 0, xNorm 6 (energyData c (z + a • w)) ≤ d :=
      (sphericalRay_small w hs).filter_mono nhdsWithin_le_nhds
    have hQuotient : ∀ᶠ a in 𝓝[≠] 0, QG.Scalar.Laboratory.facePastRotateAmp U (quotient w a) =ᵐ[volume] quotient w' a := by
      filter_upwards [hNear] with a ha
      have hFlow := stationSpherical_flow e U hd
        (Canonical.CarrierLabels.smoothLabels c (z + a • w))
        (Canonical.CarrierLabels.smoothLabels c (z + a • w')) ha (hRay a) ht
      have hFollow (v : Label) :
          Canonical.follow e [(z,t)] (a • energyData c v) = e.flow (energyData c (z + a • v)) t := by
        simp [Canonical.follow, energyData_add, energyData_smul, add_comm]
      simp only [quotient, rotate_toAmp, rotate_smul, rotate_sub, hFollow]
      filter_upwards [hFlow, hBase] with k hk hbk
      simp [Canonical.follow, toAmp, weightedAmp, hk, hbk]
    have hLimit : L2Limit (𝓝[≠] (0 : ℝ)) (quotient w) ((S [(z,t)]).direct (amplitude c.hbar w)) :=
      (hS _ hReg w).2
    have hRotated := rotate_L2Limit U hLimit
    have hRotated' := Fields.ScalarParity.l2Limit_congr hRotated hQuotient EventuallyEq.rfl
    rw [← hAmp]
    exact l2Limit_unique (hS _ hReg w').2 hRotated'
  obtain ⟨w, hApprox⟩ := label_approx c.quantum hf
  have hAmp (n : ℕ) := amplitude_valid c.quantum (w n)
  have hLimit : L2Limit atTop (fun n => amplitude c.hbar (w n)) f :=
    ⟨hf, Eventually.of_forall hAmp, (ampLp_tendsto hAmp hf).mp hApprox⟩
  have hLeft := boundedReal_limit (S [(z,t)]).continuous.1 (rotate_L2Limit U hLimit)
  have hRight := rotate_L2Limit U (boundedReal_limit (S [(z,t)]).continuous.1 hLimit)
  have hLeft' := Fields.ScalarParity.l2Limit_congr hLeft
    (Eventually.of_forall fun n => hLabel (w n)) EventuallyEq.rfl
  exact l2Limit_unique hLeft' hRight

end QG.Scalar.Measurements.Stations
