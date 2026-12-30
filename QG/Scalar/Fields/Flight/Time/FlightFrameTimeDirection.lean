import QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

open private wardFlow_near wardEnergy_ray from QG.Scalar.Measurements.NullFaces.Charts.FaceWardLiteralWave
open private actualWaitRay from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private chart_tangent_of_coordinate_ray from QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_ward_direction {c : Constants} (F : EinsteinFlow c)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {z : Label} {b : ℝ}, e.flow = F.flow → e.lift = F.base.lift →
      e.radius ≤ F.base.radius → xNorm 6 (energyData c z) < δ →
      ∀ (D : Canonical.Null.Diamond e b z), D.slab = Ioo (-τ) τ →
      ∀ (w : Label) (t : ℝ), |t| < τ → ∀ r : Space3,
        let y := F.flow (energyData c z) t
        let v := F.tangent (energyData c z) (energyData c w) t
        let P : FieldInput := (coordinates 2 y, F.base.w (coordinates 2 y))
        let V := stationarySliceChartDirection F.base y v
        deriv (fun a : ℝ => metricPath c e.lift (e.flow (energyData c (z + a • w))) (t,r)) 0 =
          sliceChartMetricTangent c P V r ∧
        deriv (fun a : ℝ => scalarPath (e.flow (energyData c (z + a • w))) (t,r)) 0 =
          sliceChartScalarTangent V r := by
  obtain ⟨d, hd, _, T, hT, _, hRay⟩ := actualWaitRay F
  let δ := min d (T / τ)
  have hδ : 0 < δ := lt_min hd (div_pos hT hτ)
  have hTime : τ ≤ T / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hτ).mp (min_le_right d (T / τ))
  refine ⟨δ, hδ, ?_⟩
  intro x e z b hFlow hLift hRadius hSmall D hSlab w t ht r y v P V
  let q (a : ℝ) := energyData c (z + a • w)
  let Y (a : ℝ) := F.flow (q a) t
  have hq₀ : q 0 = energyData c z := by simp [q]
  have hY₀ : Y 0 = y := congrArg (fun u => F.flow u t) hq₀
  have hz := Canonical.CarrierLabels.smoothLabels c z
  have hq : RayDerivative c q (energyData c w) := by
    simpa only [q, wardEnergy_ray, add_comm] using (rayDerivative_label c w).kick hz
  obtain ⟨u, hu, hAmp⟩ := hRay (t := t) ⟨hδ, min_le_left d (T / τ)⟩
    (by rwa [hq₀]) (by simpa only [hq₀] using hSmall.le) (ht.le.trans hTime) hq
  rw [hq₀] at hAmp
  have hAE : v =ᵐ[volume] u := by
    filter_upwards [hAmp, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hk₀
    have hWeight : 0 < Real.sqrt (c.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk₀))
    exact smul_right_injective _ (inv_ne_zero hWeight.ne') hk
  have hDeriv : HasDerivAt (fun a => coordinates 2 (Y a)) (coordinates 2 v) 0 :=
    (hu.strong 2).congr_deriv (tangent_coordinates_congr 2 hAE.symm)
  have hDate : t ∈ D.slab := by rw [hSlab]; exact abs_lt.mp ht
  obtain ⟨O,hO,hOt,hData,_⟩ := wardFlow_near (D := D) w hDate
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,t) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hOt)
  have hSmooth : ∀ᶠ a in 𝓝 0, SmoothEnergy (Y a) :=
    hNear.mono fun a ha => by simpa only [Y, q, hFlow] using (hData (a,t) ha).2
  have hBase : inBall F.base.radius (Y 0) := by
    have hb : inBall e.radius (Y 0) := by simpa only [Y, q, hFlow] using (hData (0,t) hOt).1
    exact ⟨hb.1, hb.2.trans_le hRadius⟩
  obtain ⟨hMetric,hScalar⟩ := chart_tangent_of_coordinate_ray F.base hSmooth hBase hDeriv r
  rw [hY₀] at hMetric hScalar
  rw [hFlow, hLift]
  let asMatrix : (Index → Index → ℝ) ≃L[ℝ] Tensor := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine ⟨?_,hScalar.deriv⟩
  exact (asMatrix.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hMetric i j)).deriv

theorem flight_frame_time_direction {c : Constants} (F : EinsteinFlow c)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {z : Label} {b : ℝ}, e.flow = F.flow → e.lift = F.base.lift →
      e.radius ≤ F.base.radius → xNorm 6 (energyData c z) < δ →
      ∀ (D : Canonical.Null.Diamond e b z), D.slab = Ioo (-τ) τ →
      ∀ (w : Label) (t : ℝ), |t| < τ → ∀ r : Space3,
        let y := F.flow (energyData c z) t
        let v := F.tangent (energyData c z) (energyData c w) t
        let P : FieldInput := (coordinates 2 y, F.base.w (coordinates 2 y))
        let V := stationarySliceChartDirection F.base y v
        deriv (fun a : ℝ => metricPath c e.lift (e.flow (energyData c (z + a • w))) (t,r)) 0 =
          sliceChartMetricTangent c P V r := by
  obtain ⟨δ,hδ,test⟩ := flight_frame_ward_direction F hτ
  refine ⟨δ,hδ,?_⟩
  intro x e z b hFlow hLift hRadius hSmall D hSlab w t ht r
  exact (test hFlow hLift hRadius hSmall D hSlab w t ht r).1

end QG.Scalar.Fields
