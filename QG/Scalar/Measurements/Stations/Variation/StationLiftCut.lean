import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! The flat equatorial cut of an annular Cauchy solution. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_succ stationWaveTime_zero
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationLift_cut {b : ℝ} (hb : 0 < b) (m : ModeIndex)
    {f p : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo 0 b)
    (hp : ContDiff ℝ ∞ p) {Y : ℝ × ℝ → ℝ}
    (he : ∀ x ∈ Ioc 0 b, Y (0,x) = f x ∧ stationWaveTime Y 1 (0,x) = p x) :
    IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 m) Y (0,x)) (Ioc 0 b) ∧
      stationWaveCut b 0 0 m Y 0 =
        ∫ x in (0:ℝ)..b, (p x)^2 + (deriv f x)^2 +
          (1 + angular m / x^2) * (f x)^2 := by
  let W (x : ℝ) := (1 + angular m / x^2) * (f x)^2
  let E (x : ℝ) := (p x)^2 + (deriv f x)^2 + W x
  have hW : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      have hOutside : (tsupport f)ᶜ ∈ 𝓝 (0:ℝ) :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds (fun h => (hs h).1.false)
      have hZero : W =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
        filter_upwards [hOutside] with x hx
        simp only [W, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      exact continuousAt_const.congr hZero.symm
    · exact (continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hx))).mul
        (hf.continuous.continuousAt.pow 2)
  have hE : Continuous E :=
    ((hp.continuous.pow 2).add ((hf.continuous_deriv (by simp)).pow 2)).add hW
  have hPoint (x : ℝ) (hx : x ∈ Ioo 0 b) :
      stationWaveDensity (stationWaveMass id 0 m) Y (0,x) = E x := by
    have hSlice : (fun r => Y (0,r)) =ᶠ[𝓝 x] f :=
      (isOpen_Ioo.eventually_mem hx).mono fun r hr => (he r (Ioo_subset_Ioc_self hr)).1
    have hRadial : radialSliceDeriv Y (0,x) = deriv f x := hSlice.deriv_eq
    have hTime : angularSliceDeriv Y (0,x) = p x := by
      calc
        _ = stationWaveTime Y (0+1) (0,x) := by rw [stationWaveTime_succ, stationWaveTime_zero]
        _ = _ := (he x (Ioo_subset_Ioc_self hx)).2
    simp [E, W, stationWaveDensity, stationWaveMass, hTime, hRadial, hSlice.eq_of_nhds]
  have hAE : (fun x => stationWaveDensity (stationWaveMass id 0 m) Y (0,x))
      =ᵐ[volume.restrict (Ioc 0 b)] E := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hPoint
  refine ⟨(hE.intervalIntegrable 0 b).1.congr hAE.symm, ?_⟩
  rw [stationWaveCut, sub_zero, stationWaveTime_zero, intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_of_le hb.le]
  exact integral_congr_ae hAE

end QG.Scalar.Measurements.Stations
