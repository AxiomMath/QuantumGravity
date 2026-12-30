import QG.Scalar.Measurements.Stations.Waves.StationWaveAxis
import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison
import QG.Scalar.Measurements.Stations.Waves.StationWaveReverse
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Stations.Rays.StationCapSum
import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! Conservation of the flat scalar energy through the full characteristic cap. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

/-- The flat cut energy equals the energy of the literal cap trace at every degree. -/
theorem stationCapFlatEnergy {b : ℝ} (hb : 0 < b) (n : ℕ)
    {Y : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hY : StationWaveField b 0 0 (fun p => (n:ℝ)*(n+1)/p.2^2) Y (fun _ x => Y (b-x,x)))
    (hG : ∀ s ∈ Ioo 0 b, Y (b-s,s) = G s) :
    let E := fun x => (stationWaveTime Y 1 (0,x))^2 +
      Area.Cone.degreeDensity n (fun t => Y (0,t)) x
    IntervalIntegrable E volume 0 b ∧
    (∫ x in (0:ℝ)..b, E x) = stationCapMode b n G := by
  intro E
  let S := seedMasterGraphTriangle 1 b
  let k : ℝ := (n:ℝ)*(n+1)
  let W (p : ℝ × ℝ) := k/p.2^2
  let density := stationWaveDensity W Y
  let flux := stationWaveFlux Y
  let cap (x : ℝ) : ℝ × ℝ := (b-x,x)
  have hCut : MapsTo (fun x : ℝ => ((0:ℝ),x)) (Icc 0 b) S := fun _ hx =>
    ⟨hx, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hx.2)⟩
  have hCap : MapsTo cap (Icc 0 b) S := fun _ hx =>
    ⟨hx, sub_nonneg.mpr hx.2, (one_mul _).symm.le⟩
  have hY₂ (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) : ContDiffAt ℝ 2 Y p := by
    obtain ⟨ht, htr⟩ := stationWaveBall_mem hp
    simpa using hY.regular p ht htr hr
  have hY₁ (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p := by
    rcases hp.1.1.eq_or_lt with hr | hr
    · obtain ⟨ht, htr⟩ := stationWaveBall_mem hp
      have hTime : p.1 ∈ Icc 0 b := ⟨ht, by simpa only [← hr, add_zero] using htr⟩
      have hPoint : p = (p.1,0) := Prod.ext rfl hr.symm
      rw [hPoint]
      simpa only [stationWaveTime_zero] using (hY.axis p.1 hTime 0 le_rfl).1
    · exact (hY₂ p hp hr).of_le (by norm_num)
  obtain ⟨E₀, F₀, hE₀, hF₀, hAxis, hMatch⟩ :=
    stationWaveAxis hb W Y (fun _ => k) continuousOn_const
      (fun p _ hr => by dsimp only [W]; field_simp [hr.ne']) hY₁
      (fun t ht => by simpa only [stationWaveTime_zero] using (hY.axis t ht 0 le_rfl).2)
  have hCurrent (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) :
      (ContDiffAt ℝ 1 density p ∧ ContDiffAt ℝ 1 flux p) ∧
      angularSliceDeriv density p + radialSliceDeriv flux p = 0 := by
    have hW : ContDiffAt ℝ 1 W p :=
      contDiffAt_const.div (contDiffAt_snd.pow 2) (pow_ne_zero 2 hr.ne')
    obtain ⟨hd, hf, hDiv⟩ := stationWaveCurrent hW (hY₂ p hp hr)
    obtain ⟨ht, htr⟩ := stationWaveBall_mem hp
    have hResidual : stationWaveResidual W Y p = 0 := by
      simpa only [stationWaveTime_zero] using hY.equation p ht htr hr 0 le_rfl
    have hStationary : angularSliceDeriv W p = 0 := by
      simp [angularSliceDeriv, W]
    refine ⟨⟨hd, hf⟩, ?_⟩
    simpa only [hStationary, hResidual, zero_mul, mul_zero, add_zero] using hDiv
  have hCapEnergy (x : ℝ) (hx : x ∈ Ioc 0 b) :
      density (cap x) + flux (cap x) =
        (deriv (fun r => Y (cap r)) x)^2 + W (cap x) * (Y (cap x))^2 :=
    stationWaveCurrent_trace W b x (hY₁ _ (hCap ⟨hx.1.le, hx.2⟩)).differentiableAt_one
  have hGraph (x : ℝ) (hx : x ∈ Ioc 0 b) : 0 ≤ density (cap x) + flux (cap x) := by
    rw [hCapEnergy x hx]
    dsimp only [W, k]
    positivity
  have hForward := stationWaveComparison hb (le_refl (0:ℝ))
    density flux E₀ F₀ hE₀ hF₀ hAxis hMatch (fun p hp hr => (hCurrent p hp hr).1) hGraph
    (fun p hp hr => by rw [(hCurrent p hp hr).2]; simp)
  have hReverse := stationWaveReverse hb (le_refl (0:ℝ))
    density flux E₀ F₀ hE₀ hF₀ hAxis hMatch (fun p hp hr => (hCurrent p hp hr).1) hGraph
    (fun p hp hr => by rw [(hCurrent p hp hr).2]; simp)
  have hBalance : (∫ x in (0:ℝ)..b, density (0,x)) =
      ∫ x in (0:ℝ)..b, density (cap x) + flux (cap x) := by
    apply le_antisymm
    · simpa only [zero_mul, Real.exp_zero, one_mul] using hForward
    · simpa only [zero_mul, Real.exp_zero, one_mul] using hReverse
  have hReadCut (x : ℝ) : density (0,x) = E x := by
    simp only [density, stationWaveDensity, stationWaveTime, iteratedDeriv_one, angularSliceDeriv,
      radialSliceDeriv, E, Area.Cone.degreeDensity, W, k, div_pow]
    ring
  have hCutCont : ContinuousOn (fun x : ℝ => E₀ (0,x)) (Icc 0 b) :=
    hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hCut
  refine ⟨(hCutCont.intervalIntegrable_of_Icc hb.le).congr_ae ?_, ?_⟩
  · rw [uIoc_of_le hb.le]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact (hMatch _ (hCut ⟨hx.1.le, hx.2⟩) hx.1).1.trans (hReadCut x)
  · calc
      (∫ x in (0:ℝ)..b, E x) = ∫ x in (0:ℝ)..b, density (0,x) :=
        intervalIntegral.integral_congr fun x _ => (hReadCut x).symm
      _ = ∫ x in (0:ℝ)..b, density (cap x) + flux (cap x) := hBalance
      _ = stationCapMode b n G := by
        unfold stationCapMode
        apply intervalIntegral.integral_congr_Ioo_of_le hb.le
        intro x hx
        have hLocal : (fun r => Y (cap r)) =ᶠ[𝓝 x] G := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr
          exact hG r hr
        dsimp only
        rw [hCapEnergy x (Ioo_subset_Ioc_self hx), hLocal.deriv_eq, hLocal.eq_of_nhds]
        simp only [W, cap, k, div_pow]
        ring

end QG.Scalar.Measurements.Stations
