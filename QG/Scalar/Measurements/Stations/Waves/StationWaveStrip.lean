import QG.Scalar.Measurements.Stations.Waves.StationWaveEnergy

/-! The energy on the full half-line on a strip disjoint from the lift. -/

open Set Filter MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- On the short strip the physical continuation uses the zero exterior.
This formula keeps the auxiliary smooth lift outside the cone out of the
Cauchy data. -/
noncomputable def stationWaveInside (b : ℝ) (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 + p.2 < b then Y p else 0

private theorem stationWaveDensity_congr {Y Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : Y =ᶠ[𝓝 p] Z) (W : ℝ × ℝ → ℝ) (j : ℕ) :
    stationWaveDensity W (stationWaveTime Y j) p = stationWaveDensity W (stationWaveTime Z j) p := by
  have hj : stationWaveTime Y j =ᶠ[𝓝 p] stationWaveTime Z j := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    change Y =ᶠ[𝓝 q] Z at hq
    have hc : Tendsto (fun t : ℝ => (t,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (hq.comp_tendsto hc).iteratedDeriv_eq j
  have ht : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hr : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hu : angularSliceDeriv (stationWaveTime Y j) p = angularSliceDeriv (stationWaveTime Z j) p :=
    (hj.comp_tendsto ht).deriv_eq
  have hx : radialSliceDeriv (stationWaveTime Y j) p = radialSliceDeriv (stationWaveTime Z j) p :=
    (hj.comp_tendsto hr).deriv_eq
  rw [stationWaveDensity,stationWaveDensity,hu,hx,hj.eq_of_nhds]

/-- Full half-line integral of the pointwise energy after exterior zero
extension. The value on the moving seam is immaterial for this integral. -/
theorem StationTraceJets.full {d e N : ℕ} {a b B H t : ℝ} {u v : ℝ × ℝ → ℝ}
    {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
    {A : Fin (e+1) → ℕ → ℝ} {mass : ModeIndex → ℝ} {G : Profile} {F : ℕ → Profile}
    (h : StationTraceJets I X Z p e N H A mass G F)
    (hB : 1 ≤ B) (hX : B⁻¹ ≤ X I.A) (hBox : StationWaveControl b a B d u v)
    (hde : d ≤ e) {m : ModeIndex} {Y : ℝ × ℝ → ℝ}
    (hY : StationWaveField b a d (stationWavePotential id u v m) Y (fun i => F i m))
    (ht : t ∈ Ico a b) {j : ℕ} (hj : j ≤ d) :
    let E := fun r => stationWaveDensity (stationWaveMass id u m)
      (stationWaveTime (stationWaveInside b Y) j) (t,r)
    IntegrableOn E (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), E r) = stationWaveCut b t u m Y j := by
  intro E
  obtain ⟨_,_,hC⟩ := stationWaveInterior hB d
  let E₀ := fun r => stationWaveDensity (stationWaveMass id u m) (stationWaveTime Y j) (t,r)
  have hcut : IntegrableOn E₀ (Ioc 0 (b-t)) :=
    (hC hBox m Y F hY (fun i hi => h.wave_data hX m i (hi.trans hde)) t ht j hj).1
  have hs : Continuous (fun p : ℝ × ℝ => p.1+p.2) := continuous_fst.add continuous_snd
  have he : E =ᵐ[volume.restrict (Ioc 0 (b-t))] E₀ := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    apply stationWaveDensity_congr
    have h : t+r < b := by linarith only [hr.2]
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h)] with p hp
    exact ite_eq_left hp
  have hz : EqOn E 0 (Ioi (b-t)) := by
    intro r hr
    have h : b < t+r := by linarith only [show b-t < r from hr]
    have h₀ : stationWaveInside b Y =ᶠ[𝓝 (t,r)] (fun _ => 0) := by
      filter_upwards [hs.continuousAt.eventually (lt_mem_nhds h)] with p hp
      exact ite_eq_right (not_lt.mpr (le_of_lt hp))
    refine (stationWaveDensity_congr h₀ _ j).trans ?_
    simp [stationWaveDensity,angularSliceDeriv,radialSliceDeriv,stationWaveTime]
  have hzero : IntegrableOn E (Ioi (b-t)) :=
    integrableOn_zero.congr_fun hz.symm measurableSet_Ioi
  have hleft := hcut.congr_fun_ae he.symm
  rw [← Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr ht.2.le)]
  refine ⟨hleft.union hzero,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleft hzero,
    setIntegral_eq_zero_of_forall_eq_zero (fun r hr => hz hr),add_zero,
    stationWaveCut,intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le)]
  exact integral_congr_ae he

end QG.Scalar.Measurements.Stations
