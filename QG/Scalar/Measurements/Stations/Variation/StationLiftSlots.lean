import QG.Scalar.Measurements.Stations.Variation.StationLiftApprox
import QG.Scalar.Measurements.Stations.Variation.StationVaryForm

/-! Annular approximation of the synthesis difference on the equatorial cut. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero stationWaveTime_succ stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem StationVarySynthesis.annular {c : Constants} {b L Q : ℝ} {D : Set Param}
    {W : D → Label → ModeIndex → ℝ × ℝ → ℝ}
    {N : ℕ} {a : D → Amp} {J : D → ModeIndex → ℝ × ℝ → ℝ}
    (h : StationVarySynthesis c b W N L Q a J)
    (hb : 0 < b) (θ φ : D) {u v : ℝ × ℝ → ℝ} (hW : StationWaveWard b 0 u v (W θ))
    (w : Label) (m : ModeIndex) (hm : m.type = .odd) :
    ∃ g q : ℕ → ℝ → ℝ,
      (∀ i, (ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ Ioo 0 b) ∧
        (ContDiff ℝ ∞ (q i) ∧ tsupport (q i) ⊆ Ioo 0 b)) ∧
      Tendsto (fun i => ∫ x in (0:ℝ)..b, W θ w m (0,x) * q i x -
        stationWaveTime (W θ w m) 1 (0,x) * g i x) atTop
        (𝓝 (stationVaryPair b (W θ) (J θ-J φ) w m)) ∧
      ∀ i, (∫ x in (0:ℝ)..b, (q i x)^2 + (deriv (g i) x)^2 +
        (1 + angular m / x^2) * (g i x)^2) ≤
        2 * stationWaveCut b 0 0 m ((J θ-J φ) m) 0 + 1 / ((i:ℝ)+1) := by
  let Y := (J θ-J φ) m
  let f (x : ℝ) := Y (0,x)
  let p (x : ℝ) := stationWaveTime (J θ m) 1 (0,x) - stationWaveTime (J φ m) 1 (0,x)
  let U := W θ w m
  let A (x : ℝ) := U (0,x)
  let B (x : ℝ) := stationWaveTime U 1 (0,x)
  let E (x : ℝ) := (p x)^2 + (deriv f x)^2 + (1 + angular m / x^2) * (f x)^2
  have hEquator : ContDiff ℝ 1 (fun x : ℝ => ((0:ℝ),x)) :=
    contDiff_const.prodMk contDiff_id
  have hSlice (σ : D) (j : ℕ) (hj : j ≤ 1) :
      (∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 (stationWaveTime (J σ m) j) (0,x)) ∧
        stationWaveTime (J σ m) j (0,0) = 0 ∧ stationWaveTime (J σ m) j (0,b) = 0 :=
    h.slice σ m j hj
  have hZeroSlice (σ : D) :
      (∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 (J σ m) (0,x)) ∧
        J σ m (0,0) = 0 ∧ J σ m (0,b) = 0 := by
    simpa only [stationWaveTime_zero] using hSlice σ 0 (by decide)
  have hf : StationWaveEdge b f := by
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · exact (((hZeroSlice θ).1 x hx).sub ((hZeroSlice φ).1 x hx)).comp x hEquator.contDiffAt
    · simp only [f, Y, Pi.sub_apply, (hZeroSlice θ).2.1, (hZeroSlice φ).2.1, sub_self]
    · simp only [f, Y, Pi.sub_apply, (hZeroSlice θ).2.2, (hZeroSlice φ).2.2, sub_self]
  have hp : StationWaveEdge b p := by
    have hθ := hSlice θ 1 le_rfl
    have hφ := hSlice φ 1 le_rfl
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · exact ((hθ.1 x hx).sub (hφ.1 x hx)).comp x hEquator.contDiffAt
    · simp only [p, hθ.2.1, hφ.2.1, sub_self]
    · simp only [p, hθ.2.2, hφ.2.2, sub_self]
  have hTime (x : ℝ) (hx : x ∈ Icc 0 b) : stationWaveTime Y 1 (0,x) = p x := by
    change iteratedDeriv 1 (fun s => J θ m (s,x) - J φ m (s,x)) 0 = _
    rw [iteratedDeriv_fun_sub (stationWaveTime_slice (j := 1) ((hZeroSlice θ).1 x hx))
      (stationWaveTime_slice (j := 1) ((hZeroSlice φ).1 x hx))]
    rfl
  have hDensity (x : ℝ) (hx : x ∈ Ioc 0 b) :
      stationWaveDensity (stationWaveMass id 0 m) Y (0,x) = E x := by
    have hAngular : angularSliceDeriv Y (0,x) = p x := calc
      _ = stationWaveTime Y (0+1) (0,x) := by rw [stationWaveTime_succ, stationWaveTime_zero]
      _ = _ := hTime x (Ioc_subset_Icc_self hx)
    simp [E, f, stationWaveDensity, stationWaveMass, radialSliceDeriv, hAngular]
  have hAE : (fun x => stationWaveDensity (stationWaveMass id 0 m) Y (0,x))
      =ᵐ[volume.restrict (Ioc 0 b)] E :=
    (ae_restrict_mem measurableSet_Ioc).mono hDensity
  have hInt : IntegrableOn E (Ioc 0 b) := by
    have hFlat := ((h.difference θ φ 0 (by decide)).1 m).1
    rw [stationWaveTime_zero] at hFlat
    exact hFlat.congr hAE
  have hCut : stationWaveCut b 0 0 m Y 0 = ∫ x in (0:ℝ)..b, E x := by
    rw [stationWaveCut, sub_zero, stationWaveTime_zero, intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_of_le hb.le]
    exact integral_congr_ae hAE
  have hU (x : ℝ) (hx : x ∈ Icc 0 b) : ContDiffAt ℝ 1 U (0,x) := by
    have hField := hW w m hm
    rcases hx.1.eq_or_lt with hZero | hPos
    · subst x
      simpa only [stationWaveTime_zero] using (hField.axis 0 ⟨le_rfl, hb.le⟩ 0 le_rfl).1
    · exact (hField.regular (0,x) le_rfl (by simpa only [zero_add] using hx.2) hPos).of_le (by norm_num)
  have hA : ContinuousOn A (Icc 0 b) := fun x hx =>
    ((hU x hx).continuousAt.comp hEquator.continuous.continuousAt).continuousWithinAt
  have hB : ContinuousOn B (Icc 0 b) := fun x hx =>
    ((stationWaveTime_regular 1 0 (hU x hx)).continuousAt.comp
      hEquator.continuous.continuousAt).continuousWithinAt
  have hPair : stationVaryPair b (W θ) (J θ-J φ) w m = ∫ x in (0:ℝ)..b, A x * p x - B x * f x := by
    rw [stationVaryPair, ite_eq_left hm]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.le]
    intro x hx
    change A x * stationWaveTime Y 1 (0,x) - B x * f x = _
    rw [hTime x hx]
  obtain ⟨g, q, hSmooth, hLimit, hEnergy⟩ := stationLift_approx hb m hf hp hInt hA hB
  refine ⟨g, q, hSmooth, ?_, ?_⟩
  · rw [hPair]
    exact hLimit
  · intro i
    rw [show (J θ-J φ) m = Y from rfl, hCut]
    exact hEnergy i

end QG.Scalar.Measurements.Stations
