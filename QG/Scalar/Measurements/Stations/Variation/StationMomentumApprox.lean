import QG.Scalar.Measurements.Stations.Variation.StationLiftApprox
import QG.Scalar.Measurements.Stations.Variation.StationLiftSlots
import QG.Scalar.Measurements.Stations.Variation.StationVaryForm

/-! Annular approximation of the momentum slot on the equatorial cut. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem stationMomentum_approx {b L : ℝ} (hb : 0 < b)
    {J : ModeIndex → QuotientPoint → ℝ} (hJ : StationVarySlice b J)
    (hL : StationVaryForm b J 1 2 L)
    (m : ModeIndex) (U : ℝ → ℝ) (hU : ContinuousOn U (Icc 0 b)) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (g i) ∧ tsupport (g i) ⊆ Ioo 0 b) ∧
      Tendsto (fun i => ∫ r in (0:ℝ)..b, U r * g i r) atTop
        (𝓝 (∫ r in (0:ℝ)..b, U r * stationWaveTime (J m) 1 (0,r))) ∧
      ∀ i, (∫ r in (0:ℝ)..b, (deriv (g i) r)^2 +
        (1 + angular m / r^2) * (g i r)^2) ≤
        2 * stationWaveCut b 0 0 m (J m) 1 + 1 / ((i:ℝ)+1) := by
  let Y := stationWaveTime (J m) 1
  let f (r : ℝ) := Y (0,r)
  let weight (r : ℝ) := 1 + angular m / r^2
  let E (r : ℝ) := (deriv f r)^2 + weight r * (f r)^2
  let density (r : ℝ) := stationWaveDensity (stationWaveMass id 0 m) Y (0,r)
  have hSlice := hJ m 1 le_rfl
  have hEquator : ContDiff ℝ 1 (fun r : ℝ => ((0:ℝ),r)) :=
    contDiff_const.prodMk contDiff_id
  have hf : StationWaveEdge b f :=
    ⟨fun r hr => (hSlice.1 r hr).comp r hEquator.contDiffAt, hSlice.2.1, hSlice.2.2⟩
  have hZero : StationWaveEdge b (fun _ => 0) :=
    ⟨fun _ _ => contDiffAt_const, rfl, rfl⟩
  have hWeight (r : ℝ) (hr : r ≠ 0) : ContinuousAt weight r :=
    continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hr))
  have hDensity (r : ℝ) : E r ≤ density r := by
    have hSq := sq_nonneg (angularSliceDeriv Y (0,r))
    simpa [density, E, f, weight, stationWaveDensity, stationWaveMass, radialSliceDeriv,
      add_assoc] using (le_add_of_nonneg_left hSq : E r ≤ (angularSliceDeriv Y (0,r))^2 + E r)
  have hDensityInt : IntegrableOn density (Ioc 0 b) := (hL.1 m).1
  have hE : IntegrableOn E (Ioc 0 b) := by
    have hCont : ContinuousOn E (Ioc 0 b) := by
      intro r hr
      have hReg := hf.regular r (Ioc_subset_Icc_self hr)
      have hDer := (hReg.derivWithin (m := 0) (by norm_num)).continuousAt
      exact ((hDer.pow 2).add
        ((hWeight r hr.1.ne').mul (hReg.continuousAt.pow 2))).continuousWithinAt
    have hNonneg (r : ℝ) : 0 ≤ E r := by
      dsimp [E, weight, angular]
      positivity
    exact hDensityInt.mono_nonneg (hCont.aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall hNonneg) (Eventually.of_forall hDensity)
  have hCut : (∫ r in (0:ℝ)..b, E r) ≤ stationWaveCut b 0 0 m (J m) 1 := by
    rw [stationWaveCut, sub_zero, intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_of_le hb.le]
    exact setIntegral_mono_on hE hDensityInt measurableSet_Ioc (fun r _ => hDensity r)
  have hInt : IntegrableOn (fun r => (0:ℝ)^2 + (deriv f r)^2 + weight r * (f r)^2)
      (Ioc 0 b) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, E] using hE
  obtain ⟨g, q, hSmooth, hLimit, hEnergy⟩ :=
    stationLift_approx hb m hf hZero hInt (continuousOn_const (c := (0:ℝ))) hU.neg
  refine ⟨g, fun i => (hSmooth i).1, ?_, ?_⟩
  · simpa only [Pi.neg_apply, zero_mul, zero_sub, neg_mul, neg_neg, f, Y] using hLimit
  · intro i
    let G (r : ℝ) := (deriv (g i) r)^2 + weight r * (g i r)^2
    let Q (r : ℝ) := (q i r)^2
    have hPotential : Continuous (fun r => weight r * (g i r)^2) := by
      rw [continuous_iff_continuousAt]
      intro r
      by_cases hr : r = 0
      · subst r
        have hOutside : (0:ℝ) ∉ tsupport (g i) :=
          fun h => lt_irrefl 0 ((hSmooth i).1.2 h).1
        apply (continuousAt_congr (_ : (fun r => weight r * (g i r)^2) =ᶠ[𝓝 0]
          (fun _ => 0))).2 continuousAt_const
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hOutside] with r hr
        simp only [hr, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero]
      · exact (hWeight r hr).mul (((hSmooth i).1.1.continuous.continuousAt).pow 2)
    have hG : IntegrableOn G (Ioc 0 b) :=
      ((((hSmooth i).1.1.continuous_deriv (by simp)).pow 2).add
        hPotential).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hQ : IntegrableOn Q (Ioc 0 b) :=
      (((hSmooth i).2.1.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
    have hDrop : (∫ r in (0:ℝ)..b, G r) ≤ ∫ r in (0:ℝ)..b,
        (q i r)^2 + (deriv (g i) r)^2 + weight r * (g i r)^2 := by
      simp only [intervalIntegral.integral_of_le hb.le, add_assoc]
      exact setIntegral_mono_on hG (hQ.add hG) measurableSet_Ioc
        (fun r _ => le_add_of_nonneg_left (sq_nonneg (q i r)))
    calc
      _ ≤ ∫ r in (0:ℝ)..b, (q i r)^2 + (deriv (g i) r)^2 + weight r * (g i r)^2 := hDrop
      _ ≤ 2 * (∫ r in (0:ℝ)..b, E r) + 1 / ((i:ℝ)+1) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, E] using hEnergy i
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hCut (by norm_num)) le_rfl

end QG.Scalar.Measurements.Stations
