import QG.Scalar.Fields.Returns.Laws.FiniteClosingForces
import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from annular initial directions to the full Duhamel source. -/

noncomputable section

open Filter MeasureTheory
open scoped Interval Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open private phaseFreeFlight_norm_le from QG.Scalar.Fields.Returns.Laws.FiniteClosingForces
open private annularRay_cont from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private flightSpeed_continuous from QG.Scalar.Fields.Peierls.WaitSecondVariation

set_option autoImplicit false

/-- Convergence of the initial order-two coordinates passes through the
quadratic source and the oriented flight integral. -/
theorem response_duhamel_limit (G : Phase → Phase) (T : ℝ) {c : Constants}
    {z : ℕ → Label} {u : Amp} (hz : ∀ n, Annular (amplitude c.hbar (z n))) (hu : X 2 u)
    (h : Tendsto (fun n => coordinates 2 (energyData c (z n))) atTop (𝓝 (coordinates 2 u))) :
    Tendsto (fun n => ∫ s in 0..T, flightSpeed (T-s) (vacuumGradientSecond G
      (coordinates 2 (freeFlight s (energyData c (z n)))))) atTop
      (𝓝 (∫ s in 0..T, flightSpeed (T-s) (vacuumGradientSecond G (coordinates 2 (freeFlight s u))))) := by
  let D := iteratedFDeriv ℝ 2 G 0
  have hForce : Continuous (vacuumGradientSecond G) :=
    D.cont.comp (continuous_pi fun _ => continuous_id)
  have hForceNorm (p : Phase) : ‖vacuumGradientSecond G p‖ ≤ ‖D‖ * ‖p‖^2 := by
    simpa [vacuumGradientSecond, D] using D.le_opNorm (fun _ => p)
  have hSpeed (s : ℝ) : ‖flightSpeed s‖ ≤ 1 := by
    unfold flightSpeed
    exact Geometry.Dirichlet.mulPhase_opNorm _ _
  have hEnergy (n : ℕ) : X 2 (energyData c (z n)) := Canonical.CarrierLabels.smoothLabels c (z n) 2
  obtain ⟨B, hB⟩ := h.norm.bddAbove_range
  have hRayNorm (s : ℝ) (n : ℕ) : ‖coordinates 2 (freeFlight s (energyData c (z n)))‖ ≤ B := by
    rw [← phaseFreeFlight_coordinates s (hEnergy n)]
    exact (phaseFreeFlight_norm_le _ _).trans (hB (Set.mem_range_self n))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖D‖ * B^2)
    (.of_forall fun n => ?_) (.of_forall fun n => ae_of_all _ fun s _ => ?_)
    intervalIntegrable_const (ae_of_all _ fun s _ => ?_)
  · exact ((flightSpeed_continuous.comp (continuous_const.sub continuous_id)).clm_apply
      (hForce.comp (annularRay_cont (hz n)))).aestronglyMeasurable
  · let p := coordinates 2 (freeFlight s (energyData c (z n)))
    change ‖flightSpeed (T-s) (vacuumGradientSecond G p)‖ ≤ ‖D‖ * B^2
    calc
      _ ≤ ‖flightSpeed (T-s)‖ * ‖vacuumGradientSecond G p‖ := (flightSpeed _).le_opNorm _
      _ ≤ ‖vacuumGradientSecond G p‖ := mul_le_of_le_one_left (norm_nonneg _) (hSpeed _)
      _ ≤ ‖D‖ * ‖p‖^2 := hForceNorm p
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRayNorm s n) 2)
        (norm_nonneg D)
  · have hCoord (n : ℕ) := phaseFreeFlight_coordinates s (hEnergy n)
    have hRay : Tendsto (fun n => coordinates 2 (freeFlight s (energyData c (z n)))) atTop
        (𝓝 (coordinates 2 (freeFlight s u))) := by
      simpa only [Function.comp_def, hCoord, phaseFreeFlight_coordinates s hu] using
        ((phaseFreeFlight s).continuous.tendsto _).comp h
    exact ((flightSpeed (T-s)).continuous.tendsto _).comp (hForce.continuousAt.tendsto.comp hRay)

end QG.Scalar.Fields
