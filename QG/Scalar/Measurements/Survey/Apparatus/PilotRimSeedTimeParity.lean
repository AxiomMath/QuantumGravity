import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch

/-! The physical seed's signed evolution has even lapse and spatial
metric and odd shift about the equator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Scalar.Geometry QG.Scalar.Fields
open private rimSeed_reflect_mate from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private reverseAux stationary_mate smallAux_reverse smooth_mate xNorm_mate
  inBall_mate position_mate from QG.Scalar.Laboratory.NewtonMomentumReversal

/-- The signed flow and the original stationary branch give parity of
the physical ADM coefficients throughout the same admissible interval. -/
theorem rimSeed_adm_dateParity {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    {χ : Test} {p : Param} {z : Label} (hz : Seed c χ p z)
    {δ t : ℝ} (hδ : δ ∈ Ioc 0 e.small) (hSize : xNorm 6 (energyData c z) ≤ δ)
    (ht : |t| ≤ e.time / δ) :
    let w := e.flow (energyData c z) t
    let w' := e.flow (energyData c z) (-t)
    spatialMetric c w' (e.lift w') = spatialMetric c w (e.lift w) ∧
      (e.lift w').2.1 = (e.lift w).2.1 ∧ (e.lift w').2.2 = -(e.lift w).2.2 := by
  intro w w'
  let y := energyData c z
  have hy : SmoothEnergy y := CarrierLabels.smoothLabels c z
  have hNeg : |-t| ≤ e.time / δ := by simpa only [abs_neg] using ht
  have hMateSize : xNorm 6 (realMate y) ≤ δ := by rwa [xNorm_mate]
  have hReverse := newtonFlowMomentumReversal e y δ (-t) hy hSize hδ hNeg
  rw [neg_neg] at hReverse
  have hStart := rimSeed_reflect_mate hz
  have hFlow := flowCongr e (ScalarParity.smooth_reflect (smooth_mate hy)) hδ
    (by simpa only [ScalarParity.xNorm_reflect] using hMateSize) hStart hNeg
  have he : w' =ᵐ[volume] ScalarParity.reflect (realMate w) := hFlow.symm.trans
    ((ScalarParity.flow_reflect e (smooth_mate hy) hδ hMateSize hNeg).trans
      (ScalarParity.reflect_congr hReverse))
  have hSolve := (e.evolution y δ hy hSize hδ).1
  have hTime {u : ℝ} (hu : |u| ≤ e.time / δ) : u ∈ Icc (-(e.time / δ)) (e.time / δ) :=
    ⟨(abs_le.mp hu).1,(abs_le.mp hu).2⟩
  obtain ⟨hb,hw,_⟩ := hSolve.2 t (hTime ht)
  obtain ⟨hb',hw',_⟩ := hSolve.2 (-t) (hTime hNeg)
  have hMate := (e.stationaryBranch.unique _ (inBall_mate hb) (smooth_mate hw) _
    (stationary_mate (e.constrained w hb hw).1)
    (smallAux_reverse (e.stationaryBranch.chosen w hb hw))).symm
  have hL : e.lift w' = reverseAux (e.lift w) := calc
    _ = e.lift (ScalarParity.reflect (realMate w)) :=
      e.liftDescends _ _ hb' (ScalarParity.inBall_reflect (inBall_mate hb)) hw'
        (ScalarParity.smooth_reflect (smooth_mate hw)) he
    _ = e.lift (realMate w) := ScalarParity.lift_reflect e (inBall_mate hb) (smooth_mate hw)
    _ = _ := hMate
  refine ⟨?_,?_,?_⟩
  · rw [spatialMetric_congr c he,hL]
    funext v i j
    simp only [spatialMetric, Matrix.of_apply, ScalarParity.position_reflect_tt,
      position_mate, reverseAux]
  · rw [hL]
    rfl
  · rw [hL]
    rfl

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
