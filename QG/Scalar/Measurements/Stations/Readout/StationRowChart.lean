import QG.Scalar.Measurements.Stations.Pulses.StationPortForm
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags MeasureTheory
open Filter
open scoped Classical BigOperators Matrix Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

private theorem stationRowChart_covariance_congr {C : Amp → Amp → ℝ} (hC : StationCovariance C)
    {u v v' : Amp} (hu : Amplitude u) (hv' : Amplitude v') (h : v =ᵐ[volume] v') :
    C u v = C u v' := by
  have he : v =ᵐ[volume] ∑ _ : Unit, (1:ℝ) • v' := by simpa using h
  simpa using hC.sum (fun _ : Unit => v') (fun _ => 1) hu (fun _ => hv') he

/-- The mean depends only on the central axes and their physical velocities,
even when the ambient charts and apparatus differ. -/
theorem stationMeanForm_chart {c : Constants} {x : Realized c} {w : Field x}
    {lab ref : Apparatus x} {ι : Type} [Fintype ι] {G : ℝ → AxisIndex ι → Amp}
    (Q : Central (w := w) ref G) (Z : Central (w := w) lab G)
    (hg : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {C : Amp → Amp → ℝ} (hC : StationCovariance C) :
    stationMeanForm Q C = stationMeanForm Z C := by
  have hVelocity (j : AxisIndex ι) : stationVelocity Q j =ᵐ[volume] stationVelocity Z j := by
    have h := tendsto_nhds_unique
      (l2_tendsto_ampLp (Q.derivative j)) (l2_tendsto_ampLp (Z.derivative j))
    exact (frameRep_ampLp (stationVelocity_valid Q j)).symm.trans
      (h ▸ frameRep_ampLp (stationVelocity_valid Z j))
  have hPort (j : AxisIndex ι) :
      stationPortProjection (G 0) (stationVelocity Q j) =
        stationPortProjection (G 0) (stationVelocity Z j) := by
    simp only [stationPortProjection, stationReturnedCoeff,
      realFrame_pair_congr EventuallyEq.rfl (hVelocity j)]
  have hCov :
      stationCovMatrix C (G 0) (stationVelocity Q) = stationCovMatrix C (G 0) (stationVelocity Z) := by
    ext i j
    exact stationRowChart_covariance_congr hC (stationAxis_valid hg i)
      (stationVelocity_valid Z j) (hVelocity j)
  have hCovPort :
      stationCovMatrix C (G 0) (stationPortProjection (G 0) ∘ stationVelocity Q) =
        stationCovMatrix C (G 0) (stationPortProjection (G 0) ∘ stationVelocity Z) := by
    ext i j
    simp only [stationCovMatrix, Function.comp_apply, hPort]
  rw [stationMeanForm_eq Q hg hC, stationMeanForm_eq Z hg hC, hCov, hCovPort]

/-- The covariance trace pulled through the field coordinates evaluates the
physical mean in any central chart. -/
theorem stationRowChart {c : Constants} {x : Realized c} {w : Field x}
    {lab ref : Apparatus x} {ι α : Type} [Fintype ι] [Fintype α]
    {G : ℝ → AxisIndex ι → Amp}
    (Q : Central (w := w) ref G) (Z : Central (w := w) lab G)
    (hg : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {C : Amp → Amp → ℝ} (hC : StationCovariance C)
    (P : Matrix (AxisIndex α) (AxisIndex (Fin Z.modes)) ℝ)
    (W : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hP : Pᵀ * W * P = stationCovMatrix C Z.ambient Z.ambient) :
    (P * Z.coefficient * Pᵀ * W).trace = stationMeanForm Q C := by
  calc
    _ = (Z.coefficient * (Pᵀ * W) * P).trace := by
      rw [← Matrix.trace_mul_comm P (Z.coefficient * (Pᵀ * W))]
      simp only [Matrix.mul_assoc]
    _ = (Z.coefficient * stationCovMatrix C Z.ambient Z.ambient).trace := by
      rw [Matrix.mul_assoc Z.coefficient, hP]
    _ = stationMeanForm Z C := by
      have h := station_contract_trace Z.coefficient (stationCovMatrix C Z.ambient Z.ambient)
      rw [hC.transpose] at h
      exact h.symm
    _ = _ := (stationMeanForm_chart Q Z hg hC).symm

end QG.Scalar.Measurements.Stations
