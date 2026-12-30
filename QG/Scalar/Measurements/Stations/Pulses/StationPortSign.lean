import QG.Scalar.Measurements.Stations.Pulses.StationPortContraction
import QG.Scalar.Measurements.Stations.Writing.StationWriterMeans

/-! The whole outgoing mean, in physical returned amplitudes.
The residual covariance vanishes in the contraction. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {w : Field x} {ref : Apparatus x}
    {ι : Type} {F : ℝ → AxisIndex ι → Amp}

/-- The scaled time derivative in the ambient representation used by
the actual central quadratic. -/
def stationVelocity (Q : Central (w := w) ref F) (j : AxisIndex ι) : Amp :=
  ∑ i, Q.velocity i j • Q.ambient i

theorem stationVelocity_valid (Q : Central (w := w) ref F) (j : AxisIndex ι) :
    Amplitude (stationVelocity Q j) := (Q.derivative j).1

theorem stationVelocity_skew [Fintype ι] (Q : Central (w := w) ref F)
    (hF : Shift (fun i => F 0 (i,false)) (fun i => F 0 (i,true))) :
    Q.position.transpose * symplecticMatrix (Fin Q.modes) * Q.velocity =
      stationSkew (F 0) (stationVelocity Q) := by
  rw [(stationSkew_coordinates Q.symplectic hF Q.position Q.central).1]
  exact (stationPair_mul (stationAxis_valid Q.symplectic) (stationAxis_valid hF) Q.velocity
    (fun _ => EventuallyEq.rfl)).2

variable {N : ℕ} {k : Scale N} {I : Finset k.Ports} {G : ℝ → AxisIndex ↥I → Amp}

theorem stationAfterMean_eq (Q : Central (w := w) ref G)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true))) :
    stationAfterMean Q = -((2*(k.level : ℝ)+1)/4) *
      ∑ j, 2 * (pairAmp (G 0 j) (stationVelocity Q j)).im := by
  let B := stationQuadraticMatrix Q.position Q.velocity
  let r i := stationReturnedResidual (G 0) (Q.ambient i)
  let X := symplecticAdjoint Q.position
  let d := 2*(k.level : ℝ)+1
  have h : stationAfterMean Q =
      (∑ i, ∑ j, B i j * stationCov r r i j) +
      d * ∑ i, ∑ j, B i j * ∑ l, X l i * X l j := by
    simp only [stationAfterMean,stationSharpCovariance,stationReturnedCoeff_matrix
      Q.symplectic hG Q.position Q.central, mul_add, Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [B,X,d,Central.coefficient,stationQuadraticMatrix]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, station_contract_trace, stationCov_transpose, station_residual_trace
    Q.symplectic hG Q.position Q.velocity Q.central, zero_add, station_contract_gram,
    station_port_trace _ _ (stationSkew_coordinates Q.symplectic hG Q.position Q.central).2,
    stationVelocity_skew Q hG]
  simp only [Matrix.trace,Matrix.diag_apply,stationSkew,d]
  ring

end QG.Scalar.Measurements.Stations
