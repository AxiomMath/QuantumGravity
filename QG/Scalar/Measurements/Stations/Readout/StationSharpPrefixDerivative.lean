import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixCovariance

/-! Strong ordinary derivatives on the returned state. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Spectral QG.Boson
open QG.Canonical.StationFlags QG.Scalar.Fields
open private stationScaledOrbit stationLift_scaled_derivative stationLift_add_derivative
  stationLift_finset_derivative from QG.Scalar.Measurements.Stations.Readout.StationQuadrature
open private stationOrdinaryLift_op from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {w : Field x}
  {lab : Apparatus x} {ι : Type}

def stationPrefixOrbit (lab : Apparatus x) (f : Amp) (t : ℝ) : Op lab.H :=
  unitaryOp (stationScaledOrbit lab f t)

theorem stationPrefixOrbit_op (lab : Apparatus x) (f : Amp) (t : ℝ) :
    stationPrefixOrbit lab f t = lab.split.left.pull (unitaryOp (x.F.D ((Real.sqrt 2 * t) • f))) :=
  stationOrdinaryLift_op _ _ _

/-- Combine the exact residual and selected derivatives, with the Weyl
product phase included in the derivative of the sum. -/
theorem stationPrefix_derivative_combine (w : Field x) (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) {I : Finset ι} (g : AxisIndex ↥I → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    {f : Amp} (hf : Amplitude f) {v p : lab.H.E} (q : AxisIndex ↥I → lab.H.E)
    (hR : HasDerivAt (fun t => stationPrefixOrbit lab (stationReturnedResidual g f) t v)
      (Complex.I • p) 0)
    (hA : ∀ j, HasDerivAt (fun t => stationPrefixOrbit lab (g j) t v) (Complex.I • q j) 0) :
    HasDerivAt (fun t => stationPrefixOrbit lab f t v)
      (Complex.I • (p + ∑ j, stationReturnedCoeff g f j • q j)) 0 := by
  let b := stationReturnedCoeff g f
  have hValid (j : AxisIndex ↥I) : Amplitude (g j) := by
    rcases j with ⟨j,_|_⟩
    · exact (hg.1 j).1
    · exact (hg.1 j).2
  have hDeriv (j : AxisIndex ↥I) :
      HasDerivAt (fun t => stationScaledOrbit lab (b j • g j) t v) (Complex.I • (b j • q j)) 0 :=
    stationLift_scaled_derivative lab (hA j) (b j)
  obtain ⟨hSum, hD⟩ := stationLift_finset_derivative w S hS lab Finset.univ
    (fun j => b j • g j) (fun j => b j • q j) v (fun j _ => line_valid (hValid j) _)
    (fun j _ => hDeriv j)
  have h := stationLift_add_derivative w S hS lab
    (stationReturnedResidual_orthogonal g hg hf).1 hSum hR hD
  have hDec : stationReturnedResidual g f + ∑ j, b j • g j = f := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, stationReturnedResidual, b]
    have hSumEq : (∑ j : ↥I, (stationReturnedCoeff g f (j, true) • g (j, true) +
        stationReturnedCoeff g f (j, false) • g (j, false))) =
        ∑ j : ↥I, (stationReturnedCoeff g f (j, false) • g (j, false) +
        stationReturnedCoeff g f (j, true) • g (j, true)) :=
      Finset.sum_congr rfl fun _ _ => add_comm _ _
    rw [hSumEq, sub_add_cancel]
  rw [hDec] at h
  exact h

theorem stationPrefix_derivative_commute {f : Amp} {v p : lab.H.E}
    (U : Unitary lab.H lab.H)
    (hComm : ∀ t, Commute (stationPrefixOrbit lab f t) (unitaryOp U))
    (h : HasDerivAt (fun t => stationPrefixOrbit lab f t v) (Complex.I • p) 0) :
    HasDerivAt (fun t => stationPrefixOrbit lab f t (U v)) (Complex.I • U p) 0 := by
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => V (stationPrefixOrbit lab f t v)) (V (Complex.I • p)) 0 at hd
  rw [map_smul] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    DFunLike.congr_fun (hComm t).eq v)

theorem stationPrefixCentral_mean {G : Type} [Fintype G] {g : ℝ → AxisIndex G → Amp}
    (Q : Central (w := w) lab g)
    {B : AxisIndex ι → Op lab.H} {unused : Set ι}
    {v : lab.H.E} {C : Amp → Amp → ℝ} {d : ℝ}
    (M : StationPrefixMoments (stationPrefixOrbit lab) B unused v C d) :
    Q.mean v (∑ i, ∑ j, Q.coefficient i j * C (Q.ambient i) (Q.ambient j)) := by
  have hAmp (i : AxisIndex (Fin Q.modes)) : Amplitude (Q.ambient i) := by
    rcases i with ⟨i,_|_⟩
    · exact (Q.symplectic.1 i).1
    · exact (Q.symplectic.1 i).2
  refine ⟨fun i => M.field (Q.ambient i), fun i => ?_, ?_⟩
  · apply ((stationWave_stone (Q.field i)).2 _ _).mp
    apply (M.derivative _ (hAmp i)).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change (Q.field i).bounded (fun r => cis (t*r)) v = stationPrefixOrbit lab (Q.ambient i) t v
    rw [Q.weyl, stationPrefixOrbit_op]
  · simp only [M.covariance _ _ (hAmp _) (hAmp _)]

end QG.Scalar.Measurements.Stations
