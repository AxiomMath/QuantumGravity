import QG.Scalar.Dynamics.Radiation.Trials.BroadResponseRay
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseShear
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseDrift
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! The physical quadratic source in the free frame and the two endpoint shears.
`sp:II:dy:shares`, the high contribution and composition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Laboratory (newtonPoint newton_point_eq newton_point_derivative newton_energy_label
  newton_free_flight_hasDerivAt)
open private flightTwo flightSpeed_continuous from QG.Scalar.Fields.Peierls.WaitSecondVariation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The jet is evaluated in the strong domain, so the subsequent
order-zero velocity is continuous over the signed time interval. -/
theorem broad_response_continuous (c : Constants) {x : Amp} (hx : SmoothEnergy x) :
    Continuous (fun s => broadResponseJet c (newtonPoint (freeFlight s x))) := by
  let H := iteratedFDeriv ℝ 2 (trialEinsteinPhysicalGradient c).gradient 0
  have hp : Continuous (fun s => newtonPoint (freeFlight s x)) :=
    continuous_iff_continuousAt.2 fun s =>
      (newton_point_derivative (newton_free_flight_hasDerivAt hx 2 s)).continuousAt
  exact (H.cont.comp (continuous_pi fun _ => hp)).const_smul ((2:ℝ)⁻¹)

/-- Conjugacy of the cubic Hamiltonian identifies the limiting time
integral, including the sign of the inverse shear at the final date. -/
theorem broad_response_source {c : Constants} {X : Realized c} (e : Canonical.Background X)
    {u : Amp} (hu : Amplitude u) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (T : ℝ) :
    Tendsto (fun l => responseFlightSource e u T - responseDriftPart c l u T) atTop
      (𝓝 (∫ s in (0:ℝ)..T, flightSpeed (T-s)
        (broadResponseJet c (newtonPoint (freeFlight s (toEnergy c u))) : Phase))) := by
  let x := toEnergy c u
  let p (s : ℝ) := coordinates 2 (freeFlight s x)
  let B := trialEinsteinStrongShear c
  let A := trialEinsteinStrongAdjoint c
  let J (s : ℝ) := flightSpeed (T-s) (broadResponseJet c (newtonPoint (freeFlight s x)) : Phase)
  let D (s : ℝ) := -(flightSpeed (T-s) (B (p s) (p s) + A (p s) (p s)))
  have hx : SmoothEnergy x := fun m => (newton_energy_label c m hu (hw (m+1))).1
  have hp : Continuous p := continuous_iff_continuousAt.2 fun s =>
    (newton_free_flight_hasDerivAt hx 2 s).continuousAt
  have hF : Continuous (fun s => flightSpeed (T-s)) :=
    flightSpeed_continuous.comp (continuous_const.sub continuous_id)
  have hJ : Continuous J := hF.clm_apply
    (continuous_subtype_val.comp (broad_response_continuous c hx))
  have hD : Continuous D := (hF.clm_apply
    (((B.continuous.comp hp).clm_apply hp).add ((A.continuous.comp hp).clm_apply hp))).neg
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => broad_response_shear (c := c) hx T s) (hD.intervalIntegrable 0 T)
  have hRay (s : ℝ) :
      (2:ℝ)⁻¹ • flightSpeed (T-s)
        (iteratedDeriv 2 (fun b : ℝ => coordinates 2 (e.grad (b • freeFlight s x))) 0) =
        J s - D s := by
    have hy := freeFlight_X s (hx 2)
    dsimp only [J,D,p,B,A]
    rw [newton_point_eq hy,broad_response_ray e hy,map_sub,map_smul,sub_neg_eq_add,
      sub_add_cancel]
  have hSource : responseFlightSource e u T = (∫ s in (0:ℝ)..T, J s) +
      (flightTwo T (B (p 0) (p 0)) - flightTwo 0 (B (p T) (p T))) := by
    unfold responseFlightSource
    rw [← intervalIntegral.integral_smul]
    refine (intervalIntegral.integral_congr fun s _ => hRay s).trans ?_
    change (∫ s in (0:ℝ)..T, J s - D s) = _
    rw [intervalIntegral.integral_sub (hJ.intervalIntegrable _ _) (hD.intervalIntegrable _ _),
      hInt,sub_self,sub_zero]
    dsimp only [B,p]
    abel
  change Tendsto _ atTop (𝓝 (∫ s in (0:ℝ)..T, J s))
  rw [← sub_eq_of_eq_add hSource]
  exact tendsto_const_nhds.sub (broad_response_drift (c := c) hu hw T)

end QG.Scalar.Dynamics.Radiation
