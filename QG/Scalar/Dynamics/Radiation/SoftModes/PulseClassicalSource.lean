import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import QG.Scalar.Fields.Returns.Laws.FiniteClosingForces
import QG.Scalar.Fields.Returns.Laws.ScalarForceCoefficient
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Geometry.Flow.ReadingFirst
import QG.Scalar.Geometry.Dirichlet.SymplecticPair

/-! The exact bilinear reading of the canonical quadratic return, at
every signed duration, on freely transported annular probes. -/

noncomputable section
open Filter MeasureTheory
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Geometry Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private annularSource_cont annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private freePhaseSymbol freePhaseSymbol_ae speedSymbol_ae from QG.Scalar.Fields.Returns.Laws.FiniteClosingForces
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {z v : Label}

/-- A real Schwartz representative at the selected time. -/
def pulseFreeLabel (hz : Annular (amplitude c.hbar z)) (s : ℝ) : Label :=
  -cancelPulse c s z hz

theorem pulseFreeLabel_amplitude (hz : Annular (amplitude c.hbar z)) (s : ℝ) :
    amplitude c.hbar (pulseFreeLabel (c := c) hz s) = freeFlight s (amplitude c.hbar z) := by
  rw [pulseFreeLabel, amplitude_neg_label, cancelPulse_amplitude, neg_neg]

theorem pulseFreeLabel_annular (hz : Annular (amplitude c.hbar z)) (s : ℝ) :
    Annular (amplitude c.hbar (pulseFreeLabel (c := c) hz s)) := by
  rw [pulseFreeLabel_amplitude]
  simpa only [neg_neg] using annularNeg (cancelFlight_annular s hz)

private theorem pulse_speed_transport (T : ℝ) (p : Phase) :
    flightSpeed T p = phaseFreeFlight T (flightSpeed 0 p) := by
  funext i
  apply Lp.ext
  filter_upwards [freePhaseSymbol_ae T (flightSpeed 0 p) i, speedSymbol_ae 0 p i,
    speedSymbol_ae T p i] with k h₁ h₂ h₃
  simp only [h₁,h₂,h₃,freePhaseSymbol,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]

private theorem pulse_ell_transport (hv : Annular (amplitude c.hbar v))
    (T s : ℝ) {a : Amp} (ha : X 0 a) :
    ellPhase c (pulseFreeLabel (c := c) hv T) (phaseFreeFlight (T-s) (coordinates 0 a)) =
      2 * (pairAmp (toAmp c a) (amplitude c.hbar (pulseFreeLabel (c := c) hv s))).im := by
  have hE (b : Amp) : toAmp c (freeFlight (T-s) b) = freeFlight (T-s) (toAmp c b) := by
    funext k i
    simp only [toAmp,weightedAmp,Pi.smul_apply,freeFlight,Complex.real_smul]
    ring
  have ht : freeFlight T (amplitude c.hbar v) =
      freeFlight (T-s) (freeFlight s (amplitude c.hbar v)) := by
    rw [← freeFlight_add_time,show s + (T-s) = T by ring]
  rw [phaseFreeFlight_coordinates _ ha,ellPhase_coordinates _ _ (freeFlight_X _ ha),
    ell,← pair_toAmp_left,hE,pulseFreeLabel_amplitude,pulseFreeLabel_amplitude,ht,flight_pair]

private theorem pulse_read_source (e : Canonical.Background x)
    (hz : Annular (amplitude c.hbar z)) (hv : Annular (amplitude c.hbar v)) (T s : ℝ) :
    c.hbar * ellPhase c (pulseFreeLabel (c := c) hv T)
      ((2 : ℝ)⁻¹ • flightSpeed (T-s) (iteratedDeriv 2 (fun b : ℝ =>
        coordinates 2 (e.grad (b • freeFlight s (energyData c z)))) 0)) =
      cubicPair c (pulseFreeLabel (c := c) hz s) (pulseFreeLabel (c := c) hv s) := by
  let w := pulseFreeLabel (c := c) hz s
  let q := pulseFreeLabel (c := c) hv s
  have hw : energyData c w = freeFlight s (energyData c z) := by
    rw [energyData, pulseFreeLabel_amplitude, toEnergy_flight]
    rfl
  obtain ⟨a,ha,hA,hTest⟩ := initialClosingForce_of_cubic e w
  have hVel : (pairAmp (toAmp c (vectorField a)) (amplitude c.hbar q)).im =
      c.hbar⁻¹ * cubicPair c w q := by
    rw [← realFrame_pair_congr EventuallyEq.rfl (energy_toAmp_ae c q),
      toAmp_vectorField_pair_im,hTest]
  rw [← hw,pulse_speed_transport,← map_smul]
  change c.hbar * ellPhase c _ (phaseFreeFlight (T-s) (initialClosingForce e w)) = _
  rw [hA,map_smul,map_smul,smul_eq_mul,pulse_ell_transport hv T s (vectorField_X0 ha),
    hVel]
  change _ = cubicPair c w q
  field_simp [c.quantum.ne']

/-- The signed Duhamel integral on the actual canonical trajectory. Both
the test and the source are read in real Schwartz coordinates. -/
theorem pulse_return_cubicPair (e : Canonical.Background x)
    (hz : Annular (amplitude c.hbar z)) (T : ℝ) {r : Amp}
    (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (hv : Annular (amplitude c.hbar v)) :
    2 * c.hbar * (pairAmp r (freeFlight T (amplitude c.hbar v))).im =
      ∫ s in (0:ℝ)..T, cubicPair c (pulseFreeLabel (c := c) hz s) (pulseFreeLabel (c := c) hv s) := by
  let L := c.hbar • ellPhase c (pulseFreeLabel (c := c) hv T)
  have hL : 2 * c.hbar * (pairAmp r (freeFlight T (amplitude c.hbar v))).im =
      L (coordinates 0 (toEnergy c r)) := by
    dsimp only [L]
    rw [smul_apply,smul_eq_mul,ellPhase_coordinates _ _ (hr.2.1 0),
      ell,← pair_toAmp_left,realFrame_pair_congr (toAmp_toEnergy c r) EventuallyEq.rfl,
      pulseFreeLabel_amplitude]
    ring
  obtain ⟨G,hG,hEq,hId⟩ := vacuum_gradient_extension e
  have hInt := (annularSource_cont hz G T).intervalIntegrable (μ := volume) 0 T
  rw [hL,closingPulse_returnWave_coefficient e hG hEq hId _ _ _ hr,
    map_smul,← L.intervalIntegral_comp_comm hInt,← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← map_smul,vacuumGradientSecond_eq_ray e hG hEq
    (freeFlight_X s (Canonical.CarrierLabels.smoothLabels c z 2))]
  exact pulse_read_source e hz hv T s

end QG.Scalar.Dynamics.Radiation
