import QG.Scalar.Dynamics.Radiation.SoftModes.PulseBracketFlight
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseClassicalPolar

/-! Identification of the signed pulse jet with the canonical return
wave, on the physical schedule and with all weighted limits. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Scalar.Integration.RegisteredSplitting QG.Geometry
open private annularSum annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private flight_add from QG.Scalar.Fields.Returns.Laws.ClosingConcatenation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

theorem pulse_return_flight (e : Canonical.Background x) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) {r : Amp}
    (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (v : Label) (hv : Annular (amplitude c.hbar v)) :
    2*c.hbar*(pairAmp r (freeFlight T (amplitude c.hbar v))).im =
      pulsePolar (pulseCubicFlight c T (fun _ => 1) (fun _ => 1))
        (amplitude c.hbar z) (amplitude c.hbar v) := by
  let V := pulseFreeLabel (c := c) hv
  let Z := pulseFreeLabel (c := c) hz
  let f := amplitude c.hbar v
  let a := amplitude c.hbar z
  have hV (s : ℝ) : amplitude c.hbar (V s) = freeFlight s f := pulseFreeLabel_amplitude hv s
  have hZ (s : ℝ) : amplitude c.hbar (Z s) = freeFlight s a := pulseFreeLabel_amplitude hz s
  have ha : Annular (f - a) := by
    rw [sub_eq_add_neg]
    exact annularSum hv (annularNeg hz)
  obtain ⟨hi,hc⟩ := pulse_cubicEnergy_flight c hv V hV T
  obtain ⟨hi₁,hc₁⟩ := pulse_cubicEnergy_flight c (annularSum hv hz)
    (fun s => V s + Z s) (by intro s; rw [amplitude_add_label,hV,hZ,flight_add]) T
  obtain ⟨hi₂,hc₂⟩ := pulse_cubicEnergy_flight c ha
    (fun s => V s - Z s) (by
      intro s
      rw [amplitude_sub_label,hV,hZ]
      funext k i
      simp only [freeFlight,Pi.sub_apply,mul_sub]) T
  rw [pulse_return_cubicPair e hz T hr hv]
  change (∫ s in (0:ℝ)..T, cubicPair c (Z s) (V s)) = _
  simp_rw [pulse_cubicPair_polar x.Q.cutoff.chart]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (hi₁.add hi₂) (hi.const_mul 2),intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul,hc₁,hc₂,hc]
  rfl

/-- No assumption on the quadratic coefficient is needed. The pulse
uses the same background, contact rows and signed classical return as
the spectral and outgoing comparisons. -/
theorem pulseCoefficientLimit (p : Packets x) {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    {N : ℕ} {P : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {B : ℕ → Op x.H} {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (e : Canonical.Background x) :
    PulseCoefficientLimit e w S B (lateShear c) :=
  pulseCoefficientLimit_of_flight p hF hw hB e (pulse_return_flight e)

end QG.Scalar.Dynamics.Radiation