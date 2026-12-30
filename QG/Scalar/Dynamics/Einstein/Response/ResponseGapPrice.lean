import QG.Scalar.Dynamics.Einstein.Response.ResponsePlaneIntegral
import QG.Scalar.Dynamics.Einstein.Response.ResponseGapDual
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapPlane
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

/-! `sp:II:dy:brackets`. Move the energy weight to the flown test. The bound sees only the
cancelled signed flight density. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private pair_toEnergy_left annular_toEnergy from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c}

theorem response_gap_price (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (T : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ (I : Finset ℕ) {l : ℝ}, 1 ≤ l →
      ∀ {f g h : Amp}, Amplitude f → Amplitude g →
        Amplitude (weightAmp (labelWeight 4) f) → Amplitude (weightAmp (labelWeight 4) g) →
        Annular h →
      let B := broadJetVelocity C w I l
      let F (u : Amp) := toEnergy c (freeFlight T (B u) - B (freeFlight T u))
      let M (u : Amp) := normAmp (weightAmp (labelWeight 4) u)
      |(pairAmp (F f) h).im - (pairAmp (F g) h).im| ≤ K * (M f + M g) * M (f-g) * normAmp h := by
  obtain ⟨K,hK,hB⟩ := QG.Scalar.Dynamics.Einstein.ResponsePlane.integral_difference c
    (pulsePlaneExpansion_gapFlight c T)
  refine ⟨K/c.hbar,div_nonneg hK c.quantum.le,?_⟩
  intro I l hl f g h hf hg hf₄ hg₄ hh B F M
  let v := freeFlight (-T) h
  have hv := freeFlight_valid (-T) hh.1
  have hvE : Amplitude (toEnergy c v) := by
    unfold v
    rw [toEnergy_flight]
    exact freeFlight_valid _ (annular_toEnergy c hh).1
  have he : freeFlight T (toEnergy c v) = toEnergy c h := by
    unfold v
    rw [toEnergy_flight, ← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  let χ := responseGapMask (lateShear c).cut (datedGapCut c W j₀ w.d) l I
  let P (u : Amp) (p : Space3 × Space3) :=
    (χ p : ℂ) * pulsePlanePolar (pulseGapFlight c T) u (toEnergy c v) p
  have hPair {u : Amp} (hu : Amplitude u) :
      Integrable (P u) ∧ c.hbar * (pairAmp (F u) h).im = (∫ p, P u p).re := by
    obtain ⟨hi,hp⟩ := response_gap_dual C hw I hl T hu hvE
    refine ⟨hi,?_⟩
    unfold F
    rw [pair_toEnergy_left, ← he]
    rw [mul_assoc] at hp
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hp
  obtain ⟨hi₁,h₁⟩ := hPair hf
  obtain ⟨hi₂,h₂⟩ := hPair hg
  have hCost := hB χ (response_gap_mask _ _ _ _).2 hf₄ hg₄ hv
  rw [show normAmp v = normAmp h from normAmp_flight _ _] at hCost
  have hCost' : ‖(∫ p, P f p) - (∫ p, P g p)‖ ≤ K * (M f + M g) * M (f-g) * normAmp h := by
    rw [← integral_sub hi₁ hi₂]
    simpa only [P, mul_sub] using hCost
  apply le_of_mul_le_mul_left _ c.quantum
  rw [← abs_of_pos c.quantum, ← abs_mul, mul_sub, h₁, h₂, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hCost'.trans_eq ?_)
  rw [abs_of_pos c.quantum]
  have hpos := c.quantum
  field_simp

end QG.Scalar.Fields
