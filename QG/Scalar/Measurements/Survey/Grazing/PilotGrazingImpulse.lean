import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative
import QG.Scalar.Measurements.Survey.Estimation.StationForceContinuous

/-! The signed grazing impulse on the registered prior. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotGrazingCenterDerivative (grazing_word_primitive)
open QG.Scalar.Laboratory.PilotGrazingPhaseHessian (grazing_pulse_mass)

set_option autoImplicit false

/-- The balanced endpoint pulses cancel a common returned amplitude in the
physical norm, with a factor of two from the total variation of the pulse. -/
theorem pilotGrazingImpulse {c : Constants} {x : Realized c} {w : Field x}
    {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes}
    {N : ℕ} {L C : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}
    (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (T : PilotPlan w P N L C) (β : P.box)
    (i : Fin 6) (r : Record) (hp : pairedFlight S T i r)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E)
    {ε : ℝ} (hε : 0 ≤ ε) (f : Amp) (hf : Amplitude f) :
    let a := T.arms i r
    let g := returnedAxis S P a β.val
    (∀ t, a.h t ≠ 0 → normAmp (g t - f) ≤ ε) → impulseBound g a.h (2*ε) := by
  intro a g hClose
  have hg (t : ℝ) : Amplitude (g t) :=
    Geometry.DifferenceProof.mapValid (S [(P.z β.val,t)]).continuous.2 (a.valid.2.2 t)
  let G := stationForceVector g a.h
  have hG : Continuous G := stationForceContinuous hΦ T β i r hp
  have hSupport : IntegrableOn G (Icc a.start a.stop) := hG.continuousOn.integrableOn_Icc
  have hIntG : Integrable G := hSupport.integrable_of_forall_notMem_eq_zero fun t ht => by
    have hz : a.h t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (a.valid.2.1 h))
    simp [G, stationForceVector, hz]
  obtain ⟨hPulse, hMass⟩ := grazing_pulse_mass i r site
  have hZero : (∫ t, a.h t) = 0 := (grazing_word_primitive i r site).1
  let H (t : ℝ) := (a.h t : ℂ) • ampLp f
  have hIntH : Integrable H := hPulse.ofReal.smul_const (ampLp f)
  have hCancel : (∫ t, H t) = 0 := by
    simp only [H, integral_smul_const, integral_complex_ofReal, hZero, Complex.ofReal_zero, zero_smul]
  have hSub : (∫ t, G t) = ∫ t, (a.h t : ℂ) • ampLp (g t - f) := by
    calc
      _ = (∫ t, G t) - ∫ t, H t := by rw [hCancel, sub_zero]
      _ = ∫ t, G t - H t := (integral_sub hIntG hIntH).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun t => by
        simp only [G, H, stationForceVector, ampLp_sub (hg t) hf, smul_sub])
  obtain ⟨hPath, hStop, _⟩ := stationForceIntegral g a.h a.forward.le hg a.valid.2.1 hG
  let d := frameRep (stationForcePrefix g a.h a.start a.stop)
  have hd : Amplitude d := (hPath a.stop).1
  have hdIntegral : ampLp d = ∫ t, G t := (hPath a.stop).2.1.trans hStop
  refine ⟨hg, hIntG, d, hd, hdIntegral, ?_⟩
  rw [← ampLp_norm hd, hdIntegral, hSub]
  calc
    _ ≤ ∫ t, ‖a.h t‖ * ε := by
      apply norm_integral_le_of_norm_le (hPulse.norm.mul_const ε)
      refine Eventually.of_forall fun t => ?_
      change ‖(a.h t : ℂ) • ampLp (g t - f)‖ ≤ ‖a.h t‖ * ε
      by_cases ht : a.h t = 0
      · simp [ht]
      · rw [norm_smul, Complex.norm_real, ampLp_norm (amplitude_sub (hg t) hf)]
        exact mul_le_mul_of_nonneg_left (hClose t ht) (norm_nonneg _)
    _ ≤ 2*ε := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hMass hε

end QG.Scalar.Measurements.Stations
