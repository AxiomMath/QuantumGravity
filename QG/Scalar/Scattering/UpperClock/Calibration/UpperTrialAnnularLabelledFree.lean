import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

/-! The annular restriction keeps the literal free phase of the full
occupation, including the momenta outside the active annulus. -/

noncomputable section
open Filter MeasureTheory QG.Recognition

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

variable {c : Constants} (x : Realized c) {V : Set Space3}
variable (hV : MeasurableSet V) (p q : ℕ)

theorem trialAnnularFockLabelledInput_free_ae (t : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂trialAnnularMeasure V p q, ∀ d,
      trialAnnularFockLabelledInput x.F hV p q (x.F.free t v) z d =
        forward c.hbar t (freeTotal c.hbar (Fin.append z.1 z.2)).1 *
          trialAnnularFockLabelledInput x.F hV p q v z d := by
  simp only [trialAnnularFockLabelledInput_apply]
  have he := ae_trialAnnularAppend hV p q (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (p+q) v)
  filter_upwards [trialAnnularInput_ae_all (V := V) x.F p q (x.F.free t v),
    trialAnnularInput_ae_all (V := V) x.F p q v, he] with z h₁ h₂ h₃ d
  rw [h₁, h₂]
  change x.F.wave (p+q) (x.F.free t v) (Fin.append z.1 z.2) = _ at h₃
  simp only [trialAnnularRestrict, h₃, Pi.smul_apply, smul_eq_mul]
  ac_rfl

end QG.Scalar.Scattering
