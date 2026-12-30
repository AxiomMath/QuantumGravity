import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSum
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Annular labels and the canonical pulse limit on a sequence of scales. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes

set_option autoImplicit false

theorem broad_share_annular_limit {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {B : Shear c} {e : Canonical.Background (base c)} {L : ℕ → ℝ}
    (hC : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hL : Tendsto L atTop atTop) (T : ℝ) {u : Amp} (hu : Annular u) :
    ∃ (z : Label) (hz : Annular (amplitude c.hbar z)) (p : Amp),
      amplitude c.hbar z = u ∧ Canonical.ReturnWave e (closingPulse c T z hz) p ∧
      BroadCoefficientError c (fun n =>
        toEnergy c p - pulseCoefficient w completedSectors (newtonCubicContact C w) B T u (L n)) := by
  obtain ⟨z, he⟩ := annularAmplitude_exists_label c.quantum hu (score_screen hu)
  have hz : Annular (amplitude c.hbar z) := he.symm ▸ hu
  obtain ⟨p, hp⟩ := returnWave_of_closing e _ (closingPulse_closing c T z hz)
  refine ⟨z, hz, p, he, hp, ?_⟩
  intro m
  obtain ⟨hValid, hLimit⟩ := hC T z hz hp m
  simp only [he] at hValid hLimit
  exact ⟨hL.eventually hValid, hLimit.comp hL⟩

end QG.Scalar.Dynamics.Radiation
