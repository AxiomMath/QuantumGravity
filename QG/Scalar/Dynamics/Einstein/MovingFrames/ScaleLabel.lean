import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! `sp:II:dy:extra-weight`. Weighted amplitude Taylor data at a moving strength. The
quadratic coefficient is half the second variation. Only the value and the two coefficients
need estimates uniform in L. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

structure ScaleLabel (L : ℕ → ℝ) (f : ℕ → Amp) : Prop where
  valid : ∀ᶠ n in atTop, Amplitude (f n) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (f n))
  size : ∀ j ε, 0 < (ε : ℝ) → ∀ᶠ n in atTop,
    normAmp (weightAmp (labelWeight j) (f n)) ≤ (L n)^ε

def ScaleLabelJet (L : ℕ → ℝ) (f : ℕ → ℝ → Amp) : Prop :=
  ScaleLabel L (fun n => f n 0) ∧
  ∃ (d e : ℕ → Amp) (r : ℕ → ℝ → Amp), ScaleLabel L d ∧ ScaleLabel L e ∧
    ∀ᶠ n in atTop,
      (∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r n t) ∧
        (∀ j, Amplitude (weightAmp (labelWeight j) (r n t))) ∧
        f n t =ᵐ[volume] f n 0 + t • d n + t^2 • e n + t^3 • r n t) ∧
      ∀ j, ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (r n t)) ≤ C

theorem ScaleLabelJet.valid {L : ℕ → ℝ} {f : ℕ → ℝ → Amp} (h : ScaleLabelJet L f) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (f n t) := by
  obtain ⟨hf,d,e,r,hd,he,hr⟩ := h
  filter_upwards [hf.valid,hd.valid,he.valid,hr] with n h₀ h₁ h₂ h₃
  filter_upwards [h₃.1] with t ht
  exact (amplitude_congr ht.2.2).mpr (amplitude_add (amplitude_add
    (amplitude_add h₀.1 (line_valid h₁.1 _)) (line_valid h₂.1 _)) (line_valid ht.1 _))

end QG.Scalar.Fields
