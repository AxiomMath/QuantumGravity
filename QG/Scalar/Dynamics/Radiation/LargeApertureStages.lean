import QG.Scalar.Dynamics.Einstein.ApertureTrial
import QG.Scalar.Fields.Newton.Readings.HighTrialRow

/-! The ordered rows and their controls at the installed aperture. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel Recognition Scattering Fields Canonical Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {ϑ : LogMass.Cutoff} {V : CellReserve.Data x M ϑ}
    {a C₀ : ℝ} {m : ℕ} {b L : ℕ → ℝ}

/-- Both spectral decisions use these stage words on the installed region. -/
structure Stages {W : Windows} (A : CellRegion.Data x W a m)
    (b L : ℕ → ℝ) (C₀ : ℝ) where
  schedule : Einstein.ApertureSchedule c a b L C₀ W m A.profiles
  b₀ : ℝ
  positive : 0 < b₀
  first : ℕ
  start : 3 ≤ first
  lower : ∀ j ≥ first, 0 < b j
  upper : ∀ j ≥ first, b j ≤ (j : ℝ)^18
  widths : ∀ j ≥ first, 0 < L j
  words : ∀ j : {j : ℕ // first ≤ j},
    TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ (c.mass/4800) (start.trans j.property)
      (lower j j.property) (upper j j.property) (widths j j.property) (trialOrderedEinsteinTerms c j)
  paid : ∀ r ≥ scale m, ∃ hj : first ≤ W.stage r,
    let j := ⟨W.stage r,hj⟩
    (words j).onset ≤ r ∧
      trialOrderedGramCutWidth c j 1 (words j).saturation (words j).slack (j.val ^ 4) ≤ r ∧
      Real.exp ((j.val : ℝ)^4) ≤ r
  cone : ∀ r ≥ scale m, coneWidthPrice A.profiles (W.stage r) ≤ r

namespace Stages

theorem step {W : Windows} {A : CellRegion.Data x W a m} {b L : ℕ → ℝ} {C₀ : ℝ}
    (P : Stages A b L C₀) : A.profiles.step = trialProfiles.step :=
  P.schedule.step

theorem turn {W : Windows} {A : CellRegion.Data x W a m} {b L : ℕ → ℝ} {C₀ : ℝ}
    (P : Stages A b L C₀) : A.profiles.turn = trialProfiles.turn :=
  P.schedule.turn

theorem lambda {W : Windows} {A : CellRegion.Data x W a m} {b L : ℕ → ℝ} {C₀ : ℝ}
    (P : Stages A b L C₀) : A.profiles.lambda = trialProfiles.lambda :=
  P.schedule.lambda

variable {W : Windows} {A : CellRegion.Data x W a m}

theorem onset (P : Stages A b L C₀) (i : ℕ) (hi : m ≤ i) :
    ∃ hj : P.first ≤ W.stage (scale i), (P.words ⟨W.stage (scale i),hj⟩).onset ≤ scale i :=
  (P.paid _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)).imp fun _ h => h.1

variable (d : Design c M) {A : CellRegion.Data x d.windows a m}

/-- The shell operator with its two exterior factors on the selected dyad. -/
def rows (P : Stages A b L C₀) (i : ℕ) : Op x.H :=
  if m ≤ i then trialOrderedGramShell x (trialOrderedExteriorTaper_measurable d.windows i) d A i
    (trialOrderedGramDyadic x d A b L (trialOrderedEinsteinTerms c) P.start P.lower P.upper
      P.widths P.words P.onset i) else 0

end Stages

def Stages.controls {W : Windows} {A : CellRegion.Data x W a m}
    (P : Stages A b L C₀) : Prop :=
  ∀ j, (P.words j).controls

theorem Stages.controls.b₀_eq {W : Windows} {A : CellRegion.Data x W a m}
    {P : Stages A b L C₀} (hP : P.controls) :
    P.b₀ = c.mass ^ 3 / 230400 := by
  rw [(hP ⟨P.first,le_rfl⟩).1.2]
  ring

section Angular

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : Stages A (fun j => b j) ℓ C₀)

/-- The angular price tests the installed saturation polynomial and width. -/
def Angular : Prop :=
  ∀ j : {j : ℕ // P.first ≤ j},
    HighAngularPrice c a (P.start.trans j.property) (P.lower j j.property)
      (P.upper j j.property) (P.widths j j.property) (P.words j).saturation (A.profiles.epsilon j)

end Angular

/-- Recover the stage data and both decisions from the aperture of this fit. -/
theorem aperture_stages {d : Design c M} {fit : UpperClock.Fit d V}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ} (h : Einstein.ApertureTrial fit b ℓ C)
    (chosen : fit.region.profiles = Einstein.selectedAperture c V.blocks.a (fun j => b j) ℓ C) :
    ∃ (P : Stages fit.region (fun j => b j) ℓ C)
      (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*V.blocks.a) (24*(c.mass/4800)/c.mass))
      (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) fit.region G),
      fit.flat = T.joint ∧ P.controls ∧ Angular d P := by
  have schedule := h.schedule chosen
  obtain ⟨_,_,_,_,b₀,hb₀,J,hJ,hb,hbj,hℓ,T,hCtrl,hPaid,_,G,R,hFlat⟩ := h
  let P : Stages fit.region (fun j => b j) ℓ C :=
    ⟨schedule,b₀,hb₀,J,hJ,hb,hbj,hℓ,T,
      fun r hr => (hPaid r hr).imp fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩,
      fun r hr => (hPaid r hr).choose_spec.2.2.2⟩
  exact ⟨P,G,R,hFlat,fun j => (hCtrl j).1,fun j => (hCtrl j).2⟩

end QG.Scalar.Dynamics.Radiation.Aperture
