import QG.Scalar.Integration.LocalTests.RegisteredHitDistances
import QG.Scalar.Fields.Newton.Profiles.NewtonColourForms

/-! The chosen position tests on the small band and the conversion gap pay the signed
colour forms on the actual four middle rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Scattering Fields
open RegisteredSplitting.ColourSeries
open Canonical.RadialDelay (Bump Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Choose the widths after the fixed-dyad estimates. The distances
also accommodate compact families fixed before the continuations.
Each installed orientation uses its own middle rows and the same
visible subtraction and position test. -/
theorem exists_newton_positions (c : Constants) (g : Bump) (W : Windows)
    (hW : TrialOnsets W) (visible j₀ : ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ i, Hidden c visible (K i) C) (hHidden : ∀ i, NewtonColourClips c (K i)) :
    let stage := fun j => W.stage (r j)
    ∀ᶠ first : ℕ in atTop, (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∀ A : Bool → Bool → ℕ → ℕ → Op completedHilbert,
      (∀ a i, Raw c visible first stage (K i) (A a i) C) →
      (∀ a i, NewtonColourClips c (A a i)) →
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ (modes : ℕ → Set HitLeg), (∀ j, IsCompact (modes j)) →
      ∀ (dim : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, 0 < ε j) →
    ∃ space species : ℕ → ℝ,
      (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
      ∀ (D D' : ℕ → ℝ), space ≤ D → species ≤ D' →
      let near := nearTest c g D
      let lastTest := speciesTest c g D'
      Position c first near ∧
      (∀ j, Captures c (nearBand_measurable c j) (near j) (modes j) (dim j) (r j) (ε j) ∧
        Captures c (speciesBand_measurable c j) (lastTest j) (modes j) (dim j) (r j) (ε j) ∧
        NewtonPositionTransfer c j (near j) (w j)) ∧
      ∀ (a : Bool) {s T B V}, FromRows c s visible first stage K (A a) near T C B V →
        ∀ i, ∀ᶠ d : ℝ in atTop, QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (K i) (A a i) near d := by
  intro stage
  filter_upwards [registeredConversionStarts c W hW.step visible j₀,
    eventually_ge_atTop (visible + 7)] with first onset late
  refine ⟨fun j hj => ⟨(onset j hj).1, (onset j hj).2.1⟩, ?_⟩
  intro A hRaw hClips
  obtain ⟨w, hw, forms⟩ := newton_colour_forms hC hK hRaw late
    (fun j hj => (onset j hj).2.2.2.2) hHidden hClips
  refine ⟨w, hw, ?_⟩
  intro modes hModes dim ε hε
  obtain ⟨space, species, hSpace, hSpecies, hAll⟩ :=
    exists_position_distances c g modes hModes dim ε w hε (fun j => (hw j).1)
  refine ⟨space, species, fun j => ⟨hSpace j, hSpecies j⟩, ?_⟩
  intro D D' hD hD' near lastTest
  have pos := nearTest_position c g D first
  have both := hAll D D' hD hD'
  exact ⟨pos, both, forms pos (Eventually.of_forall fun j => (both j).2.2)⟩

end QG.Scalar.Integration.RegisteredNearby
