import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayHidden

/-! Spectral tests on the common hidden subtraction. The count
cut may constrain the exterior as well as the hidden factor. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

/-- Above the hidden cut the visible energy and every higher
frequency ceiling are preserved on this row. -/
def NewtonRaySpectators (c : Constants) (visible : ℕ)
    (K : ℕ → ℕ → Op completedHilbert) : Prop :=
  ∀ i ≥ visible, ∀ n,
    (∀ {S : Set ℝ}, MeasurableSet S → Commute (K n i)
      (((rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹).spectral completedSectors).P S)) ∧
    (∀ {a : ℝ}, (r i ^ 4)⁻¹ ≤ a → ∀ {v : completedHilbert.E},
      (∀ m, ∀ᵐ u ∂volume, completedSectors.wave m v u ≠ 0 → ∀ j, frequency c (u j) ≤ a) →
      ∀ m, ∀ᵐ u ∂volume, completedSectors.wave m (K n i v) u ≠ 0 →
        ∀ j, frequency c (u j) ≤ a)

/-- A full band lift supplies the two spectral tests. -/
theorem newton_ray_spectators_lift (c : Constants) (visible : ℕ)
    (K : ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})) :
    NewtonRaySpectators c visible (hiddenLift c K) :=
  fun i _ n => newton_ray_hidden c K n i

end QG.Scalar.Laboratory
