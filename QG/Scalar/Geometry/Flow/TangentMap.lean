import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! A single amplitude representative of each directional derivative. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048

variable {c : Constants}

/-- Select a smooth amplitude representing the directional derivatives in
all weighted coordinates whenever they have a common representative. -/
def tangent (F : EinsteinFlow c) (y w : Amp) (t : ℝ) : Amp := by
  classical
  exact if h : ∃ z, SmoothEnergy z ∧ ∀ m,
    HasDerivAt (fun a : ℝ => coordinates m (F.flow (y + a • w) t)) (coordinates m z) 0
    then h.choose else 0

/-- All smooth representatives of the same directional derivatives agree
almost everywhere with the chosen tangent. -/
theorem tangent_spec (F : EinsteinFlow c) {y w v : Amp} {t : ℝ} (hv : SmoothEnergy v)
    (h : ∀ m, HasDerivAt (fun a : ℝ => coordinates m (F.flow (y + a • w) t)) (coordinates m v) 0) :
    SmoothEnergy (F.tangent y w t) ∧ F.tangent y w t =ᵐ[volume] v := by
  classical
  have hs : ∃ z, SmoothEnergy z ∧ ∀ m,
      HasDerivAt (fun a : ℝ => coordinates m (F.flow (y + a • w) t)) (coordinates m z) 0 := ⟨v, hv, h⟩
  rw [tangent, dite_eq_left hs]
  obtain ⟨hz, hd⟩ := hs.choose_spec
  exact ⟨hz, SmallBranch.ae_eq_of_coordinates_eq (hz 2) (hv 2) ((hd 2).unique (h 2))⟩

end QG.Scalar.Geometry.EinsteinFlow
