import QG.Scalar.Geometry.Radial.Evolution.RadialLinearWeighted
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileTime

/-! The actual time-weight coefficient and strong profile product rule
feed the selected-rate inverse estimate. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem strong_readout_eq (i : RadialEnergySlotSix) (F : Phase) :
    radialRawProfileSixCLM i F = radialLinearSlot F i := by
  rcases i with ⟨⟨l,c⟩,a⟩
  cases a <;> rfl

theorem radial_linear_profile_time_of_phase (A : Canonical.BH.Continuation g J)
    (d T : ℝ) (w : ℝ → Amp) (F : ℝ → Phase)
    (hSmooth : ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)))
    (hFree : ∀ s ∈ Icc (-T) T,
      HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F s) s) :
    RadialLinearProfileTime A d T w F := by
  obtain ⟨U, V, hUV⟩ := radial_symmetrized_profiles_strong_time A d T w F hSmooth hFree
  exact ⟨U, V, fun s hs i => by simpa only [strong_readout_eq] using hUV s hs i⟩

/-- A strong completed-phase derivative and its selected order-zero
readings on each original quadrature yield the uniform inverse price.
The centre's time coefficient and the weighted path follow from the
checked temporal estimates and the strong product rule. -/
theorem compact_inverse_prior_orderSix_of_selected_phase_rates
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hCover : ∀ a ∈ K, |a - p.date| ≤ T)
    (hRate : ∀ j : Fin (p.count n), ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
      let w (s : ℝ) := (A.tangent (p.date+s) p.date).inverse f
      ∃ F : ℝ → Phase, ∀ s ∈ Icc (-T) T,
        HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F s) s ∧
        ∃ r : SelectedScalarDirection A (Icc (p.date-T) (p.date+T)) C,
          r.t = p.date+s ∧ r.w = toEnergy units (w s) ∧ RadialSelectedPhaseRate r (F s)) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ B ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ B := by
  obtain ⟨E, hE, hTime⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A
    (K := Icc (p.date-T) (p.date+T)) isCompact_Icc
  apply compact_inverse_prior_orderSix_of_selected_rates A p n hT hC hE hCover
    (fun t ht i => hTime t ht i.1.2 i.2)
  intro j f hf
  obtain ⟨F, hF⟩ := hRate j f hf
  refine ⟨F, radial_linear_profile_time_of_phase A p.date T _ F ?_ (fun s hs => (hF s hs).1),
    fun s hs => (hF s hs).2⟩
  intro s hs
  obtain ⟨r, _, hr, _⟩ := (hF s hs).2
  rw [← hr]
  exact r.hw

end QG.Scalar.Geometry.Dirichlet
