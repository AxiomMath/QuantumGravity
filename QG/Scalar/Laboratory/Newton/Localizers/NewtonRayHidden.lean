import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! The hidden Newton row leaves the visible energy and soft support intact. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (outerHiddenBand_measurable)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

/-- A hidden lift commutes with all measurable events of the visible energy
at its split and preserves frequency ceilings at or above the split. -/
theorem newton_ray_hidden (c : Constants)
    (K : ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹}))
    (n i : ℕ) :
    (∀ {S : Set ℝ}, MeasurableSet S → Commute (hiddenLift c K n i)
      (((rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹).spectral completedSectors).P S)) ∧
    (∀ {a : ℝ}, (r i ^ 4)⁻¹ ≤ a → ∀ {v : completedHilbert.E},
      (∀ m, ∀ᵐ u ∂volume, completedSectors.wave m v u ≠ 0 → ∀ j, frequency c (u j) ≤ a) →
      ∀ m, ∀ᵐ u ∂volume, completedSectors.wave m (hiddenLift c K n i v) u ≠ 0 →
        ∀ j, frequency c (u j) ≤ a) := by
  let V := {p : Space3 | frequency c p < (r i ^ 4)⁻¹}
  have hV : MeasurableSet V := outerHiddenBand_measurable c i
  constructor
  · intro S hS
    let A := rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹
    let P := (A.spectral completedSectors).P S
    let T := bandLift c hV (K n i)
    have hRead {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m) (u : Shell m)
        (hLeft : ∀ j, u (e (Sum.inl j)) ∈ Vᶜ) (hRight : ∀ j, u (e (Sum.inr j)) ∈ V) :
        A.value m u = A.value a (u ∘ e ∘ Sum.inl) := by
      change rareReturn_outerVisibleEnergy c (r i ^ 4)⁻¹ u =
        rareReturn_outerVisibleEnergy c (r i ^ 4)⁻¹ (u ∘ e ∘ Sum.inl)
      have hZero : rareReturn_outerVisibleEnergy c (r i ^ 4)⁻¹ (u ∘ e ∘ Sum.inr) = 0 := by
        unfold rareReturn_outerVisibleEnergy
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (not_le_of_gt
          (show frequency c (u (e (Sum.inr j))) < (r i ^ 4)⁻¹ from hRight j))
      rw [outerVisibleEnergy_split e u c (le_refl i) hLeft, hZero, add_zero]
      unfold Body.energy rareReturn_outerVisibleEnergy
      symm
      exact Finset.sum_congr rfl fun j _ => ite_eq_left
        (le_of_not_gt (show ¬ frequency c (u (e (Sum.inl j))) < (r i ^ 4)⁻¹ from hLeft j))
    change T.comp P = P.comp T
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
    rintro _ ⟨v, w, hv, hw, rfl⟩
    obtain ⟨hz, hLift⟩ := bandLift_join hV (K n i) hv hw
    obtain ⟨hzProjected, hLiftProjected⟩ := bandLift_join hV (K n i)
      (inRegion_project hv A hS) hw
    have hProject {z : completedHilbert.E} (hz : InRegion (base c) V z) :
        P (join hV hv hz) = join hV (inRegion_project hv A hS) hz :=
      join_project_left hV hv hz A hS (fun e u hl hr => hRead e u hl hr)
    change T (join hV hv hw) = _ at hLift
    change T (join hV (inRegion_project hv A hS) hw) = _ at hLiftProjected
    change T (P (join hV hv hw)) = P (T (join hV hv hw))
    rw [hProject hw, hLift, hLiftProjected, hProject hz]
  · intro a ha v hv m
    let high := {p : Space3 | a < frequency c p}
    have hHigh : MeasurableSet high :=
      measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable)
    have hBand : V ⊆ highᶜ := fun p hp =>
      not_lt_of_ge ((show frequency c p < (r i ^ 4)⁻¹ from hp).le.trans ha)
    have hInput : InRegion (base c) highᶜ v := by
      intro k
      filter_upwards [hv k] with u hu σ hσ j
      exact not_lt_of_ge (hu (fun hZero => hσ (congrFun hZero σ)) j)
    have hOutput : InRegion (base c) highᶜ (hiddenLift c K n i v) :=
      bandLift_avoids hV (K n i) hHigh hBand hInput
    filter_upwards [hOutput m] with u hu hNonzero j
    refine le_of_not_gt fun h => hNonzero ?_
    funext σ
    by_contra hσ
    exact hu σ hσ j h

end QG.Scalar.Laboratory
