import QG.Scalar.Integration.LocalTests.RegisteredVisibleSplit
import QG.Scalar.Integration.Splitting.RegisteredConversionFloor
import QG.Scalar.Integration.LocalTests.RegisteredHiddenWord
import QG.Scalar.Integration.LocalTests.RegisteredVisibleProfile

/-! Physical energy cuts and smooth conversion windows from the visible field action. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open RegisteredConversionWindow (narrow narrow_borel wide wide_borel wide_smooth wide_zero_outside)
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_energy_eq reached_prefix_mass_pos
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {out : Bool} {P : Submodule ℂ (ℝ → completedHilbert.E)}

private theorem energy_event_eq_visible_preimage (c : Constants) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (base c).F.energy.P A = ((rareReturn_outerVisibleObservable c 0).spectral completedSectors).P
      ((fun e => c.mass * e) ⁻¹' A) := by
  classical
  let V := rareReturn_outerVisibleObservable c 0
  have hPre : MeasurableSet ((fun e => c.mass * e) ⁻¹' A) :=
    (measurable_const.mul measurable_id) hA
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  have hE := energy_wave (x := base c) hA n v
  change ∀ᵐ k ∂volume, completedSectors.wave n ((base c).F.energy.P A v) k =
    if (freeTotal c.hbar k).1 ∈ A then completedSectors.wave n v k else 0 at hE
  filter_upwards [hE, V.spectral_event completedSectors _ hPre n v] with k hk hVk
  change completedSectors.wave n ((base c).F.energy.P A v) k =
    completedSectors.wave n ((V.spectral completedSectors).P ((fun e => c.mass * e) ⁻¹' A) v) k
  rw [hk, hVk, show V.value n k = Body.energy c k from visible_zero_value c k,
    reached_prefix_energy_eq]
  rfl

/-- At visibility threshold zero the laboratory energy is the visible sum
multiplied by the original mass, for both lower endpoint conventions. -/
theorem visible_energy_lower_fieldActions
    (hClosed : ∀ z : ℝ, FieldAction out P P
      (((rareReturn_outerVisibleObservable c 0).spectral completedSectors).P (Iic z)))
    (hOpen : ∀ z : ℝ, FieldAction out P P
      (((rareReturn_outerVisibleObservable c 0).spectral completedSectors).P (Iio z))) :
    (∀ z : ℝ, FieldAction out P P ((base c).F.energy.P (Iic z))) ∧
      (∀ z : ℝ, FieldAction out P P ((base c).F.energy.P (Iio z))) := by
  have hMass := reached_prefix_mass_pos (c := c)
  constructor
  · intro z
    rw [energy_event_eq_visible_preimage c measurableSet_Iic, preimage_const_mul_Iic₀ z hMass]
    exact hClosed _
  · intro z
    rw [energy_event_eq_visible_preimage c measurableSet_Iio, preimage_const_mul_Iio₀ z hMass]
    exact hOpen _

/-- The initial slab, later slabs, and the two sides of each boundary
are built from the same open and closed lower energy cuts. -/
theorem visible_energy_piece_fieldAction
    (hClosed : ∀ z : ℝ, FieldAction out P P ((base c).F.energy.P (Iic z)))
    (hOpen : ∀ z : ℝ, FieldAction out P P ((base c).F.energy.P (Iio z)))
    {B : ℝ} (hB : 0 < B) {A : Set ℝ} (hA : Piece B A) :
    FieldAction out P P ((base c).F.energy.P A) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hHigh (a : ℝ) : FieldAction out P P (E.P (Ici a)) := by
    have hEq : E.P (Ici a) = 1 - E.P (Iio a) := by
      apply ContinuousLinearMap.ext
      intro v
      have h := outer_projection_compl E (measurableSet_Iio (a := a)) v
      rw [compl_Iio] at h
      change E.P (Ici a) v = v - E.P (Iio a) v
      exact eq_sub_of_add_eq ((add_comm _ _).trans h)
    rw [hEq]
    exact (FieldAction.one out P).sub (hOpen a)
  have hSlab (j : ℕ) : FieldAction out P P (E.P (rareReturn_outerDyadicSlab B j)) := by
    cases j with
    | zero => exact hOpen B
    | succ j =>
      rw [rareReturn_outerDyadicSlab, ← Ici_inter_Iio, E.inter _ _ measurableSet_Ici measurableSet_Iio]
      exact (hHigh _).mul (hOpen _)
  have hFull (j : ℕ) : FieldAction out P P (E.P (rareReturn_outerDyadicBoundaryWindow B j)) := by
    rw [rareReturn_outerDyadicBoundaryWindow, ← Ici_inter_Iic,
      E.inter _ _ measurableSet_Ici measurableSet_Iic]
    exact (hHigh _).mul (hClosed _)
  have hSlabMeas := (rareReturn_outerDyadicSlab_laws hB).1
  have hFullMeas := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  change FieldAction out P P (E.P A)
  cases hA with
  | slab j => exact hSlab j
  | full j => exact hFull j
  | left j =>
    rw [E.inter _ _ (hFullMeas j) (hSlabMeas j)]
    exact (hFull j).mul (hSlab j)
  | right j =>
    rw [E.inter _ _ (hFullMeas j) (hSlabMeas (j + 1))]
    exact (hFull j).mul (hSlab (j + 1))

/-- The installed wide plateau and squared narrow schedule window preserve
field action on the same bounded path family. -/
theorem visible_energy_profile_fieldActions
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C)
    (hClosed : ∀ z : ℝ, FieldAction out P P ((base c).F.energy.P (Iic z)))
    (s : Schedule) (j : ℕ) :
    FieldAction out P P ((base c).F.energy.bounded (wide c j)) ∧
      FieldAction out P P ((base c).F.energy.bounded (fun e => narrow c s j e * narrow c s j e)) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hMass := reached_prefix_mass_pos (c := c)
  let m := c.mass * r j
  have hm : 0 < m := mul_pos hMass (by unfold r; positivity)
  have hWideSupp : HasCompactSupport (wide c j) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := 1 / 4 * m) (b := 4 * m)) ?_
    intro e he
    have hLive : e / m ∈ Ioo (1 / 4 : ℝ) 4 := by
      by_contra hn
      exact (Function.mem_support.mp he) (wide_zero_outside hn)
    exact ⟨((lt_div_iff₀ hm).mp hLive.1).le, ((div_lt_iff₀ hm).mp hLive.2).le⟩
  have hNarrowSupp : HasCompactSupport (narrow c s j) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (r j / 2) * c.mass) (b := (2 * r j) * c.mass)) ?_
    intro e he
    have hχ : s.χ j (e / c.mass) ≠ 0 := fun h =>
      (Function.mem_support.mp he) (by simp [narrow, h])
    have h := (s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hχ))
    exact ⟨(le_div_iff₀ hMass).mp h.1, (div_le_iff₀ hMass).mp h.2⟩
  have hNarrowCont : Continuous (narrow c s j) :=
    Complex.ofRealCLM.continuous.comp (((s.support j).1 0).continuous.comp (continuous_id.div_const _))
  exact ⟨fieldAction_bounded_of_Iic E out P hBound hClosed
      (wide_smooth c j).continuous hWideSupp (wide_borel c j),
    fieldAction_bounded_of_Iic E out P hBound hClosed
      (hNarrowCont.mul hNarrowCont) hNarrowSupp.mul_left (bbMul (narrow_borel c s j) (narrow_borel c s j))⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
