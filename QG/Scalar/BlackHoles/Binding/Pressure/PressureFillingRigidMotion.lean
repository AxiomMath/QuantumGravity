import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion

/-! Rigid motion on the chart with the order used by the original Fock
rotation and translation average. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped ComplexConjugate

namespace QG.Scalar.Binding.PressureFillingRigidMotion

open PressureFillingWeylConjugateMotion (positionConjugation positionMotion)
open PressureFillingGateCovariance (componentMotion componentMotion_apply componentRealMate
  componentRealMate_apply componentRotation)
open PressureFillingWeylHilbert (ComponentSpace)
open PressureFillingSemiclassical (Spatial)
open PressureFillingOneParticle (embed screened)
open PressureFillingPhysicalMotion (screenedMotion screenedMate screenedMotion_refl_apply
  embed_mate embed_rotation embed_translation)
open PressureFillingNeutralSpectral (rotation spatial translation)
open private motion_measurePreserving positionMotion_ae positionConjugation_ae
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion

private theorem positionMotion_rotate_translate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (y : Space3) (u : Spatial) :
    positionMotion R 0 (positionMotion (LinearIsometryEquiv.refl ℝ Space3) y u) =
      positionMotion R (R y) u := by
  apply Lp.ext
  filter_upwards [positionMotion_ae R 0 (positionMotion (LinearIsometryEquiv.refl ℝ Space3) y u),
    (motion_measurePreserving R 0).quasiMeasurePreserving.ae
      (positionMotion_ae (LinearIsometryEquiv.refl ℝ Space3) y u),
    positionMotion_ae R (R y) u] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  change u (R.symm (p - 0) - y) = u (R.symm (p - R y))
  rw [sub_zero, map_sub, R.symm_apply_apply]

private theorem screenedMotion_rotate_translate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (y : Space3) (u : screened) :
    screenedMotion R 0 (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) y u) =
      screenedMotion R (R y) u := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change componentMotion R 0 (screenedMotion (LinearIsometryEquiv.refl ℝ Space3) y u) i =
    componentMotion R (R y) u i
  rw [componentMotion_apply, componentMotion_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [screenedMotion_refl_apply, positionMotion_rotate_translate]

/-- In rotation-after-translation order the chart shift is rotated too. -/
theorem embed_rotation_translation {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) (g : VacancySO3) (z : Space3) (u : screened) :
    rotation x g (translation x z (embed x ha u)) =
      embed x ha (screenedMotion (spatial g) (spatial g (-(c.length / a) • z)) u) := by
  rw [← embed_translation x ha, ← embed_rotation x ha, screenedMotion_rotate_translate]

private theorem positionMotion_mate (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : Spatial) :
    positionMotion R y (positionConjugation u) = positionConjugation (positionMotion R y u) := by
  apply Lp.ext
  filter_upwards [positionMotion_ae R y (positionConjugation u),
    (motion_measurePreserving R y).quasiMeasurePreserving.ae (positionConjugation_ae u),
    positionConjugation_ae (positionMotion R y u), positionMotion_ae R y u] with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

private theorem positionConjugation_sum_smul {ι : Type*} [Countable ι] (s : Finset ι)
    (r : ι → ℂ) (u : ι → Spatial) (hr : ∀ j ∈ s, conj (r j) = r j) :
    positionConjugation (∑ j ∈ s, r j • u j) = ∑ j ∈ s, r j • positionConjugation (u j) := by
  apply Lp.ext
  have hs (j : ι) :
      (r j • positionConjugation (u j) : Spatial) =ᵐ[volume]
        fun x => r j * conj (u j x) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [positionConjugation_ae (u j)] with x hx
    exact congrArg (fun z : ℂ => r j * z) hx
  filter_upwards [positionConjugation_ae (∑ j ∈ s, r j • u j),
    Lp.coeFn_finsetSum s (fun j => r j • u j),
    Lp.coeFn_finsetSum s (fun j => r j • positionConjugation (u j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (r j) (u j)), ae_all_iff.mpr hs] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃]
  simp only [Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [h₄ j, h₅ j]
    change conj (r j * u j x) = _
    rw [map_mul, hr j hj]

private theorem screenedMotion_mate (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (u : screened) :
    screenedMotion R y (screenedMate u) = screenedMate (screenedMotion R y u) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change componentMotion R y (componentRealMate u) i = componentRealMate (componentMotion R y u) i
  rw [componentRealMate_apply, componentMotion_apply, componentMotion_apply,
    positionConjugation_sum_smul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [componentRealMate_apply, positionMotion_mate]
  · intro j _
    rcases i with ⟨i₁, i₂⟩ | ⟨⟩ <;> rcases j with ⟨j₁, j₂⟩ | ⟨⟩ <;>
      simp [componentRotation]

/-- The actual motion commutes with the configuration mate on the full
screened one-particle chart. -/
theorem embed_rotation_translation_mate {c : Constants} (x : Realized c)
    {a : ℝ} (ha : 0 < a) (g : VacancySO3) (z : Space3) (u : screened) :
    rotation x g (translation x z (x.θ.boundary.symmetry.mate (embed x ha u))) =
      x.θ.boundary.symmetry.mate (rotation x g (translation x z (embed x ha u))) := by
  rw [← embed_mate x ha, embed_rotation_translation, embed_rotation_translation,
    screenedMotion_mate, embed_mate]

end QG.Scalar.Binding.PressureFillingRigidMotion
