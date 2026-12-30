import QG.Scalar.Laboratory.Communication.Controllers.FrameMotion
import QG.Scalar.Laboratory.Communication.Controllers.FramePose
import QG.Scalar.Laboratory.Communication.Controllers.FrameShift
import QG.Scalar.Laboratory.Communication.Controllers.FrameRest
import QG.Scalar.Laboratory.Communication.Controllers.InteractionSign

/-! Covariance of the uncompressed interaction. The absolute origin
moves with the position labels. On the singular set the Gram cutoff
vanishes, so no choice of axes is required there. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Scalar.Laboratory.LabTriangle
open private movedUnitary moved_eq translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private dialAt_apply from QG.Scalar.Laboratory.Communication.Controllers.Interaction
open private interaction_inner_dialAt from QG.Scalar.Laboratory.Communication.Controllers.InteractionSign

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem dialAt_covariant (d : Op x.H) (V : Unitary x.H x.H) (X Y : Forty)
    (hGram : gram Y = gram X)
    (hMove : X ∈ good → ∀ v, moved x triangle (physicalS j) Y v =
      V (moved x triangle (physicalS j) X v)) (v : x.H.E) :
    dialAt x j d Y (V v) = V (dialAt x j d X v) := by
  rw [dialAt_apply, dialAt_apply, hGram]
  by_cases h : X ∈ good
  · let M := movedUnitary x (physicalS j)
    have hm (z : x.H.E) : M Y z = V (M X z) := by
      have he := hMove h z
      rw [moved_eq, moved_eq] at he
      exact he
    have hInv : (M Y).symm (V v) = (M X).symm v := by
      apply (M Y).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hm, LinearIsometryEquiv.apply_symm_apply]
    rw [hInv, hm, map_smul]
  · have hz : triangle.ζ (gram X) = 0 :=
      cutoff_zero _ (Or.inl ((le_of_not_gt h).trans (by norm_num : (0:ℝ) ≤ 1/4)))
    simp only [hz, Complex.ofReal_zero, zero_smul, map_zero]

private theorem interaction_covariant (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (V : Unitary x.H x.H) (T : Forty → Forty)
    (hp : MeasurePreserving T volume volume) (hemb : MeasurableEmbedding T)
    (hGram : ∀ X, gram (T X) = gram X)
    (hMove : ∀ X ∈ good, ∀ v, moved x triangle (physicalS j) (T X) v =
      V (moved x triangle (physicalS j) X v))
    (hRead : ∀ v X, D.atFrame (V v) (T X) = V (D.atFrame v X))
    (v : x.H.E) : interaction D hj d (V v) = V (interaction D hj d v) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨u, rfl⟩ := V.surjective u
  rw [V.inner_map_map, interaction_inner_dialAt, interaction_inner_dialAt,
    ← hp.integral_comp hemb]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    change ⟪D.atFrame (V u) (T X), dialAt x j d (T X) (D.atFrame (V v) (T X))⟫_ℂ =
      ⟪D.atFrame u X, dialAt x j d X (D.atFrame v X)⟫_ℂ
    rw [hRead, hRead, dialAt_covariant d V X (T X) (hGram X) (hMove X), V.inner_map_map]

/-- All spatial translations in physical units, before any projection. -/
theorem interaction_translation (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (a : Space3) (v : x.H.E) :
    interaction D hj d (x.F.charge.bounded (character c.hbar (0,a)) v) =
      x.F.charge.bounded (character c.hbar (0,a)) (interaction D hj d v) := by
  let b := (physicalS j * c.length)⁻¹ • a
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have h : (physicalS j * c.length) • b = a :=
    smul_inv_smul₀ (by unfold physicalS; positivity) a
  let V := translation x (0,a)
  have hV (u : x.H.E) : V u = shiftOrigin x (physicalS j) b u := by
    rw [shiftOrigin, h]
    exact translation_apply x _ _
  rw [← translation_apply, ← translation_apply]
  refine interaction_covariant D hj d V (fun X : Forty => X + fun _ => b)
    (measurePreserving_add_right volume _)
    (MeasurableEquiv.addRight (fun _ : Fin 40 => b)).measurableEmbedding
    (fun X => gram_shift X b) ?_ ?_ v
  · intro X _ z
    rw [hV]
    exact moved_shift x _ X b (pose_shift X b) z
  · intro z X
    rw [hV, hV]
    exact atFrame_shift D b z X

/-- Every proper rest rotation of the physical scalar and TT space. -/
theorem interaction_rotation (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    interaction D hj d (x.F.boost A v) = x.F.boost A (interaction D hj d v) := by
  let R := (QG.Scalar.Binding.vacancyLorentzRotation A hA).val
  let T := QG.Scalar.Binding.vacancyShellIsometry R 40
  exact interaction_covariant D hj d (x.F.boost A) T
    (QG.Scalar.Binding.vacancyShellIsometry_measurePreserving R 40) T.toHomeomorph.measurableEmbedding
    (gram_rest A hA) (fun X h => moved_rest x _ A hA X (pose_rest A hA X h))
    (atFrame_rest D A hA) v

end QG.Scalar.Measurements.Laboratory
