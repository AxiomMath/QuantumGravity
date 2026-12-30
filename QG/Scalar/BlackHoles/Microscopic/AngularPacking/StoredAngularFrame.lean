import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerGeometry
import Mathlib.Analysis.Matrix.Normed

/-! A permutation-invariant oriented frame for the canonical stored shape.
The selectors may be smooth radial bumps around three distinct leg lengths. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding
open scoped Classical ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace QG.Scalar.Microscopic.StoredAngularFrame

open StoredPolygonCoordinates
open PhysicalPolygonFrame (columns)
open QG.Canonical.PolygonView (rotate)
open private rotate_columns asRotation from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFrame
open private vacancyAxes vacancyAxes_proper vacancyFrameCross vacancyFrameCross_act
  vacancyFrameResidual vacancyFrameResidual_act vacancyFrame_normalize_act
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

variable {n : ℕ}

/-- Smooth radial sorting weights leave the physical scalar wave symmetric
without ordering the Cartesian tuple by its labels. -/
def selected (W : Fin 3 → ℝ → ℝ) (y : Shell n) (i : Fin 3) : Space3 :=
  ∑ j, W i (‖y j‖^2) • y j

theorem selected_perm (W : Fin 3 → ℝ → ℝ) (y : Shell n) (π : Equiv.Perm (Fin n)) :
    selected W (y ∘ π) = selected W y := by
  funext i
  exact Equiv.sum_comp π (fun j => W i (‖y j‖^2) • y j)

theorem selected_rotate (W : Fin 3 → ℝ → ℝ) (y : Shell n)
    {G : Mat3} (hG : spinFrame G) :
    selected W (spun G y) = fun i => rotate G (selected W y i) := by
  funext i
  change ∑ j, W i (‖spun G y j‖^2) • (asRotation G hG).val (y j) =
    (asRotation G hG).val (∑ j, W i (‖y j‖^2) • y j)
  simp only [spun_norm hG, map_sum, map_smul]

theorem selected_neg (W : Fin 3 → ℝ → ℝ) (y : Shell n) :
    selected W (-y) = -selected W y := by
  funext i
  simp only [selected, Pi.neg_apply, norm_neg, smul_neg, Finset.sum_neg_distrib]

theorem selected_smooth {W : Fin 3 → ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) :
    ContDiff ℝ ∞ (selected W : Shell n → Fin 3 → Space3) := by
  apply contDiff_pi.mpr
  intro i
  unfold selected
  exact ContDiff.sum fun j _ =>
    ((hW i).comp ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ Space3 j))).smul
      (contDiff_apply ℝ Space3 j)

def orientation (W : Fin 3 → ℝ → ℝ) (y : Shell n) : ℝ :=
  (columns (selected W y)).det

theorem orientation_perm (W : Fin 3 → ℝ → ℝ) (y : Shell n) (π : Equiv.Perm (Fin n)) :
    orientation W (y ∘ π) = orientation W y := by
  rw [orientation, selected_perm, orientation]

theorem orientation_rotate (W : Fin 3 → ℝ → ℝ) (y : Shell n) {G : Mat3}
    (hG : spinFrame G) : orientation W (spun G y) = orientation W y := by
  rw [orientation, selected_rotate W y hG, rotate_columns, Matrix.det_mul, hG.2, one_mul]
  rfl

theorem orientation_neg (W : Fin 3 → ℝ → ℝ) (y : Shell n) :
    orientation W (-y) = -orientation W y := by
  have h : columns (-selected W y) = -columns (selected W y) := rfl
  rw [orientation, selected_neg, h, Matrix.det_neg]
  norm_num [orientation]

theorem orientation_smooth {W : Fin 3 → ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) :
    ContDiff ℝ ∞ (orientation W : Shell n → ℝ) := by
  have h (j i : Fin 3) : ContDiff ℝ ∞ (fun y : Shell n => selected W y j i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp
      ((contDiff_apply ℝ Space3 j).comp (selected_smooth hW))
  rw [show (orientation W : Shell n → ℝ) = fun y => (columns (selected W y)).det by rfl]
  simp only [Matrix.det_fin_three, columns]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub
    (((h 0 0).mul (h 2 1)).mul (h 1 2))).sub
    (((h 1 0).mul (h 0 1)).mul (h 2 2))).add
    (((h 1 0).mul (h 2 1)).mul (h 0 2))).add
    (((h 2 0).mul (h 0 1)).mul (h 1 2)) |>.sub
    (((h 2 0).mul (h 1 1)).mul (h 0 2))

private def positiveAxes (a : Fin 3 → Space3) : Fin 3 → Space3 :=
  vacancyAxes (a 0) (a 1)

private theorem positiveAxes_rotate (a : Fin 3 → Space3) {G : Mat3} (hG : spinFrame G) :
    positiveAxes (fun i => rotate G (a i)) = fun i => rotate G (positiveAxes a i) := by
  let R := asRotation G hG
  change vacancyAxes (R.val (a 0)) (R.val (a 1)) = fun i => R.val (vacancyAxes (a 0) (a 1) i)
  funext i
  fin_cases i <;> simp [vacancyAxes, vacancyFrameResidual_act, vacancyFrame_normalize_act,
    vacancyFrameCross_act]

private theorem first_ne {a : Fin 3 → Space3} (ha : (columns a).det ≠ 0) : a 0 ≠ 0 := by
  intro h
  apply ha
  simp [Matrix.det_fin_three, columns, h]

private theorem residual_ne {a : Fin 3 → Space3} (ha : (columns a).det ≠ 0) :
    vacancyFrameResidual (a 0) (a 1) ≠ 0 := by
  intro h
  let d := ⟪NormedSpace.normalize (a 0), a 1⟫_ℝ * ‖a 0‖⁻¹
  have he : a 1 = d • a 0 := by
    change a 1 - ⟪NormedSpace.normalize (a 0), a 1⟫_ℝ • NormedSpace.normalize (a 0) = 0 at h
    simpa only [d, NormedSpace.normalize, smul_smul] using sub_eq_zero.mp h
  have hi (i : Fin 3) : a 1 i = d * a 0 i := by rw [he]; rfl
  apply ha
  simp only [Matrix.det_fin_three, columns, hi]
  ring

private def corrected (W : Fin 3 → ℝ → ℝ) (y : Shell n) : Fin 3 → Space3 :=
  if orientation W y < 0 then -selected W y else selected W y

/-- Reflect a negative oriented shape first. Hence inversion fixes this
proper frame and interchanges the two sign patches. -/
def frame (W : Fin 3 → ℝ → ℝ) (y : Shell n) : Mat3 :=
  columns (positiveAxes (corrected W y))

theorem frame_proper {W : Fin 3 → ℝ → ℝ} {y : Shell n} (hy : orientation W y ≠ 0) :
    spinFrame (frame W y) := by
  have h : (columns (corrected W y)).det ≠ 0 := by
    unfold corrected
    split
    · change (-columns (selected W y)).det ≠ 0
      simpa [Matrix.det_neg, orientation] using hy
    · exact hy
  let a : VacancyProperFrame := ⟨positiveAxes (corrected W y),
    vacancyAxes_proper (first_ne h) (residual_ne h)⟩
  have hm : a.matrix.val = frame W y := rfl
  rw [← hm]
  have ha := Matrix.mem_specialOrthogonalGroup_iff.mp a.matrix.property
  exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp ha.1, ha.2⟩

theorem frame_perm (W : Fin 3 → ℝ → ℝ) (y : Shell n) (π : Equiv.Perm (Fin n)) :
    frame W (y ∘ π) = frame W y := by
  simp only [frame, corrected, orientation_perm, selected_perm]

theorem frame_rotate (W : Fin 3 → ℝ → ℝ) (y : Shell n)
    {G : Mat3} (hG : spinFrame G) : frame W (spun G y) = G * frame W y := by
  have h : corrected W (spun G y) = fun i => rotate G (corrected W y i) := by
    rw [corrected, corrected, orientation_rotate W y hG, selected_rotate W y hG]
    ext i j
    split <;> simp only [Pi.neg_apply]
    change -(G.toEuclideanLin (selected W y i)) j = (G.toEuclideanLin (-(selected W y i))) j
    rw [map_neg]
    rfl
  rw [frame, h, positiveAxes_rotate _ hG, rotate_columns]
  rfl

theorem frame_neg {W : Fin 3 → ℝ → ℝ} {y : Shell n} (hy : orientation W y ≠ 0) :
    frame W (-y) = frame W y := by
  unfold frame corrected
  rw [orientation_neg, selected_neg]
  rcases lt_or_gt_of_ne hy with hn | hp
  · rw [ite_eq_right (by linarith : ¬ -orientation W y < 0), ite_eq_left hn]
  · rw [ite_eq_left (by linarith : -orientation W y < 0),
      ite_eq_right (by linarith : ¬ orientation W y < 0), neg_neg]

private theorem normalize_smooth {a : Space3} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize a := by
  exact ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.mpr ha)).smul contDiffAt_id

private theorem cross_smooth :
    ContDiff ℝ ∞ (fun p : Space3 × Space3 => vacancyFrameCross p.1 p.2) := by
  have hcoords := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff (n := ∞)
  have hLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff (n := ∞)
  have hcross : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (crossProduct (R := ℝ)).toContinuousBilinearMap p.1 p.2) :=
    ((crossProduct (R := ℝ)).toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply
      contDiff_snd
  exact hLp.comp (hcross.comp ((hcoords.comp contDiff_fst).prodMk (hcoords.comp contDiff_snd)))

private theorem positiveAxes_smooth {a : Fin 3 → Space3} (ha : (columns a).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun b : Fin 3 → Space3 => columns (positiveAxes b)) a := by
  have huv (i : Fin 3) := (contDiff_apply ℝ Space3 (n := ∞) i).contDiffAt (x := a)
  have h₀ := (normalize_smooth (first_ne ha)).comp a (huv 0)
  have hr : ContDiffAt ℝ ∞ (fun b : Fin 3 → Space3 => vacancyFrameResidual (b 0) (b 1)) a :=
    (huv 1).sub ((h₀.inner ℝ (huv 1)).smul h₀)
  have h₁ := (normalize_smooth (residual_ne ha)).comp a hr
  have hc := cross_smooth.contDiffAt.comp a (h₀.prodMk h₁)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
  fin_cases j
  · exact hcoord.contDiffAt.comp a h₀
  · exact hcoord.contDiffAt.comp a h₁
  · exact hcoord.contDiffAt.comp a hc

/-- Derivatives of this chart may be estimated on any compact positive
margin for the three selected axes. -/
theorem frame_smooth {W : Fin 3 → ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i))
    {y : Shell n} (hy : orientation W y ≠ 0) :
    ContDiffAt ℝ ∞ (frame W) y := by
  rcases lt_or_gt_of_ne hy with hn | hp
  · have hs : ∀ᶠ z in 𝓝 y, orientation W z < 0 :=
      (orientation_smooth (n := n) hW).continuous.continuousAt.eventually (eventually_lt_nhds hn)
    have hn' : (columns (-selected W y)).det ≠ 0 := by
      change (-columns (selected W y)).det ≠ 0
      simpa [Matrix.det_neg, orientation] using hy
    apply ((positiveAxes_smooth hn').comp y (selected_smooth (n := n) hW).neg.contDiffAt).congr_of_eventuallyEq
    exact hs.mono fun z hz => by simp only [frame, corrected, ite_eq_left hz, Function.comp_apply]
  · have hs : ∀ᶠ z in 𝓝 y, 0 < orientation W z :=
      (orientation_smooth (n := n) hW).continuous.continuousAt.eventually (eventually_gt_nhds hp)
    apply ((positiveAxes_smooth hy).comp y (selected_smooth (n := n) hW).contDiffAt).congr_of_eventuallyEq
    exact hs.mono fun z hz => by simp only [frame, corrected, ite_eq_right (not_lt_of_ge hz.le), Function.comp_apply]

end QG.Scalar.Microscopic.StoredAngularFrame
