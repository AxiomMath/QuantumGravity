import QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertionDensity
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-! Identification of the remaining full-shape measure with the shape
pushforward of the unit-energy rest fibre. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped ENNReal

namespace QG.Scalar.Microscopic.RadialInsertion

open private coareaLength_pos vacancyRestClose_smul vacancyRestAtEnergy_measurable
  vacancyRestDensity_single_measurable from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private shape_moved_scaled from QG.Scalar.BlackHoles.Microscopic.Emission.RadialDensity
open private directionShape_scale_pos from QG.Scalar.BlackHoles.Microscopic.Emission.RadialInsertionDensity

private theorem shape_atRestOne (c : Constants) {n : ℕ} (u : VacancyDirection n) :
    BindingRanges.shape (vacancyRestAtEnergy c 1 u) = directionShape u := by
  change BindingRanges.shape (vacancyRestClose ((1 / vacancyRestRate c u) • u.val)) = _
  rw [vacancyRestClose_smul]
  have hmove : vacancyMoved c 0 (1 / vacancyRestRate c u) (vacancyRestClose u.val) =
      (1 / vacancyRestRate c u) • vacancyRestClose u.val := by
    funext i
    simp only [vacancyMoved, vacancyCentre, smul_zero, zero_add, Pi.smul_apply]
  rw [← hmove]
  exact shape_moved_scaled c 0 (div_pos one_pos (vacancyRestRate_pos c u))
    (vacancyRestClose_sum u.val) (directionShape_scale_pos c u)

private theorem restDensity_one (c : Constants) {n : ℕ} (hn : 0 < n)
    (u : VacancyDirection n) :
    vacancyRestDensity c 1 u = ENNReal.ofReal ((vacancyRestRate c u ^ (3 * n))⁻¹) := by
  rw [vacancyRestDensity, vacancyRadialPower_eq, one_div, div_eq_mul_inv, ← pow_succ,
    show 3 * n - 1 + 1 = 3 * n by omega, inv_pow]

/-- The full polygon shape measure is the pushforward of the same
Cartesian rest fibre at unit ordinary energy, including length⁻³. -/
theorem fullShapeMeasure_eq_rest (c : Constants) {n : ℕ} (hn : 0 < n) :
    fullShapeMeasure c n = ENNReal.ofReal ((c.length ^ 3)⁻¹) •
      Measure.map BindingRanges.shape (vacancyRestFibre c (n := n) 1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_fullShape c hf, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (vacancyShape_measurable (n + 1)), vacancyRestFibre]
  have hchange : Measurable (fun k : Shell (n + 1) => f (BindingRanges.shape k)) :=
    hf.comp (vacancyShape_measurable (n + 1))
  rw [lintegral_map hchange (vacancyRestAtEnergy_measurable c n 1)]
  have hg : Measurable (fun u : VacancyDirection n =>
      f (BindingRanges.shape (vacancyRestAtEnergy c 1 u))) :=
    hchange.comp (vacancyRestAtEnergy_measurable c n 1)
  rw [lintegral_withDensity_eq_lintegral_mul _ (vacancyRestDensity_single_measurable c n 1) hg]
  simp only [Pi.mul_apply, shape_atRestOne, restDensity_one c hn]

theorem fullShapeMeasure_pos (c : Constants) {n : ℕ} (hn : 0 < n)
    {S : Set (Shell (n + 1))}
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hne : S.Nonempty) (hr : ∀ y ∈ S, VacancyRegular y) :
    0 < fullShapeMeasure c n S := by
  have hm : MeasurableSet S := by
    obtain ⟨U, hU, rfl⟩ := hS
    exact (normalizedShapeSpace_closed _).measurableSet.inter hU.measurableSet
  rw [fullShapeMeasure_eq_rest c hn, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (vacancyShape_measurable _) hm]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (coareaLength_pos c) 3))).ne'
    (vacancyRestFibre_shape_pos c one_pos hS hne hr).ne')


/-- Simultaneous spatial rotations and reversal preserve the full
oriented shape measure. -/
theorem fullShapeMeasure_isometry (c : Constants) {n : ℕ} (hn : 0 < n)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) :
    Measure.map (vacancyShellIsometry L (n + 1)) (fullShapeMeasure c n) = fullShapeMeasure c n := by
  let J := vacancyShellIsometry L (n + 1)
  have hJ : Measurable J := J.continuous.measurable
  have hS : Measurable (BindingRanges.shape (n := n + 1)) := vacancyShape_measurable _
  have heq : J ∘ BindingRanges.shape = BindingRanges.shape ∘ J := by
    funext k i
    have hc : centred (J k) = J (centred k) := by
      funext l
      simp only [J, centred, vacancyShellIsometry_apply, map_sub, map_smul, map_sum]
    change J (BindingRanges.shape k) i = BindingRanges.shape (J k) i
    simp only [BindingRanges.shape, hc, J, vacancyShellIsometry_apply, L.norm_map, map_smul]
  rw [fullShapeMeasure_eq_rest c hn, Measure.map_smul _ hJ.aemeasurable,
    Measure.map_map hJ hS, heq, ← Measure.map_map hS hJ, vacancyRestFibre_frameIsometry]

private theorem shape_fixed_of_normalized {m : ℕ} {y : Shell m}
    (hy : y ∈ normalizedShapeSpace m) : BindingRanges.shape y = y := by
  have hc : centred y = y := by
    funext i
    change y i - ((m : ℝ)⁻¹ • ∑ j, y j) = _
    rw [hy.1, smul_zero, sub_zero]
  change (∑ i, ‖centred y i‖)⁻¹ • centred y = _
  have hnorm : ∑ i, ‖y i‖ = 1 := hy.2
  rw [hc, hnorm, inv_one, one_smul]

/-- The actual positive-side shape slot has positive full-shape mass and its frame marginal
is that mass times probability Haar. -/
theorem fullShapeFrame_side {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) (c : Constants) :
    let μ := fullShapeMeasure c (m + 1)
    let S := (F.patch j).side
    0 < μ S ∧ vacancyFrameMarginal μ S = μ S • vacancySO3Haar := by
  let μ := fullShapeMeasure c (m + 1)
  let S := (F.patch j).side
  have hcarrier : S ⊆ vacancyPhysicalFrameCarrier m := by
    intro y hy
    have hyN := patch_normalized (Or.inl hy : y ∈ (F.patch j).shapes)
    change BindingRanges.shape y ∈ vacancyFrameCarrier m
    rw [shape_fixed_of_normalized hyN]
    exact F.framed j (Or.inl hy)
  have hrot (R : VacancyRotation) :
      vacancyShellIsometry R.val (m + 2) ⁻¹' S = S := by
    ext y
    exact F.invariant j R (Equiv.refl _) y
  exact ⟨fullShapeMeasure_pos c (Nat.succ_pos m) (F.relativeOpen j) (F.nonempty j) (F.regular j),
    vacancyFrameMarginal_eq_smulHaar μ (F.patch j).measurable hcarrier hrot
      (fun R => fullShapeMeasure_isometry c (Nat.succ_pos m) R.val)⟩

end QG.Scalar.Microscopic.RadialInsertion
