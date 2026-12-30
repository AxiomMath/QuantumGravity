import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Exact rest-frame rotation of the full-shape insertion. Its radial
weight depends on norms and real inner products of simultaneous legs. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.RadialInsertion

open private frameWave frameWave_congr_ae slotWave slotOther from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
open private slotSupport frameMap from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLift
open private shape_fixed_of_normalized from QG.Scalar.BlackHoles.Microscopic.Emission.RadialShapeHaar
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

private theorem centred_isometry {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    centred (vacancyShellIsometry L n k) = vacancyShellIsometry L n (centred k) := by
  funext i
  simp only [centred, vacancyShellIsometry_apply, map_sub, map_smul, map_sum]

private theorem shape_isometry {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    shape (vacancyShellIsometry L n k) = vacancyShellIsometry L n (shape k) := by
  funext i
  simp only [BindingRanges.shape, centred_isometry, vacancyShellIsometry_apply, L.norm_map, map_smul]

theorem inverseHalfDensity_isometry (c : Constants) {n : ℕ}
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    inverseHalfDensity c (vacancyShellIsometry L n k) = inverseHalfDensity c k := by
  simp only [inverseHalfDensity, polygonSlope, shape_isometry, centred_isometry,
    vacancyShellIsometry_apply, L.norm_map, L.inner_map_map]

variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
variable (c : Constants) (r D : ℝ) (hn : m + 2 = 5 ∨ m + 2 = 6)
variable (hcone : r ≤ D / 10)

private theorem frameLift_rotation (R : VacancyRotation) (f : Space3 × VacancySO3 → ℂ)
    (p : Space3) (y : Shell (m + 2)) :
    frameLift F j c r (f ∘ (vacancyMomentumFrameRotation R).symm)
      (R.val p, vacancyShellIsometry R.val (m + 2) y) = frameLift F j c r f (p, y) := by
  let L := vacancyShellIsometry R.val (m + 2)
  have hshape : L y ∈ (F.patch j).side ↔ y ∈ (F.patch j).side :=
    F.invariant j R (Equiv.refl _) y
  have hs : (R.val p, L y) ∈ slotSupport F j r ↔ (p, y) ∈ slotSupport F j r := by
    change R.val p ∈ Metric.ball 0 r ∧ L y ∈ (F.patch j).side ↔
      p ∈ Metric.ball 0 r ∧ y ∈ (F.patch j).side
    simp only [Metric.mem_ball, dist_zero_right, R.val.norm_map, hshape]
  by_cases h : (p, y) ∈ slotSupport F j r
  · rw [frameLift, indicator_of_mem (hs.mpr h), frameLift, indicator_of_mem h]
    have hN := patch_normalized (Or.inl h.2 : y ∈ (F.patch j).shapes)
    have hcarrier : y ∈ vacancyPhysicalFrameCarrier m := by
      change shape y ∈ vacancyFrameCarrier m
      rw [shape_fixed_of_normalized hN]
      exact F.framed j (Or.inl h.2)
    have hframe : frameMap (R.val p, L y) = vacancyMomentumFrameRotation R (frameMap (p, y)) := by
      change (R.val p, vacancyShellFrameMatrix (L y)) =
        (R.val p, vacancySpatialRotationMatrix R * vacancyShellFrameMatrix y)
      exact Prod.ext rfl (congrArg (Prod.snd : VacancyFrameCoordinates → VacancySO3)
        (vacancyFrameCoordinates_rotate c hcarrier R))
    simp only [Function.comp_apply, hframe, MeasurableEquiv.symm_apply_apply]
  · rw [frameLift, indicator_of_notMem (mt hs.mp h), frameLift, indicator_of_notMem h]

include hn hcone in
private theorem frameWave_rotation (R : VacancyRotation) (f : VacancyMomentumFrameL2 r) :
    (fun k => frameWave F j c r D (vacancyMomentumFrameCoefficientRotation R f)
      (vacancyShellIsometry R.val (m + 2) k)) =ᵐ[volume] frameWave F j c r D f := by
  let L := vacancyShellIsometry R.val (m + 2)
  have h := frameWave_congr_ae F j c r D hn hcone
    (Lp.stronglyMeasurable (vacancyMomentumFrameCoefficientRotation R f)).measurable
    ((Lp.stronglyMeasurable f).measurable.comp (vacancyMomentumFrameRotation R).symm.measurable)
    (vacancyMomentumFrameCoefficientRotation_ae R f)
  have h' := (vacancyShellIsometry_measurePreserving R.val (m + 2)).quasiMeasurePreserving.ae h
  filter_upwards [h'] with k hk
  change frameWave F j c r D (vacancyMomentumFrameCoefficientRotation R f) (L k) = _
  rw [hk]
  simp only [frameWave, wave, inverseHalfDensity_isometry, vacancyTotals_isometry,
    vacancyIsometryTotals, shape_isometry]
  change _ * (((Set.Ico D (D + 1)).indicator (fun _ => (1 : ℂ))) (vacancyTotals c k).1 *
    frameLift F j c r (f ∘ (vacancyMomentumFrameRotation R).symm)
      (R.val (vacancyTotals c k).2, vacancyShellIsometry R.val (m + 2) (shape k))) = _
  rw [frameLift_rotation F j c r R f]
  rfl

/-- The physical Fock rest-stabilizer rotation intertwines the slot
isometry with the inverse pullback on momentum–Haar L². -/
theorem insertFrame_rotation (x : Realized c) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (f : VacancyMomentumFrameL2 r) :
    x.F.boost A (insertFrame F j c r x hn D hcone f) =
      insertFrame F j c r x hn D hcone
        (vacancyMomentumFrameCoefficientRotation (vacancyLorentzRotation A hA) f) :=
  vacancyFock_boost_singleScalar x.F A hA
    (slotWave F j c r D hn hcone x f) (slotWave F j c r D hn hcone x _)
    (slotOther F j c r D hn hcone x f) (slotOther F j c r D hn hcone x _)
    (frameWave_rotation F j c r D hn hcone (vacancyLorentzRotation A hA) f)

end QG.Scalar.Microscopic.RadialInsertion
