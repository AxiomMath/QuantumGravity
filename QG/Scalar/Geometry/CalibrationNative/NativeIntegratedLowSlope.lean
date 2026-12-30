import QG.Scalar.Geometry.CalibrationNative.NativePreparedInfrared
import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment

/-! Physical translation costs of the low fitted slope on a valid stage. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open NativeProbeRegularity
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

/-- On a valid tube, the literal derivative multiplier pays only the
undeformed outer probe quartic and the common stage normalization floor.
The bound applies on any measurable region of the original translation
space, in particular the compact ball from the differentiated symbol. -/
theorem stage_integrated_low_slope_le {s : Schedule} {j : ℕ} (S : Stage s j)
    (hValid : S.valid) {z : Amp} (hz : Amplitude z)
    (hProj : ∀ x, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      S.project (DS.translate x z) ∈ S.tube) :
    ∃ D > (0 : ℝ), ∀ (K : Set Space3), MeasurableSet K → ∀ {C : ℝ}, 0 ≤ C →
      ∀ f : Space3 → ℝ,
      let q (x : Space3) := S.project (DS.translate x z)
      let a (x : Space3) := regularEnergyProbePower S.probe (q x)
      let d (x : Space3) := regularEnergyNormalization S.probe S.cutoff (q x)
      let w (x : Space3) := (regularEnergyProbePower S.probe (DS.translate x z)) ^ 2 *
        (S.cutoff (a x) / (a x)^2) / d x
      (∀ x ∈ K, S.edge < a x → |f x| ≤ C) →
      |∫ x in K, w x * f x| ≤
        (C / D) * ∫ x in K, (regularEnergyProbePower S.probe (DS.translate x z))^2 := by
  obtain ⟨_,lower,hLower,_,_,hLaw⟩ := hValid
  let D := S.edge^2 * lower
  have hD : 0 < D := mul_pos (sq_pos_of_pos S.edgePositive) hLower
  refine ⟨D,hD,?_⟩
  intro K hK C hC f q a d w hSlope
  let P (x : Space3) := (regularEnergyProbePower S.probe (DS.translate x z)) ^ 2
  have hP : Integrable P := by
    simpa only [P, regularEnergyProbePower_eq_stage] using integrable_native_probe_square S hz
  have hMajor : IntegrableOn (fun x => C / D * P x) K volume :=
    (hP.const_mul (C / D)).integrableOn
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hMajor
  apply (ae_restrict_iff' hK).mpr
  refine .of_forall fun x hx => ?_
  by_cases h : S.edge < a x
  · have ha : 0 < a x := S.edgePositive.trans h
    have hTube := hProj x (by simpa only [a, q, regularEnergyProbePower_eq_stage] using h)
    have hl : lower ≤ d x := by
      rw [show d x = normalization S.probe S.cutoff (q x) from
        regularEnergyNormalization_eq_stage S (q x)]
      exact (hLaw (q x) hTube).2.2.2.1
    have hd : 0 < d x := hLower.trans_le hl
    have hCut₀ := stage_cutoff_nonnegative S (a x)
    have hCut : S.cutoff (a x) ≤ 1 := by
      have hm := S.cutoffStep.2.2.1 (le_max_left (a x) (2 * S.edge))
      rwa [S.cutoffStep.2.2.2.2 _ (le_max_right (a x) (2 * S.edge))] at hm
    have hl' : D ≤ (a x)^2 * d x :=
      mul_le_mul (pow_le_pow_left₀ S.edgePositive.le h.le 2) hl hLower.le (sq_nonneg _)
    change ‖(P x * (S.cutoff (a x) / (a x)^2) / d x) * f x‖ ≤ C / D * P x
    rw [norm_mul, Real.norm_of_nonneg (by dsimp [P]; positivity), Real.norm_eq_abs]
    calc
      _ = (S.cutoff (a x) * |f x| / ((a x)^2 * d x)) * P x := by ring
      _ ≤ (C / ((a x)^2 * d x)) * P x := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
        exact (mul_le_of_le_one_left (abs_nonneg _) hCut).trans (hSlope x hx h)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hD hl') (sq_nonneg _)
  · have hz' := S.cutoffStep.2.2.2.1 _ (le_of_not_gt h)
    change ‖(P x * (S.cutoff (a x) / (a x)^2) / d x) * f x‖ ≤ C / D * P x
    rw [hz', zero_div, mul_zero, zero_div, zero_mul, norm_zero]
    exact mul_nonneg (div_nonneg hC hD.le) (sq_nonneg _)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
