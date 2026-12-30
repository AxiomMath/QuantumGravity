import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.Collision.Mixed.MixedRestChart
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean

/-! Angular oscillatory decay for either leg of a boosted rest pair. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private unitDirection_smul_angle from QG.Scalar.Scattering.Collision.Mixed.MixedRestChart
open private subleadingAngle_measurable from QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean

/-- The lab-direction phase of either boosted leg gives decay for every
integrable rest-frame angular amplitude. -/
theorem softAngle_decay (P : Four) (hP : ‖P.2‖ < P.1) (i : Fin 2)
    (l : Space3) (hl : l ≠ 0) (f : Angle → ℂ) (hf : Integrable f phaseTwo) :
    Tendsto (fun w : ℝ => ∫ n, f n * cis
      (w * (1 - ⟪unitDirection (boostedRestPair P n i), unitDirection l⟫_ℝ)) ∂phaseTwo)
      (cocompact ℝ) (𝓝 0) := by
  have hnorm : ‖unitDirection l‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]
  let a : Angle := ⟨unitDirection l, by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  let σ : Fin 2 → Angle → Angle := ![id, angleIsometry (LinearIsometryEquiv.neg ℝ)]
  have hσ (j : Fin 2) : MeasurePreserving (σ j) phaseTwo phaseTwo := by
    fin_cases j
    · exact MeasurePreserving.id _
    · exact angleIsometry_measurePreserving _
  have hleg (n : Angle) : boostedRestPair P n i = boostedRestPair P (σ i n) 0 := by
    fin_cases i
    · rfl
    · change (boostTo P (nullVec ((-invariantMass P / 2) • n.val))).2 =
        (boostTo P (nullVec ((invariantMass P / 2) • (-n.val)))).2
      rw [smul_neg, neg_div, neg_smul]
  let B := boostAngle P hP ∘ σ i
  have hBm : Measurable B := (boostAngle_continuous P hP).measurable.comp (hσ i).measurable
  have hB : Measure.map B phaseTwo = phaseTwo.withDensity (boostAngleDensity P) := by
    unfold B
    rw [← Measure.map_map (boostAngle_continuous P hP).measurable (hσ i).measurable,
      (hσ i).map_eq, map_boostAngle_phaseTwo]
  have hdir (n : Angle) : unitDirection (boostedRestPair P n i) = (B n).val := by
    rw [hleg n, boostedRestPair_eq_pairAtTotal P hP]
    change unitDirection (pairRadius P (B n) • (B n).val) = _
    exact unitDirection_smul_angle _ (pairRadius_pos hP _) _
  let E := subleadingAngle a ∘ B
  have hEm : Measurable E := (subleadingAngle_measurable a).comp hBm
  have hE : Measure.map E phaseTwo ≪ (volume : Measure ℝ) := by
    unfold E
    rw [← Measure.map_map (subleadingAngle_measurable a) hBm, hB]
    refine ((withDensity_absolutelyContinuous phaseTwo (boostAngleDensity P)).map
      (subleadingAngle_measurable a)).trans ?_
    rw [subleadingAngle_map]
    exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have htime : Tendsto (fun w : ℝ => (-2) * w) (cocompact ℝ) (cocompact ℝ) :=
    tendsto_cocompact_mul_left₀ (by norm_num)
  refine ((fieldOrbit_tendsto_of_ac hEm hE f hf).comp htime).congr (fun w => ?_)
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  change f n * cis (-((-2) * w * E n)) = _
  have hphase : -((-2) * w * E n) =
      w * (1 - ⟪unitDirection (boostedRestPair P n i), unitDirection l⟫_ℝ) := by
    rw [hdir n]
    change -((-2) * w * ((1 - ⟪unitDirection l, (B n).val⟫_ℝ) / 2)) = _
    rw [real_inner_comm (unitDirection l) (B n).val]
    ring
  rw [hphase]

end QG.Scalar.Scattering
