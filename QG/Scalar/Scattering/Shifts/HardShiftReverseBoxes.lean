import QG.Scalar.Scattering.Shifts.HardShiftReverseSlab

/-! Finite-measure support boxes for the two-sided reverse integral. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance reverseBoxesPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

def hardShiftReverseOutgoingBox (ε ρ D : ℝ) : Set HardShiftOutgoingFibre :=
  Icc ε D ×ˢ ({q : Space3 | ‖q‖ ∈ Icc ρ D} ×ˢ (univ : Set Angle))

def hardShiftReverseIncomingBox (D : ℝ) : Set (Space3 × Sample) :=
  closedBall 0 D ×ˢ (Icc 0 (2*D) ×ˢ (univ : Set Angle))

theorem measurableSet_hardShiftReverseOutgoingBox (ε ρ D : ℝ) :
    MeasurableSet (hardShiftReverseOutgoingBox ε ρ D) :=
  measurableSet_Icc.prod ((continuous_norm.measurable measurableSet_Icc).prod MeasurableSet.univ)

theorem measurableSet_hardShiftReverseIncomingBox (D : ℝ) :
    MeasurableSet (hardShiftReverseIncomingBox D) :=
  measurableSet_closedBall.prod (measurableSet_Icc.prod MeasurableSet.univ)

private theorem reverseAnnulus_finite {ρ D : ℝ} (hρ : 0 < ρ) :
    occupationLegMeasure {q : Space3 | ‖q‖ ∈ Icc ρ D} < ⊤ := by
  let C : ℝ := (2 * Real.pi)^3 * 2
  let E : Set Space3 := {q | ‖q‖ ∈ Icc ρ D}
  have hC : 0 < C := by unfold C; positivity
  have hE : MeasurableSet E := continuous_norm.measurable measurableSet_Icc
  have hV : (volume : Measure Space3) E < ⊤ := by
    refine (measure_mono (t := closedBall 0 D) ?_).trans_lt (isCompact_closedBall _ _).measure_lt_top
    intro q hq
    simpa only [mem_closedBall, dist_zero_right] using hq.2
  rw [occupationLegMeasure, withDensity_apply _ hE]
  refine (lintegral_mono_ae (μ := (volume : Measure Space3).restrict E)
    (g := fun _ => ENNReal.ofReal (C*ρ)⁻¹) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem hE] with q hq
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀ (mul_pos hC hρ) (mul_le_mul_of_nonneg_left hq.1 hC.le)
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV

theorem hardShiftReverseOutgoingBox_finite {ε ρ D : ℝ} (hρ : 0 < ρ) :
    hardShiftOutgoingFibreMeasure (hardShiftReverseOutgoingBox ε ρ D) < ⊤ := by
  rw [hardShiftOutgoingFibreMeasure, hardShiftReverseOutgoingBox, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (isCompact_Icc.measure_lt_top)
    (ENNReal.mul_lt_top (reverseAnnulus_finite hρ) (measure_lt_top _ _))

theorem hardShiftReverseIncomingBox_finite (D : ℝ) :
    ((volume : Measure Space3).prod sampleMeasure) (hardShiftReverseIncomingBox D) < ⊤ := by
  rw [sampleMeasure, hardShiftReverseIncomingBox, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top ((isCompact_closedBall _ _).measure_lt_top)
    (ENNReal.mul_lt_top (isCompact_Icc.measure_lt_top) (measure_lt_top _ _))

theorem hardShiftReverseCoeff_mem_boxes (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε)
    {v : Space3} {i : Fin 2} {a : Spins 3} {s : Spins 2}
    {o : HardShiftOutgoingFibre} {z : Sample} (he : ε ≤ o.1)
    (hne : hardShiftReverseCoeff c B D v i a s o z ≠ 0) :
    o ∈ hardShiftReverseOutgoingBox ε (ε*(ε/c.mass)^6) D ∧
      (v,z) ∈ hardShiftReverseIncomingBox D := by
  have h := hardShiftReverseCoeff_outgoingSupport c B D hne
  have hz := hardShiftReverseCoeff_incomingSupport c hB hsmall hne
  let out := hardShiftToOutput v o
  let k := hardShiftOutputMap out
  have hg : out ∈ hardShiftOutputDomain ∧ massShell k ∧
      hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D ∧
      activeSample k (hardShiftToJitter c k i z) ∧
      future (shifted c k i (hardShiftToJitter c k i z).1) := by
    by_contra hn
    exact hne (ite_eq_right hn)
  have htotal : total k = (o.1,v) := hardShiftTriple_total hg.1.1 hg.1.2 o.2.2
  have hE : energy k = o.1 := congrArg Prod.fst htotal
  have hleg : k 2 = o.2.1 := by
    change hardShiftTriple (o.1,v) o.2.1 o.2.2 2 = _
    exact Fin.snoc_last _ _
  have hr := hardShiftReverseSlab_lower_le_radius c hB hε hg.2.1 hg.2.2.1 (hE.symm ▸ he)
  change ε * (ε / c.mass) ^ 6 ≤ ‖k 2‖ at hr
  rw [hleg] at hr
  exact ⟨⟨⟨he,h.2.1⟩,⟨⟨hr,h.2.2.trans h.2.1⟩,mem_univ _⟩⟩,
    ⟨by simpa only [mem_closedBall, dist_zero_right] using h.1.le.trans h.2.1,
      ⟨⟨hz.1.1.le,hz.2.1.2.trans (mul_le_mul_of_nonneg_left h.2.1 (by norm_num))⟩,mem_univ _⟩⟩⟩

end QG.Scalar.Scattering
