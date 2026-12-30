import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleLow
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalMultipliers

/-! The rate and discarded entrance derivative readouts have common
fixed-scale bounds from ordinary Fourier (L¹). -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private measurable_cylinderL2_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedTaylor

private theorem cylinder_enorm_evalMode_le (Q θ : ℝ) (x : Space3) (v : CylinderL2) :
    ‖evalMode Q (fun l ξ => v (l,ξ)) θ x‖ₑ ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * eLpNorm (⇑v) 1 phaseFrequencyMeasure := by
  have h := evalMode_enorm_le (s := 0) (f := fun l ξ => v (l,ξ)) Q θ x
    (fun l => (measurable_cylinderL2_section v l).aestronglyMeasurable)
  rwa [← eLpNorm_cylinderMode_L1_eq _ (measurable_cylinderL2_section v)] at h

private theorem eLpNorm_cylinderCut_one_le (n : ℕ) (v : CylinderL2) :
    eLpNorm (⇑(cylinderCut n v)) 1 phaseFrequencyMeasure ≤ eLpNorm (⇑v) 1 phaseFrequencyMeasure := by
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [cylinderCut_ae n v] with p hp
  by_cases hm : p ∈ cylinderCutSet n
  · simp only [hp,indicator_of_mem hm,le_rfl]
  · simp only [hp,indicator_of_notMem hm,norm_zero,norm_nonneg]

private theorem norm_cylinder_evalMode_re_le (Q θ : ℝ) (x : Space3) (v : CylinderL2)
    {L : ℝ} (hL : 0 ≤ L) (hv : eLpNorm (⇑v) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) :
    ‖(evalMode Q (fun l ξ => v (l,ξ)) θ x).re‖ ≤ |auxFourierNormalization| * L := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) hL)).mp
  rw [Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans ?_
  rw [ofReal_norm,ENNReal.ofReal_mul (abs_nonneg _)]
  simpa only [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs] using
    (cylinder_enorm_evalMode_le Q θ x v).trans (mul_le_mul' le_rfl hv)

theorem norm_cylinderCutReadout_re_le_of_one (Q θ : ℝ) (x : Space3) (n : ℕ) (v : CylinderL2)
    {L : ℝ} (hL : 0 ≤ L) (hv : eLpNorm (⇑v) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) :
    ‖(cylinderCutReadout n Q θ x v).re‖ ≤ |auxFourierNormalization| * L := by
  rw [cylinderCutReadout_apply]
  exact norm_cylinder_evalMode_re_le Q θ x (cylinderCut n v) hL ((eLpNorm_cylinderCut_one_le n v).trans hv)

/-- The retained and discarded entrance gradients use the same
physical Fourier representative. Each cutoff has the common bound. -/
theorem exists_carrierFixedScale_entrance_gradient_defect_price
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (hG : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (hV : ∀ k : ReducedRate, MemLp (cylinderWeightedMode 2 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure) :
    ∃ L ≥ (0 : ℝ), ∀ (n : ℕ) (i : Axis) j θ x,
      ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity 2 (a j))) θ x).re -
        (cylinderCutReadout n Q θ x (v₀ (i.succ,j))).re‖ ≤ L := by
  classical
  obtain ⟨D,hD,hHolder⟩ := exists_carrierRootMode_one_le_cylinderWeighted
  let R := ∑ k : ReducedRate, eLpNorm (cylinderWeightedMode 2 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure
  have hR : R < ∞ := ENNReal.sum_lt_top.mpr fun k _ => (hV k).eLpNorm_lt_top
  let L := (D*R).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  refine ⟨2*(|auxFourierNormalization| * L),by positivity,?_⟩
  intro n i j θ x
  let v := v₀ (i.succ,j)
  have hv : eLpNorm (⇑v) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L := by
    have hZero : carrierRootMode 1 0 (⇑v) = ⇑v := by
      funext p
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    rw [ENNReal.ofReal_toReal (ENNReal.mul_lt_top hD hR).ne, ← hZero]
    refine (hHolder 0 2 (by decide) (⇑v) (Lp.stronglyMeasurable v).measurable).trans ?_
    exact mul_le_mul' le_rfl (Finset.single_le_sum
      (f := fun k : ReducedRate => eLpNorm (cylinderWeightedMode 2 (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ (i.succ,j)))
  rw [← evalMode_congr_ae Q θ x (hG i j)]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_cylinder_evalMode_re_le Q θ x v hL hv)
    (norm_cylinderCutReadout_re_le_of_one Q θ x n v hL hv)).trans_eq (by ring))

end QG.Scalar.Geometry.AuxiliaryPrice
