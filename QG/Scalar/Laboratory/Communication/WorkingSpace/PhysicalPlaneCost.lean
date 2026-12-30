import QG.Scalar.Laboratory.Communication.Probes.PlaneCostScale

/-! Transfer of the squared plane cost to physical momentum coordinates. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Removal QG.Scalar.Fields

set_option autoImplicit false

/-- Under a dilation by `L ≥ 1`, the first-leg contraction and the
six-dimensional Jacobian cancel in the squared norm. The two removal
weights cost at most `L ^ 2` in the squared integral. -/
theorem firstLeg_physical_costPlane {L : ℝ} (hL : 1 ≤ L) (m : ℕ)
    (a : Component) {K : Shell 3 → ℂ} {g : Amp} (hK : Measurable K) (hg : Amplitude g)
    (hCost : MemLp (costPlane m (firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ g))) 2 volume) :
    MemLp (costPlane m (firstLeg a K g)) 2 volume ∧
      (∫ p, ‖costPlane m (firstLeg a K g) p‖ ^ 2) ≤ L ^ 2 *
        ∫ p, ‖costPlane m (firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ g)) p‖ ^ 2 := by
  let F := costPlane m (firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ g))
  let V := costPlane m (firstLeg a K g)
  have hPos : 0 < L := zero_lt_one.trans_le hL
  let _ : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hDim : Module.finrank ℝ MomentumPair = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hMeas : AEStronglyMeasurable V volume := by
    unfold V costPlane
    refine ((firstLeg_meas a hK hg).mul ?_).mul ?_
    · exact (((measurable_const.add measurable_fst.norm).pow_const m).mul
        (measurable_removalWeight.comp measurable_fst)).complex_ofReal.aestronglyMeasurable
    · exact (((measurable_const.add measurable_snd.norm).pow_const m).mul
        (measurable_removalWeight.comp measurable_snd)).complex_ofReal.aestronglyMeasurable
  have hMajorant : Integrable (fun p : MomentumPair => L ^ 8 * ‖F (L • p)‖ ^ 2) :=
    ((hCost.integrable_norm_pow (by decide)).comp_smul hPos.ne').const_mul _
  have hDom (p : MomentumPair) : ‖V p‖ ^ 2 ≤ L ^ 8 * ‖F (L • p)‖ ^ 2 := by
    rw [show L ^ 8 = (L ^ 4) ^ 2 by ring, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (firstLeg_costPlane_scale hL m a K g p) _
  have hV : Integrable (fun p => ‖V p‖ ^ 2) :=
    hMajorant.mono' (hMeas.norm.pow 2) (ae_of_all _ fun p => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hDom p)
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).mpr hV, ?_⟩
  calc
    (∫ p, ‖V p‖ ^ 2) ≤ ∫ p, L ^ 8 * ‖F (L • p)‖ ^ 2 := integral_mono hV hMajorant hDom
    _ = L ^ 2 * ∫ p, ‖F p‖ ^ 2 := by
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg volume (fun p : MomentumPair => ‖F p‖ ^ 2) L (hR := hPos.le),
        hDim, smul_eq_mul, ← mul_assoc]
      congr 1
      field_simp [hPos.ne']

end QG.Scalar.Measurements.Laboratory
