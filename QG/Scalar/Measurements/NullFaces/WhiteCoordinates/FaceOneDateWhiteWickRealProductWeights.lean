import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickProductWeights
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickRealProducts

/-! The reflected-conjugate projection preserves the weighted approximation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate Topology
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

private theorem whiteWickPlaneVolume_neg :
    MeasurePreserving (fun q : Plane => -q) whiteWickPlaneVolume whiteWickPlaneVolume :=
  (Measure.measurePreserving_neg (volume : Measure Space3)).prod
    (Measure.measurePreserving_neg (volume : Measure Space3))

private theorem whiteWickJointReal_bound (A : Plane → ℂ) (q : Plane) :
    ‖whiteWickJointReal A q‖ ^ 2 ≤ (‖A q‖ ^ 2 + ‖A (-q)‖ ^ 2) / 2 := by
  have h : ‖whiteWickJointReal A q‖ ≤ (‖A q‖ + ‖A (-q)‖) / 2 := by
    rw [whiteWickJointReal, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq (by simp)) (by norm_num)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖A q‖ - ‖A (-q)‖)])

/-- Joint reflected conjugation is a contraction for every nonnegative
even density on product Lebesgue measure. -/
theorem whiteWickJointReal_weighted_sq_le {w : Plane → ℝ}
    (hw : Measurable w) (hw₀ : ∀ q, 0 ≤ w q) (hwNeg : ∀ q, w (-q) = w q)
    {A : Plane → ℂ} (hA : AEStronglyMeasurable A whiteWickPlaneVolume)
    (hI : Integrable (fun q => w q * ‖A q‖ ^ 2) whiteWickPlaneVolume) :
    let J (q : Plane) := w q * ‖whiteWickJointReal A q‖ ^ 2
    Integrable J whiteWickPlaneVolume ∧
      (∫ q, J q ∂whiteWickPlaneVolume) ≤ (∫ q, w q * ‖A q‖ ^ 2 ∂whiteWickPlaneVolume) := by
  intro J
  let F (q : Plane) := w q * ‖A q‖ ^ 2
  have hFneg : Integrable (fun q => F (-q)) whiteWickPlaneVolume :=
    whiteWickPlaneVolume_neg.integrable_comp_of_integrable hI
  have hEq : (∫ q, F (-q) ∂whiteWickPlaneVolume) = ∫ q, F q ∂whiteWickPlaneVolume :=
    whiteWickPlaneVolume_neg.integral_comp (MeasurableEquiv.neg Plane).measurableEmbedding F
  have hAn : AEStronglyMeasurable (fun q => conj (A (-q))) whiteWickPlaneVolume :=
    Complex.continuous_conj.comp_aestronglyMeasurable
      (hA.comp_quasiMeasurePreserving whiteWickPlaneVolume_neg.quasiMeasurePreserving)
  have hJ : AEStronglyMeasurable J whiteWickPlaneVolume := by
    have hR : AEStronglyMeasurable (whiteWickJointReal A) whiteWickPlaneVolume := by
      change AEStronglyMeasurable (fun q => (A q + conj (A (-q))) / 2) whiteWickPlaneVolume
      simpa only [div_eq_mul_inv, Pi.add_apply] using
        (hA.add hAn).mul_const ((2 : ℂ)⁻¹)
    exact hw.aestronglyMeasurable.mul (hR.norm.pow 2)
  have hJ₀ (q : Plane) : 0 ≤ J q := mul_nonneg (hw₀ q) (sq_nonneg _)
  have hle (q : Plane) : J q ≤ (F q + F (-q)) / 2 := by
    refine (mul_le_mul_of_nonneg_left (whiteWickJointReal_bound A q) (hw₀ q)).trans_eq ?_
    dsimp [F]
    rw [hwNeg]
    ring
  have hD : Integrable (fun q => (F q + F (-q)) / 2) whiteWickPlaneVolume :=
    (hI.add hFneg).div_const 2
  have hJI := hD.mono' hJ (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (hJ₀ q)]; exact hle q)
  refine ⟨hJI, (integral_mono hJI hD hle).trans_eq ?_⟩
  rw [integral_div, integral_add hI hFneg, hEq]
  ring

private theorem jointReal_sub (A T : Plane → ℂ) (q : Plane) :
    whiteWickJointReal (A - T) q = whiteWickJointReal A q - whiteWickJointReal T q := by
  simp only [whiteWickJointReal, Pi.sub_apply, map_sub]
  ring

/-- Real finite products with the same two masks approximate the joint-real
part of the literal cut, at the exact pre-Cotton and pre-white readout weights. -/
theorem whiteWickPlaneMomentum_mask_real_product_weights (χ₁ χ₂ : Test)
    (hχ₁ : HasCompactSupport (χ₁ : Space3 → ℝ))
    (hχ₂ : HasCompactSupport (χ₂ : Space3 → ℝ))
    {M : Plane → ℂ} (hM : Integrable M whiteWickPlaneVolume)
    (hMS : ∀ᵐ p ∂whiteWickPlaneVolume, p ∉ Metric.closedBall (0 : Plane) 2 → M p = 0)
    (d e : ℕ) :
    ∃ (s : ℕ → Finset Plane) (z : ℕ → Plane → ℂ),
      (∀ n, (s n : Set Plane) ⊆ Metric.closedBall (0 : Plane) 2) ∧
      let X (p : Plane) (b : Bool) (q : Plane) :=
        transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 b) q.1
      let Y (p : Plane) (b : Bool) (q : Plane) :=
        transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 b) q.2
      let A (n : ℕ) (q : Plane) := ∑ p ∈ s n,
        (((z n p).re : ℂ) * (X p false q * Y p false q - X p true q * Y p true q) -
        ((z n p).im : ℂ) * (X p false q * Y p true q + X p true q * Y p false q))
      let T := whiteWickJointReal (whiteWickPlaneMomentum (fun x =>
        (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x))
      let E (n : ℕ) (q : Plane) :=
        whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖A n q - T q‖ ^ 2
      (∀ q, Tendsto (fun n => A n q) atTop (𝓝 (T q))) ∧
        (∀ n, Integrable (E n) whiteWickPlaneVolume) ∧
        Tendsto (fun n => ∫ q, E n q ∂whiteWickPlaneVolume) atTop (𝓝 0) := by
  classical
  obtain ⟨s, z, hs, hPoint, hI, hLim, _, _⟩ :=
    whiteWickPlaneMomentum_mask_product_readoutWeights χ₁ χ₂ hM hMS d e
  let F (n : ℕ) (p q : Plane) := z n p *
    (transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2))
  let U (n : ℕ) (q : Plane) := ∑ p ∈ s n, F n p q
  let T := whiteWickPlaneMomentum (fun x =>
    (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x)
  let w (q : Plane) := whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2
  let E (n : ℕ) (q : Plane) := w q * ‖U n q - T q‖ ^ 2
  let J (n : ℕ) (q : Plane) := w q * ‖whiteWickJointReal (U n) q - whiteWickJointReal T q‖ ^ 2
  have hUM (n : ℕ) : AEStronglyMeasurable (U n) whiteWickPlaneVolume := by
    apply Continuous.aestronglyMeasurable
    exact continuous_finsetSum _ fun p _ =>
      (((transformSchwartz χ₁).continuous.comp (continuous_fst.sub continuous_const)).mul
        ((transformSchwartz χ₂).continuous.comp (continuous_snd.sub continuous_const))).const_mul _
  have hTM := aestronglyMeasurable_of_tendsto_ae atTop hUM (ae_of_all _ hPoint)
  have hw : Measurable w := ((whiteWickReadoutWeight_measurable d).comp measurable_fst).mul
    ((whiteWickReadoutWeight_measurable e).comp measurable_snd)
  have hw0 (q : Plane) : 0 ≤ w q :=
    mul_nonneg (whiteWickReadoutWeight_nonneg _ _) (whiteWickReadoutWeight_nonneg _ _)
  have hwNeg (q : Plane) : w (-q) = w q := by simp [w, whiteWickReadoutWeight]
  have hContract (n : ℕ) : Integrable (J n) whiteWickPlaneVolume ∧
      (∫ q, J n q ∂whiteWickPlaneVolume) ≤ ∫ q, E n q ∂whiteWickPlaneVolume := by
    simpa only [J, E, jointReal_sub, Pi.sub_apply] using
      whiteWickJointReal_weighted_sq_le hw hw0 hwNeg ((hUM n).sub hTM) (hI n)
  refine ⟨s, z, hs, ?_⟩
  let V (n : ℕ) (q : Plane) := ∑ p ∈ s n, whiteWickJointReal (F n p) q
  have hsum (n : ℕ) (q : Plane) : V n q = whiteWickJointReal (U n) q := by
    simp only [V, whiteWickJointReal, U, map_sum]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hRewrite (n : ℕ) (q : Plane) :
      (∑ p ∈ s n,
        (((z n p).re : ℂ) *
          (transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 false) q.1 *
            transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 false) q.2 -
          transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 true) q.1 *
            transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 true) q.2) -
        ((z n p).im : ℂ) *
          (transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 false) q.1 *
            transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 true) q.2 +
          transformSchwartz (whiteWickMaskBranch χ₁ hχ₁ p.1 true) q.1 *
            transformSchwartz (whiteWickMaskBranch χ₂ hχ₂ p.2 false) q.2))) =
      whiteWickJointReal (U n) q := by
    rw [← hsum n q]
    apply Finset.sum_congr rfl
    intro p _
    exact (whiteWickJointReal_mask_product χ₁ χ₂ hχ₁ hχ₂ p q (z n p)).symm
  dsimp only
  simp_rw [hRewrite]
  refine ⟨fun q => ?_, fun n => (hContract n).1, ?_⟩
  · exact ((hPoint q).add (Complex.continuous_conj.continuousAt.tendsto.comp
      (hPoint (-q)))).div_const 2
  · change Tendsto (fun n => ∫ q, J n q ∂whiteWickPlaneVolume) atTop (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun n => integral_nonneg (fun q => mul_nonneg (hw0 q) (sq_nonneg _)))
      (fun n => (hContract n).2)

end QG.Scalar.Laboratory
