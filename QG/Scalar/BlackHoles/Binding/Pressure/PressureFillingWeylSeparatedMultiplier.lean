import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

/-! Rapid decay for separated Weyl symbols with a Fourier multiplier between
the two exact operators. -/

noncomputable section

open Filter FourierTransform Function Set
open QG.ScalarModel (Space3)
open MeasureTheory hiding average
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Binding.PressureFillingWeylSeparatedMultiplier

open PressureFillingSemiclassical (Spatial kernelOperator kernelOperator_inner kernelOperator_norm)
open PressureFillingWeylProduct PressureFillingWeylComposition
open PressureFillingWeylConjugateMotion
open PressureFillingWeylTraceRemainder (HasMomentumMultiplier)
open private average scale_half convolutionRow_integrable positionFourier_decay weight_even
  inverseWeight_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private momentumKernel_measurable momentumKernel_bound fourthWeight_memLp fourthWeight_integrable
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition
open private Symbol Index basis directional dx dp directional_smooth directional_compact
  directional_support phaseFactor phaseFactor_ne positionFourier_dx shifted integrated
  shifted_hasDerivAt shifted_control integrated_zero norm_combination_le convolutionEnvelope_nonneg
  productIntegrand_shifted from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSeparated
open private directional_motion_basis positionFourier_sum from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion

private abbrev μ : Measure Space3 := volume
private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def dm (m : Space3 → ℂ) (i : Index) : Space3 → ℂ :=
  fun ξ => fderiv ℝ m ξ (basis i)

private theorem dm_smooth {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m) (i : Index) :
    ContDiff ℝ ∞ (dm m i) :=
  (hm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dm_compact {m : Space3 → ℂ} (hm : HasCompactSupport m) (i : Index) :
    HasCompactSupport (dm m i) :=
  HasCompactSupport.fderiv_apply ℝ hm (basis i)

private theorem multiplier_along {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m)
    (ξ v : Space3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => m (ξ + s • v))
      (∑ i : Index, (⟪basis i,v⟫_ℝ : ℂ) * dm m i (ξ + t • v)) t := by
  let η := ξ + t • v
  let D := fderiv ℝ m η
  have hv : HasDerivAt (fun s : ℝ => ξ + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add ξ
  have h : HasDerivAt (fun s : ℝ => m (ξ + s • v)) (D v) t :=
    (hm.differentiable (by simp) η).hasFDerivAt.comp_hasDerivAt t hv
  convert h using 1
  change (∑ i : Index, (⟪basis i,v⟫_ℝ : ℂ) * dm m i η) = D v
  conv_rhs => rw [← basis.sum_repr' v, map_sum]
  simp only [map_smul, Complex.real_smul, D, dm]

private def weightedShift (a b : Symbol) (m : Space3 → ℂ) (ξ z w : Space3) (t : ℝ) : ℂ :=
  shifted a b ξ z w t * m (ξ + t • ((2 : ℝ) • w - z))

private def weightedIntegral (a b : Symbol) (m : Space3 → ℂ) (ξ z : Space3) (t : ℝ) : ℂ :=
  ∫ w, weightedShift a b m ξ z w t

set_option maxHeartbeats 800000 in
/-- The multiplier derivative uses the sum of the two displacements. Move
each displacement to the position derivative of the corresponding Fourier
factor. All four terms retain the original phase-support separation. -/
private theorem weightedShift_hasDerivAt {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) (hm : ContDiff ℝ ∞ m)
    (ξ z w : Space3) (t : ℝ) :
    HasDerivAt (weightedShift a b m ξ z w)
      (phaseFactor⁻¹ * ((∑ i : Index,
        (weightedShift (dp a i) (dx b i) m ξ z w t -
          weightedShift (dx a i) (dp b i) m ξ z w t)) +
        ∑ i : Index, (weightedShift a (dx b i) (dm m i) ξ z w t -
          weightedShift (dx a i) b (dm m i) ξ z w t))) t := by
  have h := (shifted_hasDerivAt ha hca hb hcb ξ z w t).mul
    (multiplier_along hm ξ ((2 : ℝ) • w - z) t)
  unfold weightedShift
  convert h using 1
  rw [show (2 : ℝ) • w - z = w + (w-z) by module]
  simp only [shifted, positionFourier_dx ha hca, positionFourier_dx hb hcb, inner_neg_right,
    inner_add_right, Complex.ofReal_neg, Complex.ofReal_add, mul_add, mul_assoc, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [phaseFactor_ne]
  ring

private theorem multiplier_bound {m : Space3 → ℂ} (hm : Continuous m)
    (hcm : HasCompactSupport m) : ∃ M ≥ 0, ∀ ξ, ‖m ξ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hcm.exists_bound_of_continuous hm
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private theorem weightedShift_control {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : Continuous m) (hcm : HasCompactSupport m) :
    ∃ C ≥ 0, ∀ ξ z t, Measurable (fun w => weightedShift a b m ξ z w t) ∧
      ∀ w, ‖weightedShift a b m ξ z w t‖ ≤ C * (inverseWeight 4 w * inverseWeight 4 (w-z)) := by
  obtain ⟨C, hC, h⟩ := shifted_control ha hca hb hcb
  obtain ⟨M, hM, hmb⟩ := multiplier_bound hm hcm
  refine ⟨C * M, mul_nonneg hC hM, fun ξ z t => ⟨?_, fun w => ?_⟩⟩
  · have harg : Continuous (fun w : Space3 => ξ + t • ((2 : ℝ) • w - z)) := by fun_prop
    exact (h ξ z t).1.mul (hm.comp harg).measurable
  · rw [weightedShift, norm_mul]
    exact (mul_le_mul ((h ξ z t).2 w) (hmb _) (norm_nonneg _)
      (mul_nonneg hC (mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _)))).trans_eq (by ring)

private theorem weightedShift_integrable {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : Continuous m) (hcm : HasCompactSupport m) (ξ z : Space3) (t : ℝ) :
    Integrable (fun w => weightedShift a b m ξ z w t) := by
  obtain ⟨C, _, h⟩ := weightedShift_control ha hca hb hcb hm hcm
  exact ((convolutionRow_integrable z).const_mul C).mono'
    (h ξ z t).1.aestronglyMeasurable (ae_of_all _ (h ξ z t).2)

private theorem weightedIntegral_zero {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hsep : Disjoint (tsupport a) (tsupport b)) (ξ z : Space3) :
    weightedIntegral a b m ξ z 0 = 0 := by
  simp only [weightedIntegral, weightedShift, zero_smul, add_zero, integral_mul_const]
  change integrated a b ξ z 0 * m ξ = 0
  rw [integrated_zero ha hca hb hcb hsep, zero_mul]

private theorem weightedSum_control {a b : Index → Symbol} {m : Index → Space3 → ℂ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hca : ∀ i, HasCompactSupport (a i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hcb : ∀ i, HasCompactSupport (b i))
    (hm : ∀ i, Continuous (m i)) (hcm : ∀ i, HasCompactSupport (m i)) :
    ∃ C ≥ 0, ∀ ξ z t, let F (w : Space3) := ∑ i, weightedShift (a i) (b i) (m i) ξ z w t
      Integrable F ∧ (∀ w, ‖F w‖ ≤ C * (inverseWeight 4 w * inverseWeight 4 (w-z))) ∧
        (∫ w, F w) = ∑ i, weightedIntegral (a i) (b i) (m i) ξ z t := by
  choose D hD h using fun i => weightedShift_control (ha i) (hca i) (hb i) (hcb i) (hm i) (hcm i)
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hD i), fun ξ z t => ?_⟩
  have hI (i : Index) (_ : i ∈ Finset.univ) : Integrable (fun w =>
      weightedShift (a i) (b i) (m i) ξ z w t) :=
    ((convolutionRow_integrable z).const_mul (D i)).mono'
      (h i ξ z t).1.aestronglyMeasurable (ae_of_all _ (h i ξ z t).2)
  refine ⟨integrable_finsetSum _ hI, fun w => ?_, integral_finsetSum _ hI⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i ξ z t).2 w)

set_option maxHeartbeats 800000 in
private theorem weightedIntegral_hasDerivAt {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : ContDiff ℝ ∞ m) (hcm : HasCompactSupport m) (ξ z : Space3) (t : ℝ) :
    HasDerivAt (weightedIntegral a b m ξ z)
      (phaseFactor⁻¹ * ((∑ i : Index,
        (weightedIntegral (dp a i) (dx b i) m ξ z t -
          weightedIntegral (dx a i) (dp b i) m ξ z t)) +
        ∑ i : Index, (weightedIntegral a (dx b i) (dm m i) ξ z t -
          weightedIntegral (dx a i) b (dm m i) ξ z t))) t := by
  have hdpa (i : Index) := directional_smooth ha (0,basis i)
  have hdxa (i : Index) := directional_smooth ha (basis i,0)
  have hdrb (i : Index) := directional_smooth hb (basis i,0)
  have hdqb (i : Index) := directional_smooth hb (0,basis i)
  have hcdpa (i : Index) := directional_compact hca (0,basis i)
  have hcdxa (i : Index) := directional_compact hca (basis i,0)
  have hcdrb (i : Index) := directional_compact hcb (basis i,0)
  have hcdqb (i : Index) := directional_compact hcb (0,basis i)
  obtain ⟨C₁, hC₁, h₁⟩ := weightedSum_control hdpa hcdpa hdrb hcdrb (fun _ => hm.continuous) (fun _ => hcm)
  obtain ⟨C₂, hC₂, h₂⟩ := weightedSum_control hdxa hcdxa hdqb hcdqb (fun _ => hm.continuous) (fun _ => hcm)
  obtain ⟨C₃, hC₃, h₃⟩ := weightedSum_control (fun _ => ha) (fun _ => hca) hdrb hcdrb
    (fun i => (dm_smooth hm i).continuous) (dm_compact hcm)
  obtain ⟨C₄, hC₄, h₄⟩ := weightedSum_control hdxa hcdxa (fun _ => hb) (fun _ => hcb)
    (fun i => (dm_smooth hm i).continuous) (dm_compact hcm)
  let F (s : ℝ) (w : Space3) := weightedShift a b m ξ z w s
  let F₁ (s : ℝ) (w : Space3) := ∑ i : Index, weightedShift (dp a i) (dx b i) m ξ z w s
  let F₂ (s : ℝ) (w : Space3) := ∑ i : Index, weightedShift (dx a i) (dp b i) m ξ z w s
  let F₃ (s : ℝ) (w : Space3) := ∑ i : Index, weightedShift a (dx b i) (dm m i) ξ z w s
  let F₄ (s : ℝ) (w : Space3) := ∑ i : Index, weightedShift (dx a i) b (dm m i) ξ z w s
  let F' (s : ℝ) (w : Space3) := phaseFactor⁻¹ * ((F₁ s w - F₂ s w) + (F₃ s w - F₄ s w))
  let C := ‖phaseFactor⁻¹‖ * ((C₁ + C₂) + (C₃ + C₄))
  let G (w : Space3) := C * (inverseWeight 4 w * inverseWeight 4 (w-z))
  have hG : Integrable G := (convolutionRow_integrable z).const_mul C
  have hFi (s : ℝ) : Integrable (F s) := weightedShift_integrable ha hca hb hcb hm.continuous hcm ξ z s
  have hI₁ : Integrable (F₁ t) := (h₁ ξ z t).1
  have hI₂ : Integrable (F₂ t) := (h₂ ξ z t).1
  have hI₃ : Integrable (F₃ t) := (h₃ ξ z t).1
  have hI₄ : Integrable (F₄ t) := (h₄ ξ z t).1
  have hF' : Integrable (F' t) := ((hI₁.sub hI₂).add (hI₃.sub hI₄)).const_mul _
  have hDom (w : Space3) (s : ℝ) : ‖F' s w‖ ≤ G w := by
    unfold F' G C
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [add_mul, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((h₁ ξ z s).2.1 w) ((h₂ ξ z s).2.1 w)))
      ((norm_sub_le _ _).trans (add_le_add ((h₃ ξ z s).2.1 w) ((h₄ ξ z s).2.1 w))))
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := (univ : Set ℝ)) univ_mem
    (Eventually.of_forall (fun s => (hFi s).aestronglyMeasurable)) (hFi t) hF'.aestronglyMeasurable
    (ae_of_all _ fun w s _ => hDom w s) hG
    (ae_of_all _ fun w s _ => by
      simpa only [F', F₁, F₂, F₃, F₄, Finset.sum_sub_distrib] using
        weightedShift_hasDerivAt ha hca hb hcb hm ξ z w s)).2
  change HasDerivAt (fun s => ∫ w, F s w) _ t
  convert hDiff using 1
  unfold F'
  rw [integral_const_mul]
  have hsplit : (∫ w, (F₁ t w - F₂ t w) + (F₃ t w - F₄ t w)) =
      ((∫ w, F₁ t w) - (∫ w, F₂ t w)) + ((∫ w, F₃ t w) - (∫ w, F₄ t w)) :=
    (integral_add (hI₁.sub hI₂) (hI₃.sub hI₄)).trans
      (congrArg₂ (· + ·) (integral_sub hI₁ hI₂) (integral_sub hI₃ hI₄))
  have hS₁ : (∫ w, F₁ t w) = ∑ i : Index, weightedIntegral (dp a i) (dx b i) m ξ z t :=
    (h₁ ξ z t).2.2
  have hS₂ : (∫ w, F₂ t w) = ∑ i : Index, weightedIntegral (dx a i) (dp b i) m ξ z t :=
    (h₂ ξ z t).2.2
  have hS₃ : (∫ w, F₃ t w) = ∑ i : Index, weightedIntegral a (dx b i) (dm m i) ξ z t :=
    (h₃ ξ z t).2.2
  have hS₄ : (∫ w, F₄ t w) = ∑ i : Index, weightedIntegral (dx a i) b (dm m i) ξ z t :=
    (h₄ ξ z t).2.2
  simp only [hsplit, Finset.sum_sub_distrib, hS₁, hS₂, hS₃, hS₄]

private theorem weightedIntegral_right_sum {a : Symbol} {b : Index → Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hcb : ∀ i, HasCompactSupport (b i))
    (hm : Continuous m) (hcm : HasCompactSupport m)
    (c : Index → ℝ) (ξ z : Space3) (t : ℝ) :
    weightedIntegral a (∑ i, c i • b i) m ξ z t = ∑ i, c i • weightedIntegral a (b i) m ξ z t := by
  let F (i : Index) (w : Space3) := c i • weightedShift a (b i) m ξ z w t
  have hFi (i : Index) (_ : i ∈ Finset.univ) : Integrable (F i) :=
    (weightedShift_integrable ha hca (hb i) (hcb i) hm hcm ξ z t).smul (c i)
  unfold weightedIntegral
  calc
    _ = ∫ w, ∑ i, F i w := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        simp only [F, weightedShift, shifted, positionFourier_sum hb hcb, Finset.mul_sum,
          mul_smul_comm, Finset.sum_mul, smul_mul_assoc]
    _ = ∑ i, ∫ w, F i w := integral_finsetSum Finset.univ hFi
    _ = _ := by simp only [F, integral_smul]

private theorem weightedIntegral_directional_motion_bound {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b)
    (hcb : HasCompactSupport b) (hm : Continuous m) (hcm : HasCompactSupport m)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (ξ z : Space3) (t : ℝ) {u : Space3}
    (hu : ‖u‖ ≤ 1) (E : Space3 →L[ℝ] Space3 × Space3)
    (hE : ∀ v, (R.symm (E v).1,R.symm (E v).2) = E (R.symm v))
    {C : Index → ℝ} {W : ℝ}
    (h : ∀ i, ‖weightedIntegral a (motionSymbol R y (directional b (E (basis i)))) m ξ z t‖ ≤ C i * W) :
    ‖weightedIntegral a (directional (motionSymbol R y b) (E u)) m ξ z t‖ ≤ (∑ i, C i) * W := by
  have hs (i : Index) : ContDiff ℝ ∞ (motionSymbol R y (directional b (E (basis i)))) :=
    (motionSymbol_smooth_compact (directional_smooth hb _) (directional_compact hcb _) R y).1
  have hc (i : Index) : HasCompactSupport (motionSymbol R y (directional b (E (basis i)))) :=
    (motionSymbol_smooth_compact (directional_smooth hb _) (directional_compact hcb _) R y).2
  rw [directional_motion_basis hb R y u E hE, weightedIntegral_right_sum ha hca hs hc hm hcm, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hi : |⟪basis i,R.symm u⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      (by simpa only [basis.norm_eq_one, R.symm.norm_map, one_mul] using hu)
  exact ((mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans_eq (one_mul _)).trans (h i)

private theorem weightedIntegral_motion_order_zero {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : Continuous m) (hcm : HasCompactSupport m) :
    ∃ C ≥ 0, ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y ξ z : Space3) (t : ℝ),
      ‖weightedIntegral a (motionSymbol R y b) m ξ z t‖ ≤ C * convolutionEnvelope z := by
  obtain ⟨A, hA, hAb⟩ := positionFourier_decay ha hca 4
  obtain ⟨B, hB, hBb⟩ := positionFourier_decay hb hcb 4
  obtain ⟨M, hM, hMb⟩ := multiplier_bound hm hcm
  refine ⟨A * B * M, mul_nonneg (mul_nonneg hA hB) hM, fun R y ξ z t => ?_⟩
  have h (w : Space3) : ‖weightedShift a (motionSymbol R y b) m ξ z w t‖ ≤
      (A * B * M) * (inverseWeight 4 w * inverseWeight 4 (w-z)) := by
    rw [weightedShift, shifted, norm_mul, norm_mul, norm_positionFourier_motion]
    have h := mul_le_mul (hAb (-w) (ξ + t • (w-z)))
      (hBb (R.symm (w-z)) (R.symm (ξ+t • w)))
      (norm_nonneg _) (mul_nonneg hA (inverseWeight_nonneg _ _))
    rw [weight_even] at h
    rw [show inverseWeight 4 (R.symm (w-z)) = inverseWeight 4 (w-z) by
      simp only [inverseWeight, LinearIsometryEquiv.norm_map]] at h
    refine (mul_le_mul h (hMb _) (norm_nonneg _) ?_).trans_eq (by ring)
    exact mul_nonneg (mul_nonneg hA (inverseWeight_nonneg _ _))
      (mul_nonneg hB (inverseWeight_nonneg _ _))
  exact (norm_integral_le_of_norm_le ((convolutionRow_integrable z).const_mul (A * B * M))
    (ae_of_all _ h)).trans_eq (integral_const_mul _ _)

set_option maxHeartbeats 1400000 in
private theorem weightedIntegral_motion_decay (N : ℕ) {a b : Symbol} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : ContDiff ℝ ∞ m) (hcm : HasCompactSupport m)
    {allowed : (Space3 ≃ₗᵢ[ℝ] Space3) → Space3 → Prop}
    (hsep : ∀ R y, allowed R y → Disjoint (tsupport a) (tsupport (motionSymbol R y b))) :
    ∃ C ≥ 0, ∀ R y, allowed R y → ∀ ξ z t, 0 ≤ t →
      ‖weightedIntegral a (motionSymbol R y b) m ξ z t‖ ≤ C * (t ^ N * convolutionEnvelope z) := by
  induction N generalizing a b m with
  | zero =>
    obtain ⟨C, hC, h⟩ := weightedIntegral_motion_order_zero ha hca hb hcb hm.continuous hcm
    exact ⟨C, hC, fun R y _ ξ z t _ => by simpa using h R y ξ z t⟩
  | succ N ih =>
    have hsep' {a' b' : Symbol} (h₁ : tsupport a' ⊆ tsupport a)
        (h₂ : tsupport b' ⊆ tsupport b) (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : allowed R y) :
        Disjoint (tsupport a') (tsupport (motionSymbol R y b')) := by
      refine (hsep R y hy).mono h₁ ?_
      simp only [motionSymbol_tsupport]
      exact preimage_mono h₂
    choose A hA hAb using fun (i j : Index) =>
      ih (directional_smooth ha (0,basis i)) (directional_compact hca (0,basis i))
        (directional_smooth hb (basis j,0)) (directional_compact hcb (basis j,0)) hm hcm
        (hsep' (directional_support a (0,basis i)) (directional_support b (basis j,0)))
    choose B hB hBb using fun (i j : Index) =>
      ih (directional_smooth ha (basis i,0)) (directional_compact hca (basis i,0))
        (directional_smooth hb (0,basis j)) (directional_compact hcb (0,basis j)) hm hcm
        (hsep' (directional_support a (basis i,0)) (directional_support b (0,basis j)))
    choose D hD hDb using fun (i j : Index) =>
      ih ha hca (directional_smooth hb (basis j,0)) (directional_compact hcb (basis j,0))
        (dm_smooth hm i) (dm_compact hcm i) (hsep' Subset.rfl (directional_support b (basis j,0)))
    choose E hE hEb using fun i : Index =>
      ih (directional_smooth ha (basis i,0)) (directional_compact hca (basis i,0)) hb hcb
        (dm_smooth hm i) (dm_compact hcm i) (hsep' (directional_support a (basis i,0)) Subset.rfl)
    let C₁ := ‖phaseFactor⁻¹‖ * ∑ i, ((∑ j, A i j) + (∑ j, B i j))
    let C₂ := ‖phaseFactor⁻¹‖ * ∑ i, ((∑ j, D i j) + E i)
    let C := C₁ + C₂
    have hC : 0 ≤ C := add_nonneg
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        add_nonneg (Finset.sum_nonneg fun j _ => hA i j) (Finset.sum_nonneg fun j _ => hB i j)))
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        add_nonneg (Finset.sum_nonneg fun j _ => hD i j) (hE i)))
    refine ⟨C, hC, fun R y hy ξ z t ht => ?_⟩
    obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hb hcb R y
    have hleft (i : Index) (s : ℝ) (hs : 0 ≤ s) :
        ‖weightedIntegral (dp a i) (dx (motionSymbol R y b) i) m ξ z s‖ ≤
          (∑ j, A i j) * (s ^ N * convolutionEnvelope z) :=
      weightedIntegral_directional_motion_bound (directional_smooth ha (0,basis i))
        (directional_compact hca (0,basis i)) hb hcb hm.continuous hcm R y ξ z s (basis.norm_eq_one i).le
        (ContinuousLinearMap.inl ℝ Space3 Space3) (fun v => by simp)
        (fun j => hAb i j R y hy ξ z s hs)
    have hright (i : Index) (s : ℝ) (hs : 0 ≤ s) :
        ‖weightedIntegral (dx a i) (dp (motionSymbol R y b) i) m ξ z s‖ ≤
          (∑ j, B i j) * (s ^ N * convolutionEnvelope z) :=
      weightedIntegral_directional_motion_bound (directional_smooth ha (basis i,0))
        (directional_compact hca (basis i,0)) hb hcb hm.continuous hcm R y ξ z s (basis.norm_eq_one i).le
        (ContinuousLinearMap.inr ℝ Space3 Space3) (fun v => by simp)
        (fun j => hBb i j R y hy ξ z s hs)
    have hmid (i : Index) (s : ℝ) (hs : 0 ≤ s) :
        ‖weightedIntegral a (dx (motionSymbol R y b) i) (dm m i) ξ z s‖ ≤
          (∑ j, D i j) * (s ^ N * convolutionEnvelope z) :=
      weightedIntegral_directional_motion_bound ha hca hb hcb (dm_smooth hm i).continuous
        (dm_compact hcm i) R y ξ z s (basis.norm_eq_one i).le
        (ContinuousLinearMap.inl ℝ Space3 Space3) (fun v => by simp)
        (fun j => hDb i j R y hy ξ z s hs)
    have hDer (s : ℝ) := weightedIntegral_hasDerivAt ha hca hms hmc hm hcm ξ z s
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := t) (C := C * (t ^ N * convolutionEnvelope z))
      (fun s _ => (hDer s).hasDerivWithinAt)
      (fun s hs => by
        rw [mul_add]
        have h₁ := norm_combination_le (fun i => hleft i s hs.1) (fun i => hright i s hs.1)
        have h₂ := norm_combination_le (fun i => hmid i s hs.1) (fun i => hEb i R y hy ξ z s hs.1)
        refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs.1 hs.2.le _) (convolutionEnvelope_nonneg z)) hC)
      t ⟨ht, le_rfl⟩
    rw [weightedIntegral_zero ha hca hms hmc (hsep R y hy), sub_zero, sub_zero] at h
    exact h.trans_eq (by rw [pow_succ]; ring)

private def middleKernel (m : Space3 → ℂ) (f : Space3 → Space3 → ℂ) (K : ℝ)
    (q : Space3 × Space3) : ℂ :=
  m (average K q.1 0) * momentumKernel f K q

private theorem middleKernel_measurable {m : Space3 → ℂ} (hm : Continuous m)
    {f : Space3 → Space3 → ℂ} {A L : ℝ} (hf : FourierJet f A L) (K : ℝ) :
    Measurable (middleKernel m f K) := by
  have h : Continuous (fun q : Space3 × Space3 => average K q.1 0) := by
    unfold average
    fun_prop
  exact (hm.comp h).measurable.mul (momentumKernel_measurable hf K)

private theorem average_middle {K : ℝ} (hK : 0 < K) (p z w : Space3) :
    average K (p+w) 0 = average K p z + (Real.pi / K) • ((2 : ℝ) • w-z) := by
  rw [← scale_half hK]
  simp only [average, smul_zero, add_zero, smul_add, smul_sub, smul_smul, div_eq_mul_inv]
  module

private theorem composedKernel_weighted {a b : Symbol} {m : Space3 → ℂ}
    {K : ℝ} (hK : 0 < K) (p z : Space3) :
    composedKernel (momentumKernel (positionFourier a) K) (middleKernel m (positionFourier b) K)
      (p,z) = weightedIntegral a b m (average K p z) z (Real.pi / K) := by
  unfold composedKernel weightedIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change momentumKernel (positionFourier a) K (p,w) *
      (m (average K (p+w) 0) * momentumKernel (positionFourier b) K (p+w,z-w)) =
      weightedShift a b m (average K p z) z w (Real.pi / K)
    rw [weightedShift, ← productIntegrand_shifted hK p z w, ← average_middle hK p z w]
    unfold productIntegrand
    ring

private theorem composedKernel_measurable {k l : Space3 × Space3 → ℂ}
    (hk : Measurable k) (hl : Measurable l) : Measurable (composedKernel k l) := by
  have h₁ : Measurable (fun q : (Space3 × Space3) × Space3 => (q.1.1,q.2)) := by fun_prop
  have h₂ : Measurable (fun q : (Space3 × Space3) × Space3 => (q.1.1+q.2,q.1.2-q.2)) := by fun_prop
  exact ((hk.comp h₁).mul (hl.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable

private theorem fourier_middleWeyl_eq {b : Symbol} {m : Space3 → ℂ}
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) {B L M K : ℝ}
    (hj : FourierJet (positionFourier b) B L) (hm : Continuous m) (hK : 0 < K)
    {G S : Spatial →L[ℂ] Spatial} (hG : HasMomentumMultiplier m K G) (hS : HasPositionWeylKernel b K S)
    (u : Spatial) (hle : ∀ p z, ‖middleKernel m (positionFourier b) K (p,z)‖ ≤ (M * B) * inverseWeight 4 z) :
    (𝓕 (G (S u)) : Spatial) =
      kernelOperator (middleKernel_measurable hm hj K) (fourthWeight_integrable.const_mul (M * B)) hle (𝓕 u) := by
  let k := momentumKernel (positionFourier b) K
  let I := fourthWeight_integrable.const_mul (M * B)
  have hrow : (momentumOperator hj K (𝓕 u) : Space3 → ℂ) =ᵐ[μ] rowRead k (𝓕 u) :=
    kernelOperator_ae_rowRead (momentumKernel_measurable hj K)
      (fourthWeight_integrable.const_mul B) (momentumKernel_bound hj K) _
  have hmul := hG (S u)
  rw [weylFourier_intertwines hb hcb hj hK hS u] at hmul
  apply Lp.ext
  filter_upwards [hmul, hrow,
    kernelOperator_ae_rowRead (middleKernel_measurable hm hj K) I hle (𝓕 u)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp only [rowRead, ← integral_const_mul, k, middleKernel, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- An exact Fourier multiplier can be inserted between the separated Weyl
operators. A single constant works for all allowed motions and all scales. -/
theorem weylPosition_separated_multiplier_motion_norm_uniform (N : ℕ)
    {a b : Space3 × Space3 → ℂ} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : ContDiff ℝ ∞ m) (hcm : HasCompactSupport m)
    {allowed : (Space3 ≃ₗᵢ[ℝ] Space3) → Space3 → Prop}
    (hsep : ∀ R y, allowed R y → Disjoint (tsupport a) (tsupport (motionSymbol R y b))) :
    ∃ C ≥ 0, ∀ R y, allowed R y → ∀ K > 0, ∀ T G S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasMomentumMultiplier m K G →
      HasPositionWeylKernel (motionSymbol R y b) K S → ‖T.comp (G.comp S)‖ ≤ C / K ^ N := by
  obtain ⟨D, hD, h⟩ := weightedIntegral_motion_decay N ha hca hb hcb hm hcm hsep
  obtain ⟨A, L, hja⟩ := positionFourier_jet ha hca
  obtain ⟨M, hM, hMb⟩ := multiplier_bound hm.continuous hcm
  let I := ∫ z, convolutionEnvelope z
  let C := D * Real.pi ^ N * I
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD (pow_nonneg Real.pi_pos.le _))
    (integral_nonneg convolutionEnvelope_nonneg)
  refine ⟨C, hC, fun R y hy K hK T G S hT hG hS => ?_⟩
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hb hcb R y
  obtain ⟨B, L', hjb⟩ := positionFourier_jet hms hmc
  let k := momentumKernel (positionFourier a) K
  let l := middleKernel m (positionFourier (motionSymbol R y b)) K
  have hk : Measurable k := momentumKernel_measurable hja K
  have hl : Measurable l := middleKernel_measurable hm.continuous hjb K
  have hle (p z : Space3) : ‖l (p,z)‖ ≤ (M * B) * inverseWeight 4 z := by
    dsimp only [l]
    rw [middleKernel, norm_mul]
    exact (mul_le_mul (hMb _) (momentumKernel_bound hjb K p z) (norm_nonneg _) hM).trans_eq
      (by ring)
  have hbound (p z : Space3) : ‖composedKernel k l (p,z)‖ ≤
      (D * Real.pi ^ N / K ^ N) * convolutionEnvelope z := by
    dsimp only [k, l]
    rw [composedKernel_weighted hK p z]
    exact (h R y hy (average K p z) z (Real.pi / K) (div_nonneg Real.pi_pos.le hK.le)).trans_eq
      (by rw [div_pow]; ring)
  have hme := composedKernel_measurable hk hl
  have hI := convolutionEnvelope_integral.1.const_mul (D * Real.pi ^ N / K ^ N)
  let E := kernelOperator hme hI hbound
  have hE : ‖E‖ ≤ C / K ^ N := by
    refine (kernelOperator_norm hme hI hbound).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [C, I]
    ring
  have hp : (momentumOperator hja K).comp
      (kernelOperator hl (fourthWeight_integrable.const_mul (M * B)) hle) = E :=
    kernelOperator_comp_eq hk hl (fourthWeight_integrable.const_mul A)
      (fourthWeight_integrable.const_mul (M * B)) (fourthWeight_memLp.const_mul (M * B))
      (momentumKernel_bound hja K) hle hme hI hbound
  refine (T.comp (G.comp S)).opNorm_le_bound (div_nonneg hC (pow_nonneg hK.le _)) fun w => ?_
  have he : (𝓕 ((T.comp (G.comp S)) w) : Spatial) = E (𝓕 w) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      weylFourier_intertwines ha hca hja hK hT,
      fourier_middleWeyl_eq hms hmc hjb hm.continuous hK hG hS w hle]
    exact DFunLike.congr_fun hp _
  calc
    ‖(T.comp (G.comp S)) w‖ = ‖(𝓕 ((T.comp (G.comp S)) w) : Spatial)‖ :=
      (Lp.norm_fourier_eq _).symm
    _ = ‖E (𝓕 w)‖ := congrArg norm he
    _ ≤ C / K ^ N * ‖𝓕 w‖ := E.le_of_opNorm_le hE _
    _ = _ := by rw [Lp.norm_fourier_eq]

/-- Arbitrary-order norm bound for two fixed separated Weyl symbols, with a
compact smooth Fourier multiplier at the literal intermediate momentum. -/
theorem weylPosition_separated_multiplier_norm (N : ℕ)
    {a b : Space3 × Space3 → ℂ} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : ContDiff ℝ ∞ m) (hcm : HasCompactSupport m)
    (hsep : Disjoint (tsupport a) (tsupport b)) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T G S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasMomentumMultiplier m K G →
      HasPositionWeylKernel b K S → ‖T.comp (G.comp S)‖ ≤ C / K ^ N := by
  let R := LinearIsometryEquiv.refl ℝ Space3
  have hI : motionSymbol R 0 b = b := by
    funext q
    change b (R.symm (q.1-0),R.symm q.2) = b q
    rw [sub_zero]
    rfl
  have hs R' y (hy : R' = R ∧ y = 0) :
      Disjoint (tsupport a) (tsupport (motionSymbol R' y b)) := by
    rw [hy.1, hy.2, hI]
    exact hsep
  obtain ⟨C, hC, h⟩ := weylPosition_separated_multiplier_motion_norm_uniform N ha hca hb hcb hm hcm
    (allowed := fun R' y => R' = R ∧ y = 0) hs
  refine ⟨C, hC, ?_⟩
  simpa only [hI] using h R 0 ⟨rfl,rfl⟩

/-- The conjugate cross block with the actual middle multiplier before the
rotated then translated wave. The constant is uniform on the motion guard. -/
theorem weylPosition_motion_multiplier_cross_norm_uniform (N : ℕ)
    {a b : Space3 × Space3 → ℂ} {m : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hm : ContDiff ℝ ∞ m) (hcm : HasCompactSupport m)
    {r α β δ : ℝ} (hδ : 0 ≤ δ)
    (hsa : tsupport a ⊆ positivePhaseBox r α β δ)
    (hsb : tsupport b ⊆ positivePhaseBox r α β δ) :
    ∃ C ≥ 0, ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), ‖y‖ * β ≤ δ →
      ∀ K > 0, ∀ T G S : Spatial →L[ℂ] Spatial,
        HasPositionWeylKernel a K T → HasMomentumMultiplier m K G →
        HasPositionWeylKernel (conjugateSymbol b) K S →
        ‖T.comp (G.comp ((positionMotion R y).toContinuousLinearMap.comp S))‖ ≤ C / K ^ N := by
  obtain ⟨hbs, hbc⟩ := conjugateSymbol_smooth_compact hb hcb
  have hsep (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3) (hy : ‖y‖ * β ≤ δ) :
      Disjoint (tsupport a) (tsupport (motionSymbol R y (conjugateSymbol b))) := by
    rw [motionSymbol_tsupport, conjugateSymbol_tsupport]
    exact (phaseBoxes_separated hδ R y hy).mono hsa (preimage_mono (preimage_mono hsb))
  obtain ⟨C, hC, h⟩ := weylPosition_separated_multiplier_motion_norm_uniform N ha hca hbs hbc
    hm hcm (allowed := fun _ y => ‖y‖ * β ≤ δ) hsep
  refine ⟨C, hC, fun R y hy K hK T G S hT hG hS => ?_⟩
  obtain ⟨hms, hmc⟩ := motionSymbol_smooth_compact hbs hbc R y
  obtain ⟨S', hS'⟩ := weylPosition_kernel_exists hms hmc hK
  refine (T.comp (G.comp ((positionMotion R y).toContinuousLinearMap.comp S))).opNorm_le_bound
    (div_nonneg hC (pow_nonneg hK.le _)) fun u => ?_
  change ‖T (G (positionMotion R y (S u)))‖ ≤ C / K ^ N * ‖u‖
  rw [← weylPosition_motion_intertwines hbs hbc hK R y hS hS' u,
    ← (positionMotion R y).norm_map u]
  exact (T.comp (G.comp S')).le_of_opNorm_le (h R y hy K hK T G S' hT hG hS') _

end QG.Scalar.Binding.PressureFillingWeylSeparatedMultiplier
