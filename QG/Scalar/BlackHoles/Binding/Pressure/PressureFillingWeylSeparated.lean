import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition

/-! Rapid decay of the literal Weyl product for separated phase-space symbols. -/

noncomputable section

open Filter FourierTransform Function Set QG.ScalarModel
open MeasureTheory hiding average
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Binding.PressureFillingWeylSeparated

open PressureFillingSemiclassical (Spatial kernelOperator kernelOperator_inner kernelOperator_norm)
open PressureFillingWeylProduct PressureFillingWeylComposition
open private average average_first average_second scale_half compactPositionSlice smoothPositionSlice
  inverseWeight_nonneg weight_even convolutionRow_integrable
  positionFourier_decay positionFourier_measurable positionFourier_hasFDerivAt
  positionFourierDerivative positionFourierDerivative_integrable fourierPhase
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private momentumProduct_control from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition

private abbrev Symbol := Space3 × Space3 → ℂ
private abbrev Index := Fin (Module.finrank ℝ Space3)
private abbrev basis := stdOrthonormalBasis ℝ Space3

private def directional (a : Symbol) (v : Space3 × Space3) : Symbol :=
  fun q => fderiv ℝ a q v

private abbrev dx (a : Symbol) (i : Index) := directional a (basis i, 0)
private abbrev dp (a : Symbol) (i : Index) := directional a (0, basis i)

private theorem directional_smooth {a : Symbol} (ha : ContDiff ℝ ∞ a) (v : Space3 × Space3) :
    ContDiff ℝ ∞ (directional a v) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem directional_compact {a : Symbol} (ha : HasCompactSupport a)
    (v : Space3 × Space3) : HasCompactSupport (directional a v) :=
  HasCompactSupport.fderiv_apply ℝ ha v

private theorem directional_support (a : Symbol) (v : Space3 × Space3) :
    tsupport (directional a v) ⊆ tsupport a :=
  tsupport_fderiv_apply_subset ℝ v

private def phaseFactor : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem phaseFactor_ne : phaseFactor ≠ 0 := by
  unfold phaseFactor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem positionFourier_dx {a : Symbol} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (i : Index) (d ξ : Space3) :
    positionFourier (dx a i) d ξ =
      phaseFactor * (⟪basis i, d⟫_ℝ : ℂ) * positionFourier a d ξ := by
  let f : Space3 → ℂ := fun x => a (x, ξ)
  have hs := smoothPositionSlice ha ξ
  have hcs := compactPositionSlice hc ξ
  have hf : Integrable f := hs.continuous.integrable_of_hasCompactSupport hcs
  have hf' : Integrable (fderiv ℝ f) := (hs.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (HasCompactSupport.fderiv ℝ hcs)
  have heq (x : Space3) : fderiv ℝ f x (basis i) = dx a i (x, ξ) := by
    have h₁ := (ha.differentiable (by simp) (x, ξ)).hasFDerivAt
    have h₂ : HasFDerivAt (fun y : Space3 => (y, ξ)) (ContinuousLinearMap.inl ℝ Space3 Space3) x :=
      hasFDerivAt_prodMk_left x ξ
    exact congrArg (fun L : Space3 →L[ℝ] ℂ => L (basis i)) (h₁.comp x h₂).fderiv
  have h := congrArg (fun L : Space3 →L[ℝ] ℂ => L (basis i))
    (congrFun (Real.fourier_fderiv hf (hs.differentiable (by simp)) hf') d)
  rw [Real.fourier_continuousLinearMap_apply hf'] at h
  simp only [VectorFourier.fourierSMulRight, smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, heq] at h
  change positionFourier (dx a i) d ξ =
    -(2 * (Real.pi : ℂ) * Complex.I) • ((-⟪d, basis i⟫_ℝ) • positionFourier a d ξ) at h
  simpa only [phaseFactor, real_inner_comm d (basis i), Complex.real_smul, Complex.ofReal_neg,
    smul_eq_mul, mul_neg, neg_mul, neg_neg, mul_assoc] using h

private theorem positionFourier_along {a : Symbol} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (d ξ v : Space3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => positionFourier a d (ξ + s • v))
      (∑ i : Index, (⟪basis i, v⟫_ℝ : ℂ) * positionFourier (dp a i) d (ξ + t • v)) t := by
  let η := ξ + t • v
  let D : Space3 →L[ℝ] ℂ := ∫ x, positionFourierDerivative a d η x
  have h : HasDerivAt (fun s : ℝ => positionFourier a d (ξ + s • v)) (D v) t := by
    have hv : HasDerivAt (fun s : ℝ => ξ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add ξ
    exact (positionFourier_hasFDerivAt ha hc d η).comp_hasDerivAt t hv
  have hi (i : Index) : D (basis i) = positionFourier (dp a i) d η := by
    rw [show D = _ from rfl, ContinuousLinearMap.integral_apply (positionFourierDerivative_integrable ha hc d η),
      positionFourier, Real.fourier_eq']
    rfl
  convert h using 1
  conv_rhs => rw [← basis.sum_repr' v, map_sum]
  simp only [map_smul, hi, Complex.real_smul, η]

private def shifted (a b : Symbol) (ξ z w : Space3) (t : ℝ) : ℂ :=
  positionFourier a (-w) (ξ + t • (w - z)) *
    positionFourier b (w - z) (ξ + t • w)

private def integrated (a b : Symbol) (ξ z : Space3) (t : ℝ) : ℂ :=
  ∫ w, shifted a b ξ z w t

/-- Each momentum displacement differentiates the opposite Fourier factor in
position. The opposite signs come from the frequencies `-w` and `w - z`. -/
private theorem shifted_hasDerivAt {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (ξ z w : Space3) (t : ℝ) :
    HasDerivAt (shifted a b ξ z w)
      (phaseFactor⁻¹ * ∑ i : Index,
        (shifted (dp a i) (dx b i) ξ z w t - shifted (dx a i) (dp b i) ξ z w t)) t := by
  have h := (positionFourier_along ha hca (-w) ξ (w - z) t).mul
    (positionFourier_along hb hcb (w - z) ξ w t)
  unfold shifted
  convert h using 1
  simp only [positionFourier_dx ha hca, positionFourier_dx hb hcb, inner_neg_right,
    Complex.ofReal_neg, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1 with i
  field_simp [phaseFactor_ne]
  ring

set_option maxHeartbeats 800000 in
private theorem shifted_control {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ C ≥ 0, ∀ ξ z t, Measurable (fun w => shifted a b ξ z w t) ∧
      ∀ w, ‖shifted a b ξ z w t‖ ≤ C * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
  obtain ⟨A, hA, hAb⟩ := positionFourier_decay ha hca 4
  obtain ⟨B, hB, hBb⟩ := positionFourier_decay hb hcb 4
  refine ⟨A * B, mul_nonneg hA hB, fun ξ z t => ⟨?_, fun w => ?_⟩⟩
  · let P : Space3 → Space3 × Space3 := fun w => (-w, ξ + t • (w - z))
    let Q : Space3 → Space3 × Space3 := fun w => (w - z, ξ + t • w)
    have hP : Measurable P := (show Continuous P by unfold P; fun_prop).measurable
    have hQ : Measurable Q := (show Continuous Q by unfold Q; fun_prop).measurable
    have hm₁ : Measurable (uncurry (positionFourier a) ∘ P) :=
      (positionFourier_measurable (a := a) ha.continuous).comp hP
    have hm₂ : Measurable (uncurry (positionFourier b) ∘ Q) :=
      (positionFourier_measurable (a := b) hb.continuous).comp hQ
    change Measurable (fun w => (uncurry (positionFourier a) ∘ P) w *
      (uncurry (positionFourier b) ∘ Q) w)
    exact hm₁.mul hm₂
  · rw [shifted, norm_mul]
    have h := mul_le_mul (hAb (-w) (ξ + t • (w - z))) (hBb (w - z) (ξ + t • w))
      (norm_nonneg _) (mul_nonneg hA (inverseWeight_nonneg _ _))
    rw [weight_even] at h
    exact h.trans_eq (by ring)

private theorem integrated_control {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ C ≥ 0, ∀ ξ z t, Integrable (fun w => shifted a b ξ z w t) ∧
      ‖integrated a b ξ z t‖ ≤ C * convolutionEnvelope z := by
  obtain ⟨C, hC, h⟩ := shifted_control ha hca hb hcb
  refine ⟨C, hC, fun ξ z t => ?_⟩
  have hi := (convolutionRow_integrable z).const_mul C
  have haes := ae_of_all (volume : Measure Space3) (h ξ z t).2
  exact ⟨hi.mono' (h ξ z t).1.aestronglyMeasurable haes,
    (norm_integral_le_of_norm_le hi haes).trans_eq (integral_const_mul _ _)⟩

private theorem integrated_zero {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hsep : Disjoint (tsupport a) (tsupport b)) (ξ z : Space3) :
    integrated a b ξ z 0 = 0 := by
  have hprod : a * b = 0 := by
    ext q
    by_cases h : a q = 0
    · simp [h]
    · have hn : q ∉ tsupport b := fun hm =>
        Set.disjoint_left.mp hsep (subset_closure (show q ∈ Function.support a from h)) hm
      simp [image_eq_zero_of_notMem_tsupport hn]
  let K : ℝ := 2 * Real.pi
  let p := ξ - (1 / 2 : ℝ) • z
  have hav : average K p z = ξ := by
    unfold average
    simp [K, p, Real.pi_ne_zero]
  have h := frozenIntegrand_integral ha hca hb hcb K p z
  simp only [frozenIntegrand, momentumKernel, hav, hprod] at h
  change _ = positionFourier (0 : Symbol) (-z) ξ at h
  rw [show positionFourier (0 : Symbol) (-z) ξ = 0 by
    change 𝓕 (0 : Space3 → ℂ) (-z) = 0
    simp [Real.fourier_eq']] at h
  simpa only [integrated, shifted, zero_smul, add_zero] using h

private theorem norm_combination_le {u v : Index → ℂ} {A B : Index → ℝ} {R : ℝ}
    (hu : ∀ i, ‖u i‖ ≤ A i * R) (hv : ∀ i, ‖v i‖ ≤ B i * R) :
    ‖phaseFactor⁻¹ * ∑ i, (u i - v i)‖ ≤
      (‖phaseFactor⁻¹‖ * ∑ i, (A i + B i)) * R := by
  rw [norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖∑ i, (u i - v i)‖ ≤ ∑ i, ‖u i - v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ((A i + B i) * R) := by
      apply Finset.sum_le_sum
      intro i _
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hu i) (hv i))
    _ = (∑ i, (A i + B i)) * R := (Finset.sum_mul ..).symm

set_option maxHeartbeats 800000 in
private theorem integrated_hasDerivAt {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (ξ z : Space3) (t : ℝ) :
    HasDerivAt (integrated a b ξ z)
      (phaseFactor⁻¹ * ∑ i : Index,
        (integrated (dp a i) (dx b i) ξ z t - integrated (dx a i) (dp b i) ξ z t)) t := by
  choose A _ hA using fun i : Index =>
    shifted_control (directional_smooth ha (0,basis i)) (directional_compact hca (0,basis i))
      (directional_smooth hb (basis i,0)) (directional_compact hcb (basis i,0))
  choose B _ hB using fun i : Index =>
    shifted_control (directional_smooth ha (basis i,0)) (directional_compact hca (basis i,0))
      (directional_smooth hb (0,basis i)) (directional_compact hcb (0,basis i))
  let F (s : ℝ) (w : Space3) := shifted a b ξ z w s
  let F' (s : ℝ) (w : Space3) := phaseFactor⁻¹ * ∑ i : Index,
    (shifted (dp a i) (dx b i) ξ z w s - shifted (dx a i) (dp b i) ξ z w s)
  let G (w : Space3) := (‖phaseFactor⁻¹‖ * ∑ i, (A i + B i)) *
    (inverseWeight 4 w * inverseWeight 4 (w - z))
  obtain ⟨_, _, hF⟩ := shifted_control ha hca hb hcb
  obtain ⟨_, _, hFi⟩ := integrated_control ha hca hb hcb
  have hG : Integrable G := (convolutionRow_integrable z).const_mul _
  have hFm (s : ℝ) : AEStronglyMeasurable (F s) volume := (hF ξ z s).1.aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (F' t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold F'
    apply Measurable.const_mul _ _
    exact Finset.measurable_sum _ fun i _ => ((hA i ξ z t).1).sub (hB i ξ z t).1
  have hDom (w : Space3) (s : ℝ) : ‖F' s w‖ ≤ G w :=
    norm_combination_le (fun i => (hA i ξ z s).2 w) (fun i => (hB i ξ z s).2 w)
  have hDiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := (univ : Set ℝ)) univ_mem
    (Eventually.of_forall hFm) (hFi ξ z t).1 hF'm
    (ae_of_all _ fun w s _ => hDom w s) hG
    (ae_of_all _ fun w s _ => shifted_hasDerivAt ha hca hb hcb ξ z w s)).2
  change HasDerivAt (fun s => ∫ w, F s w) _ t
  convert hDiff using 1
  have hiA (i : Index) : Integrable (fun w => shifted (dp a i) (dx b i) ξ z w t) :=
    ((convolutionRow_integrable z).const_mul (A i)).mono'
      (hA i ξ z t).1.aestronglyMeasurable (ae_of_all _ (hA i ξ z t).2)
  have hiB (i : Index) : Integrable (fun w => shifted (dx a i) (dp b i) ξ z w t) :=
    ((convolutionRow_integrable z).const_mul (B i)).mono'
      (hB i ξ z t).1.aestronglyMeasurable (ae_of_all _ (hB i ξ z t).2)
  have hi (i : Index) (_ : i ∈ Finset.univ) :
      Integrable (fun w =>
        shifted (dp a i) (dx b i) ξ z w t - shifted (dx a i) (dp b i) ξ z w t) :=
    (hiA i).sub (hiB i)
  unfold F'
  rw [integral_const_mul, integral_finsetSum Finset.univ hi]
  simp only [integral_sub (hiA _) (hiB _), integrated]

private theorem convolutionEnvelope_nonneg (z : Space3) : 0 ≤ convolutionEnvelope z :=
  integral_nonneg fun w => mul_nonneg (inverseWeight_nonneg _ w) (inverseWeight_nonneg _ (w - z))

set_option maxHeartbeats 800000 in
/-- The shifted integral vanishes at zero for every separated pair. Its
derivative is a sum of shifted integrals for pairs retaining that separation,
so a bound of order `N` for the derivatives gives order `N + 1`. -/
private theorem integrated_decay (N : ℕ) {a b : Symbol} (ha : ContDiff ℝ ∞ a)
    (hca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hsep : Disjoint (tsupport a) (tsupport b)) :
    ∃ C ≥ 0, ∀ ξ z t, 0 ≤ t → ‖integrated a b ξ z t‖ ≤ C * (t ^ N * convolutionEnvelope z) := by
  induction N generalizing a b with
  | zero =>
    obtain ⟨C, hC, h⟩ := integrated_control ha hca hb hcb
    exact ⟨C, hC, fun ξ z t _ => by simpa using (h ξ z t).2⟩
  | succ N ih =>
    have hsep' (v w : Space3 × Space3) :=
      hsep.mono (directional_support a v) (directional_support b w)
    choose A hA hAb using fun i : Index =>
      ih (directional_smooth ha (0,basis i)) (directional_compact hca (0,basis i))
        (directional_smooth hb (basis i,0)) (directional_compact hcb (basis i,0))
        (hsep' (0,basis i) (basis i,0))
    choose B hB hBb using fun i : Index =>
      ih (directional_smooth ha (basis i,0)) (directional_compact hca (basis i,0))
        (directional_smooth hb (0,basis i)) (directional_compact hcb (0,basis i))
        (hsep' (basis i,0) (0,basis i))
    let C := ‖phaseFactor⁻¹‖ * ∑ i, (A i + B i)
    have hC : 0 ≤ C := mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => add_nonneg (hA i) (hB i))
    refine ⟨C, hC, fun ξ z t ht => ?_⟩
    have hD (s : ℝ) := integrated_hasDerivAt ha hca hb hcb ξ z s
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := t) (C := C * (t ^ N * convolutionEnvelope z))
      (fun s _ => (hD s).hasDerivWithinAt)
      (fun s hs => (norm_combination_le (fun i => hAb i ξ z s hs.1)
        (fun i => hBb i ξ z s hs.1)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hs.1 hs.2.le _) (convolutionEnvelope_nonneg z)) hC))
      t ⟨ht, le_rfl⟩
    rw [integrated_zero ha hca hb hcb hsep, sub_zero, sub_zero] at h
    exact h.trans_eq (by rw [pow_succ]; ring)

private theorem productIntegrand_shifted {a b : Symbol} {K : ℝ} (hK : 0 < K)
    (p z w : Space3) :
    productIntegrand (positionFourier a) (positionFourier b) K p z w =
      shifted a b (average K p z) z w (Real.pi / K) := by
  have h₁ := sub_eq_iff_eq_add.mp (average_first K p z w)
  have h₂ := sub_eq_iff_eq_add.mp (average_second K p z w)
  rw [scale_half hK] at h₁ h₂
  simp only [productIntegrand, momentumKernel, shifted, neg_sub, h₁, h₂]
  rw [add_comm _ (average K p z), add_comm _ (average K p z)]

/-- The integrated kernel of the literal Weyl product has a uniform,
integrable displacement bound of arbitrary order in the positive scale. -/
theorem weylIntegratedProduct_separated_bound (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hsep : Disjoint (tsupport a) (tsupport b)) :
    ∃ C ≥ 0, ∀ K > 0, ∀ p z,
      ‖integratedProductKernel (positionFourier a) (positionFourier b) K (p,z)‖ ≤
        (C / K ^ N) * convolutionEnvelope z := by
  obtain ⟨C, hC, h⟩ := integrated_decay N ha hca hb hcb hsep
  refine ⟨C * Real.pi ^ N, mul_nonneg hC (pow_nonneg Real.pi_pos.le _), fun K hK p z => ?_⟩
  have heq : integratedProductKernel (positionFourier a) (positionFourier b) K (p,z) =
      integrated a b (average K p z) z (Real.pi / K) := by
    unfold integratedProductKernel integrated
    exact integral_congr_ae (ae_of_all _ (productIntegrand_shifted hK p z))
  rw [heq]
  exact (h (average K p z) z (Real.pi / K) (div_nonneg Real.pi_pos.le hK.le)).trans_eq
    (by rw [div_pow]; ring)

set_option maxHeartbeats 800000 in
/-- Literal composition of separated compact smooth Weyl symbols on
Lebesgue L² decays in operator norm to every fixed order. The constant
depends only on the two symbols and the order. -/
theorem weylPosition_separated_product_norm (N : ℕ) {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b)
    (hsep : Disjoint (tsupport a) (tsupport b)) :
    ∃ C ≥ 0, ∀ K > 0, ∀ T S : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasPositionWeylKernel b K S → ‖T.comp S‖ ≤ C / K ^ N := by
  obtain ⟨D, hD, hbound⟩ := weylIntegratedProduct_separated_bound N ha hca hb hcb hsep
  obtain ⟨A, L, hja⟩ := positionFourier_jet ha hca
  obtain ⟨B, M, hjb⟩ := positionFourier_jet hb hcb
  let I := ∫ z, convolutionEnvelope z
  let C := D * I
  have hC : 0 ≤ C := mul_nonneg hD (integral_nonneg convolutionEnvelope_nonneg)
  refine ⟨C, hC, ?_⟩
  intro K hK T S hT hS
  have hm := (momentumProduct_control hja hjb K).1
  have hi := convolutionEnvelope_integral.1.const_mul (D / K ^ N)
  let E := kernelOperator hm hi (hbound K hK)
  have hE : ‖E‖ ≤ C / K ^ N := by
    refine (kernelOperator_norm hm hi (hbound K hK)).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [C, I]
    ring
  have hp : (momentumOperator hja K).comp (momentumOperator hjb K) = E := by
    ext w : 1
    apply ext_inner_right ℂ
    intro v
    rw [momentumOperator_comp_inner, kernelOperator_inner]
  refine (T.comp S).opNorm_le_bound (div_nonneg hC (pow_nonneg hK.le _)) fun w => ?_
  have he : (𝓕 ((T.comp S) w) : Spatial) = E (𝓕 w) := by
    rw [ContinuousLinearMap.comp_apply,
      weylFourier_intertwines ha hca hja hK hT,
      weylFourier_intertwines hb hcb hjb hK hS, ← hp, ContinuousLinearMap.comp_apply]
  calc
    ‖(T.comp S) w‖ = ‖(𝓕 ((T.comp S) w) : Spatial)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖E (𝓕 w)‖ := congrArg norm he
    _ ≤ C / K ^ N * ‖𝓕 w‖ := E.le_of_opNorm_le hE _
    _ = _ := by rw [Lp.norm_fourier_eq]

end QG.Scalar.Binding.PressureFillingWeylSeparated
