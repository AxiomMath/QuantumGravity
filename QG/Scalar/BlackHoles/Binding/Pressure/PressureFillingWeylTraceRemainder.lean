import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace
import Mathlib.Algebra.Order.Chebyshev

/-! Squared Hilbert–Schmidt remainders for the literal momentum kernels. -/

noncomputable section

open Filter FourierTransform Function Set QG.ScalarModel
open MeasureTheory hiding average
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Binding.PressureFillingWeylTraceRemainder

open PressureFillingSemiclassical (Spatial kernelOperator kernelOperator_inner kernelIntegrand
  kernelIntegrand_bound weylKernel weylKernel_measurable)
open PressureFillingWeylProduct
open PressureFillingWeylComposition
open PressureFillingWeylTrace (displacementKernel_hilbertSchmidt_sq displacementKernel_sq_remainder)

open private midpointOffset from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private basis_row_hasSum from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace

universe u
open private average inverseWeight_nonneg inverseWeight_le_one inverseWeight_continuous
  inverseWeight_integrable productRows_integrable productIntegrand_measurable
  frozenIntegrand_measurable convolutionProd_integrable norm_weight5_le_weight4 from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct
open private momentumKernel_measurable momentumKernel_bound momentumProduct_control
  kernelIntegrand_sub fourthWeight_integrable weylSlice_integrable weylPosition_control from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylComposition

private abbrev μ : Measure Space3 := volume
private abbrev μ₂ : Measure (Space3 × Space3) := μ.prod μ

private def ballIndicator (r : ℝ) : Space3 → ℝ :=
  (Metric.closedBall (0 : Space3) r).indicator fun _ => 1

private theorem ballIndicator_measurable (r : ℝ) : Measurable (ballIndicator r) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

private theorem ballIndicator_nonneg (r : ℝ) (x : Space3) : 0 ≤ ballIndicator r x := by
  by_cases h : x ∈ Metric.closedBall (0 : Space3) r <;> simp [ballIndicator, h]

private theorem ballIndicator_le_one (r : ℝ) (x : Space3) : ballIndicator r x ≤ 1 := by
  by_cases h : x ∈ Metric.closedBall (0 : Space3) r <;> simp [ballIndicator, h]

private theorem ballIndicator_integrable (r : ℝ) : Integrable (ballIndicator r) μ :=
  (integrableOn_const (C := (1 : ℝ)) (isCompact_closedBall (0 : Space3) r).measure_ne_top).integrable_indicator
    Metric.isClosed_closedBall.measurableSet

private theorem averageBall {K : ℝ} (hK : 0 < K) (r : ℝ) (z : Space3) :
    Integrable (fun p => ballIndicator r (average K p z)) μ ∧
      (∫ p, ballIndicator r (average K p z) ∂μ) =
        (K / (2 * Real.pi)) ^ 3 * ∫ p, ballIndicator r p ∂μ := by
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let H := fun p : Space3 => ballIndicator r (R⁻¹ • p)
  have hHi : Integrable H μ := (ballIndicator_integrable r).comp_smul (inv_ne_zero hR.ne')
  refine ⟨(measurePreserving_add_right μ ((1 / 2 : ℝ) • z)).integrable_comp_of_integrable hHi, ?_⟩
  change (∫ p, H (p + (1 / 2 : ℝ) • z) ∂μ) = _
  rw [integral_add_right_eq_self]
  change (∫ p, ballIndicator r (R⁻¹ • p) ∂μ) = R ^ 3 * _
  rw [Measure.integral_comp_smul_of_nonneg μ _ _ (hR := inv_nonneg.mpr hR.le)]
  have hdim : Module.finrank ℝ Space3 = 3 := by norm_num [finrank_euclideanSpace]
  rw [hdim, inv_pow, inv_inv, smul_eq_mul]

private def supportMajorant (r K : ℝ) (p z w : Space3) : ℝ :=
  (inverseWeight 4 w * inverseWeight 4 (w - z)) *
    (ballIndicator r (average K p w) + ballIndicator r (average K p z))

private theorem supportMajorant_measurable (r K : ℝ) :
    Measurable (fun q : (Space3 × Space3) × Space3 => supportMajorant r K q.1.1 q.1.2 q.2) := by
  have hu : Measurable (fun q : (Space3 × Space3) × Space3 => average K q.1.1 q.2) := by
    unfold average
    fun_prop
  have hv : Measurable (fun q : (Space3 × Space3) × Space3 => average K q.1.1 q.1.2) := by
    unfold average
    fun_prop
  exact (((inverseWeight_continuous 4).measurable.comp measurable_snd).mul
    ((inverseWeight_continuous 4).measurable.comp (measurable_snd.sub measurable_fst.snd))).mul
    (((ballIndicator_measurable r).comp hu).add ((ballIndicator_measurable r).comp hv))

private theorem supportMajorant_nonneg (r K : ℝ) (p z w : Space3) :
    0 ≤ supportMajorant r K p z w :=
  mul_nonneg (mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _))
    (add_nonneg (ballIndicator_nonneg _ _) (ballIndicator_nonneg _ _))

private theorem supportMajorant_le (r K : ℝ) (p z w : Space3) :
    supportMajorant r K p z w ≤ 2 * inverseWeight 4 w := by
  unfold supportMajorant
  calc
    _ ≤ (inverseWeight 4 w * inverseWeight 4 (w - z)) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (ballIndicator_le_one _ _) (ballIndicator_le_one _ _))
        (mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _))
    _ ≤ (inverseWeight 4 w * 1) * (1 + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inverseWeight_le_one _ _)
        (inverseWeight_nonneg _ _)) (by norm_num)
    _ = _ := by ring

private theorem supportMajorant_row (r K : ℝ) (p z : Space3) :
    Integrable (supportMajorant r K p z) μ ∧
      (∫ w, supportMajorant r K p z w ∂μ) ≤ 2 * ∫ w, inverseWeight 4 w ∂μ := by
  have hRow : Measurable (fun w : Space3 => ((p,z),w)) :=
    measurable_const.prodMk measurable_id
  have hm := (supportMajorant_measurable r K).comp hRow
  have hdom : Integrable (fun w => 2 * inverseWeight 4 w) μ := inverseWeight_integrable.const_mul 2
  have hi : Integrable (supportMajorant r K p z) μ := hdom.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (supportMajorant_nonneg r K p z w)]
      exact supportMajorant_le r K p z w)
  exact ⟨hi, (integral_mono hi hdom (supportMajorant_le r K p z)).trans_eq (integral_const_mul _ _)⟩

private theorem supportMajorant_integral {K : ℝ} (hK : 0 < K) (r : ℝ) :
    let F := fun q : (Space3 × Space3) × Space3 => supportMajorant r K q.1.1 q.1.2 q.2
    Integrable F (μ₂.prod μ) ∧
      (∫ q, F q ∂(μ₂.prod μ)) =
        (2 * (K / (2 * Real.pi)) ^ 3 * ∫ p, ballIndicator r p ∂μ) *
          (∫ w, inverseWeight 4 w ∂μ) ^ 2 := by
  let F := fun q : (Space3 × Space3) × Space3 => supportMajorant r K q.1.1 q.1.2 q.2
  let G := fun q : (Space3 × Space3) × Space3 => supportMajorant r K q.2 q.1.1 q.1.2
  let R := K / (2 * Real.pi)
  let C := 2 * R ^ 3 * ∫ p, ballIndicator r p ∂μ
  let e : (Space3 × Space3) × Space3 ≃ᵐ (Space3 × Space3) × Space3 :=
    MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (μ₂.prod μ) (μ₂.prod μ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ μ μ)
  have hGm : AEStronglyMeasurable G (μ₂.prod μ) :=
    ((supportMajorant_measurable r K).comp e.symm.measurable).aestronglyMeasurable
  have hrows (z w : Space3) : Integrable (fun p => supportMajorant r K p z w) μ ∧
      (∫ p, supportMajorant r K p z w ∂μ) = C * (inverseWeight 4 w * inverseWeight 4 (w - z)) := by
    obtain ⟨hw, hmw⟩ := averageBall hK r w
    obtain ⟨hz, hmz⟩ := averageBall hK r z
    refine ⟨(hw.add hz).const_mul _, ?_⟩
    simp only [supportMajorant, integral_const_mul, integral_add hw hz, hmw, hmz, C, R]
    ring
  have hg : Integrable G (μ₂.prod μ) := by
    refine (integrable_prod_iff hGm).mpr ⟨ae_of_all _ fun q => (hrows q.1 q.2).1, ?_⟩
    refine (convolutionProd_integrable.const_mul C).congr (ae_of_all _ fun q => ?_)
    change _ = ∫ p, ‖supportMajorant r K p q.1 q.2‖ ∂μ
    simp_rw [Real.norm_of_nonneg (supportMajorant_nonneg r K _ _ _)]
    exact (hrows q.1 q.2).2.symm
  refine ⟨he.integrable_comp_of_integrable hg, ?_⟩
  change (∫ q, G (e q) ∂(μ₂.prod μ)) = _
  rw [he.integral_comp e.measurableEmbedding G, integral_prod _ hg]
  simp_rw [G, (hrows _ _).2, integral_const_mul]
  congr 1
  rw [integral_prod _ convolutionProd_integrable]
  exact convolutionEnvelope_integral.2

/-- Moving midpoint support yields the squared Hilbert–Schmidt kernel
remainder uniformly in the scale. The first symbol needs a fixed compact
momentum section and both Fourier transforms need the checked first-order
jets. The intermediate displacement may move the section by any distance. -/
theorem momentumProduct_remainder_sq {f g : Space3 → Space3 → ℂ} {A B L M r : ℝ}
    (hf : FourierJet f A L) (hg : FourierJet g B M) (hs : ∀ d ξ, r < ‖ξ‖ → f d ξ = 0) :
    ∃ D ≥ 0, ∀ K > 0,
      Integrable (fun q => ‖productRemainder f g K q‖ ^ 2) μ₂ ∧
        (∫ q, ‖productRemainder f g K q‖ ^ 2 ∂μ₂) ≤ D * K := by
  let W := ∫ w, inverseWeight 4 w ∂μ
  let V := ∫ p, ballIndicator r p ∂μ
  let C := Real.pi * (L * B + A * M)
  have hW : 0 ≤ W := integral_nonneg (inverseWeight_nonneg _)
  have hV : 0 ≤ V := integral_nonneg (ballIndicator_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity [hf.nonneg.1, hf.nonneg.2, hg.nonneg.1, hg.nonneg.2]
  let D := C ^ 2 * (2 * W) * (2 * V * W ^ 2) / (2 * Real.pi) ^ 3
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro K hK
  let H := fun q : Space3 × Space3 => ∫ w, supportMajorant r K q.1 q.2 w ∂μ
  have hH (q : Space3 × Space3) : 0 ≤ H q := integral_nonneg (supportMajorant_nonneg r K q.1 q.2)
  have hHbound (q : Space3 × Space3) : H q ≤ 2 * W := (supportMajorant_row r K q.1 q.2).2
  have hI := supportMajorant_integral hK r
  have hHi : Integrable H μ₂ := hI.1.integral_prod_left
  have hpoint (p z w : Space3) :
      ‖productIntegrand f g K p z w - frozenIntegrand f g K p z w‖ ≤
        (C / K) * supportMajorant r K p z w := by
    have hbase : 0 ≤ inverseWeight 4 w * inverseWeight 4 (w - z) :=
      mul_nonneg (inverseWeight_nonneg _ _) (inverseWeight_nonneg _ _)
    have hcoef : Real.pi / K * (L * B + A * M) = C / K := by dsimp [C]; ring
    have hh := productIntegrand_error hf hg hK p z w
    rw [hcoef] at hh
    by_cases hw : ‖average K p w‖ ≤ r
    · have hw' : ballIndicator r (average K p w) = 1 := by
        apply indicator_of_mem
        simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC hK.le))
      unfold supportMajorant
      rw [hw']
      exact le_mul_of_one_le_right hbase (le_add_of_nonneg_right (ballIndicator_nonneg _ _))
    · by_cases hz : ‖average K p z‖ ≤ r
      · have hz' : ballIndicator r (average K p z) = 1 := by
          apply indicator_of_mem
          simpa only [Metric.mem_closedBall, dist_zero_right] using hz
        refine hh.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC hK.le))
        unfold supportMajorant
        rw [hz']
        exact le_mul_of_one_le_right hbase (le_add_of_nonneg_left (ballIndicator_nonneg _ _))
      · simp [productIntegrand, momentumKernel, frozenIntegrand, hs _ _ (lt_of_not_ge hw),
          hs _ _ (lt_of_not_ge hz), mul_nonneg (div_nonneg hC hK.le) (supportMajorant_nonneg r K p z w)]
  have hNorm (q : Space3 × Space3) : ‖productRemainder f g K q‖ ≤ (C / K) * H q := by
    have hRow := productRows_integrable hf hg K q.1 q.2
    have hi := (supportMajorant_row r K q.1 q.2).1.const_mul (C / K)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (hRow.1.sub hRow.2).norm hi (hpoint q.1 q.2)).trans_eq (integral_const_mul _ _))
  let Dk := (C / K) ^ 2 * (2 * W)
  have hSq (q : Space3 × Space3) : ‖productRemainder f g K q‖ ^ 2 ≤ Dk * H q := by
    calc
      _ ≤ ((C / K) * H q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hNorm q) 2
      _ = (C / K) ^ 2 * (H q * H q) := by ring
      _ ≤ Dk * H q := by
        unfold Dk
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hHbound q) (hH q)) (sq_nonneg _)
  have hSqI : Integrable (fun q => ‖productRemainder f g K q‖ ^ 2) μ₂ :=
    (hHi.const_mul Dk).mono' ((productRemainder_measurable hf hg K).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hSq q)
  refine ⟨hSqI, (integral_mono hSqI (hHi.const_mul Dk) hSq).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hI.1, hI.2]
  dsimp [Dk, D]
  change (C / K) ^ 2 * (2 * W) * (2 * (K / (2 * Real.pi)) ^ 3 * V * W ^ 2) =
    C ^ 2 * (2 * W) * (2 * V * W ^ 2) / (2 * Real.pi) ^ 3 * K
  field_simp [hK.ne', Real.pi_ne_zero]

private theorem positionFourier_zero_outside {a : Space3 × Space3 → ℂ} (hc : HasCompactSupport a) :
    ∃ r, ∀ d ξ, r < ‖ξ‖ → positionFourier a d ξ = 0 := by
  obtain ⟨r, hr⟩ := (hc.image continuous_snd).isBounded.subset_closedBall (0 : Space3)
  refine ⟨r, fun d ξ hξ => ?_⟩
  have he : (fun x : Space3 => a (x,ξ)) = 0 := by
    funext x
    by_contra h
    have hh := hr (show ξ ∈ Prod.snd '' tsupport a from ⟨(x,ξ), subset_closure h, rfl⟩)
    exact (not_le_of_gt hξ) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hh)
  rw [positionFourier, he]
  rw [Real.fourier_eq']
  simp

private def fourierBasis {I : Type*} (basis : HilbertBasis I ℂ Spatial) : HilbertBasis I ℂ Spatial :=
  HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ Space3 ℂ).symm.trans basis.repr)

private theorem fourierBasis_apply {I : Type*} (basis : HilbertBasis I ℂ Spatial) (i : I) :
    fourierBasis basis i = (𝓕 (basis i) : Spatial) := rfl

set_option maxHeartbeats 1100000 in
/-- The actual position Weyl product error has squared Hilbert–Schmidt
norm at most `D K`. The bound is uniform in every positive scale and
countable orthonormal coordinate expansion. -/
theorem weylPosition_product_hilbertSchmidt_sq {a b : Space3 × Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hcb : HasCompactSupport b) :
    ∃ D ≥ 0, ∀ K > 0, ∀ T S U : Spatial →L[ℂ] Spatial,
      HasPositionWeylKernel a K T → HasPositionWeylKernel b K S →
      HasPositionWeylKernel (a * b) K U → ∀ {I : Type u} [Countable I],
      ∀ basis : HilbertBasis I ℂ Spatial,
        Summable (fun i => ‖(T.comp S - U) (basis i)‖ ^ 2) ∧
          (∑' i, ‖(T.comp S - U) (basis i)‖ ^ 2) ≤ D * K := by
  obtain ⟨A, L, hja⟩ := positionFourier_jet ha hca
  obtain ⟨B, M, hjb⟩ := positionFourier_jet hb hcb
  let hab : ContDiff ℝ ∞ (a * b) := ha.mul hb
  let hcab : HasCompactSupport (a * b) := hca.mul_right
  obtain ⟨D₀, N, hjab⟩ := positionFourier_jet hab hcab
  obtain ⟨r, hr⟩ := positionFourier_zero_outside hca
  obtain ⟨C, hC, hError⟩ := momentumProduct_remainder_sq hja hjb hr
  refine ⟨C, hC, ?_⟩
  intro K hK T S U hT hS hU I _ basis
  let k := productRemainder (positionFourier a) (positionFourier b) K
  have hk := productRemainder_measurable hja hjb K
  have hdom := productRemainder_bound hja hjb hK
  have hdomI := convolutionEnvelope_integral.1.const_mul (Real.pi / K * (L * B + A * M))
  let E := kernelOperator hk hdomI hdom
  have hRead (v : Spatial) : (E v : Space3 → ℂ) =ᵐ[μ] rowRead k v :=
    kernelOperator_ae_rowRead hk hdomI hdom v
  have he : k = integratedProductKernel (positionFourier a) (positionFourier b) K -
      momentumKernel (positionFourier (a * b)) K := by
    funext q
    obtain ⟨p,z⟩ := q
    have hi := productRows_integrable hja hjb K p z
    simp only [k, productRemainder, integral_sub hi.1 hi.2,
      frozenIntegrand_integral ha hca hb hcb, integratedProductKernel, Pi.sub_apply]
  have hm := momentumProduct_control hja hjb K
  have hMo : (momentumOperator hja K).comp (momentumOperator hjb K) - momentumOperator hjab K = E := by
    ext w : 1
    apply ext_inner_right ℂ
    intro v
    have hI := (kernelIntegrand_bound hm.1 (convolutionEnvelope_integral.1.const_mul (A * B)) hm.2 w v).1
    have hJ := (kernelIntegrand_bound (momentumKernel_measurable hjab K) (fourthWeight_integrable.const_mul D₀)
      (momentumKernel_bound hjab K) w v).1
    rw [sub_apply, inner_sub_left, momentumOperator_comp_inner, momentumOperator_inner]
    change _ = ⟪kernelOperator hk hdomI hdom w,v⟫_ℂ
    rw [kernelOperator_inner, show productRemainder (positionFourier a) (positionFourier b) K = _ from he,
      kernelIntegrand_sub]
    exact (integral_sub hI hJ).symm
  have hF (w : Spatial) : (𝓕 ((T.comp S - U) w) : Spatial) = E (𝓕 w) := by
    change (Lp.fourierTransformₗᵢ Space3 ℂ) ((T.comp S - U) w) = _
    rw [sub_apply, map_sub, ContinuousLinearMap.comp_apply]
    change (𝓕 (T (S w)) : Spatial) - (𝓕 (U w) : Spatial) = _
    rw [weylFourier_intertwines ha hca hja hK hT,
      weylFourier_intertwines hb hcb hjb hK hS, weylFourier_intertwines hab hcab hjab hK hU]
    rw [← hMo, sub_apply, ContinuousLinearMap.comp_apply]
  obtain ⟨hi, hErr⟩ := hError K hK
  have h := displacementKernel_hilbertSchmidt_sq hk hi hRead (fourierBasis basis)
  have hpoint (i : I) : ‖E (fourierBasis basis i)‖ ^ 2 = ‖(T.comp S - U) (basis i)‖ ^ 2 := by
    rw [fourierBasis_apply, ← hF, Lp.norm_fourier_eq]
  have hs : HasSum (fun i => ‖(T.comp S - U) (basis i)‖ ^ 2)
      (∫ q, ‖k q‖ ^ 2 ∂μ₂) := (congrArg (fun f : I → ℝ => HasSum f _) (funext hpoint)).mp h
  exact ⟨hs.summable, hs.tsum_eq.trans_le hErr⟩


private theorem weylKernel_finsetSum {J : Type*} (s : Finset J) (a : J → Space3 × Space3 → ℂ)
    (ha : ∀ j, Continuous (a j)) (hc : ∀ j, HasCompactSupport (a j)) (K : ℝ) :
    weylKernel (fun q => ∑ j ∈ s, a j q) K = fun q => ∑ j ∈ s, weylKernel (a j) K q := by
  funext q
  simp only [weylKernel, Finset.mul_sum, ← Finset.smul_sum]
  rw [integral_finsetSum]
  exact fun j _ => weylSlice_integrable (ha j) (hc j) K _ _

private theorem weylPosition_finsetSum {J : Type*} (s : Finset J)
    (a : J → Space3 × Space3 → ℂ) {T : J → Spatial →L[ℂ] Spatial}
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hc : ∀ j, HasCompactSupport (a j))
    {K : ℝ} (hK : 0 < K) (hT : ∀ j, HasPositionWeylKernel (a j) K (T j)) :
    HasPositionWeylKernel (fun q => ∑ j ∈ s, a j q) K (∑ j ∈ s, T j) := by
  intro u v
  have hi (j : J) : Integrable (kernelIntegrand (weylKernel (a j) K) u v) μ₂ := by
    obtain ⟨H, hH, hbd⟩ := weylPosition_control (ha j) (hc j) hK
    exact (kernelIntegrand_bound (weylKernel_measurable (ha j).continuous K) hH hbd u v).1
  rw [weylKernel_finsetSum s a (fun j => (ha j).continuous) hc]
  have he : kernelIntegrand (fun q => ∑ j ∈ s, weylKernel (a j) K q) u v =
      fun q => ∑ j ∈ s, kernelIntegrand (weylKernel (a j) K) u v q := by
    funext q
    simp only [kernelIntegrand, Finset.sum_mul, map_sum]
  simp only [sum_apply, sum_inner, he]
  exact (Finset.sum_congr rfl fun j _ => hT j u v).trans
    (integral_finsetSum s fun j _ => hi j).symm

private theorem weylPosition_unique {a : Space3 × Space3 → ℂ} {K : ℝ}
    {T U : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel a K T)
    (hU : HasPositionWeylKernel a K U) : T = U := by
  ext v : 1
  exact ext_inner_right ℂ fun w => (hT v w).trans (hU v w).symm

private theorem sum_sq_tsum_bound {J I H : Type*} [Fintype J] [NormedAddCommGroup H]
    {v : J → I → H} {D : J → ℝ}
    (h : ∀ j, Summable (fun i => ‖v j i‖ ^ 2) ∧ (∑' i, ‖v j i‖ ^ 2) ≤ D j) :
    Summable (fun i => ‖∑ j, v j i‖ ^ 2) ∧
      (∑' i, ‖∑ j, v j i‖ ^ 2) ≤ (Fintype.card J : ℝ) * ∑ j, D j := by
  have hi : Summable (fun i => ∑ j, ‖v j i‖ ^ 2) :=
    summable_sum fun j _ => (h j).1
  have hsum (i : I) : ‖∑ j, v j i‖ ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j, ‖v j i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖v j i‖)))
  have hdom := hi.mul_left (Fintype.card J : ℝ)
  have hj := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsum hdom
  refine ⟨hj, (hj.tsum_le_tsum hsum hdom).trans ?_⟩
  rw [hi.tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (h j).1)]
  gcongr
  exact (h _).2

set_option maxHeartbeats 1100000 in
/-- In a finite orthonormal component expansion, literal matrix Weyl
composition has a squared Hilbert–Schmidt remainder of order K. -/
theorem matrixWeyl_product_hilbertSchmidt_sq {J : Type*} [Fintype J]
    {a b : Space3 × Space3 → Matrix J J ℂ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun q => a q i j))
    (hca : ∀ i j, HasCompactSupport (fun q => a q i j))
    (hb : ∀ i j, ContDiff ℝ ∞ (fun q => b q i j))
    (hcb : ∀ i j, HasCompactSupport (fun q => b q i j)) :
    ∃ D ≥ 0, ∀ K > 0, ∀ T S U : J → J → Spatial →L[ℂ] Spatial,
      (∀ i j, HasPositionWeylKernel (fun q => a q i j) K (T i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => b q i j) K (S i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => (a q * b q) i j) K (U i j)) →
      ∀ {I : Type u} [Countable I] (basis : HilbertBasis I ℂ Spatial),
        (∀ i j, Summable (fun l => ‖((∑ k, (T i k).comp (S k j)) - U i j) (basis l)‖ ^ 2)) ∧
        (∑ i, ∑ j, ∑' l, ‖((∑ k, (T i k).comp (S k j)) - U i j) (basis l)‖ ^ 2) ≤ D * K := by
  classical
  choose D hD H using fun i j k => weylPosition_product_hilbertSchmidt_sq.{u}
    (ha i k) (hca i k) (hb k j) (hcb k j)
  let C (i j : J) := (Fintype.card J : ℝ) * ∑ k, D i j k
  have hC (i j : J) : 0 ≤ C i j :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => hD i j k)
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hC i j), ?_⟩
  intro K hK T S U hT hS hU I _ basis
  have hEach (i j : J) :
      Summable (fun l => ‖((∑ k, (T i k).comp (S k j)) - U i j) (basis l)‖ ^ 2) ∧
      (∑' l, ‖((∑ k, (T i k).comp (S k j)) - U i j) (basis l)‖ ^ 2) ≤ C i j * K := by
    let c (k : J) (q : Space3 × Space3) := a q i k * b q k j
    have hc (k : J) : ContDiff ℝ ∞ (c k) := (ha i k).mul (hb k j)
    have hcc (k : J) : HasCompactSupport (c k) := (hca i k).mul_right
    choose V hV using fun k => weylPosition_kernel_exists (hc k) (hcc k) hK
    have hUV : U i j = ∑ k, V k := by
      apply weylPosition_unique (hU i j)
      simpa only [Matrix.mul_apply, c] using
        (weylPosition_finsetSum Finset.univ c hc hcc hK hV)
    have h := sum_sq_tsum_bound (v := fun k l => ((T i k).comp (S k j) - V k) (basis l))
      (D := fun k => D i j k * K)
      (fun k => H i j k K hK _ _ _ (hT i k) (hS k j) (hV k) basis)
    have he (l : I) : (∑ k, ((T i k).comp (S k j) - V k) (basis l)) =
        ((∑ k, (T i k).comp (S k j)) - U i j) (basis l) := by
      rw [hUV, ← Finset.sum_sub_distrib, sum_apply]
    simpa only [he, C, Finset.sum_mul, mul_assoc] using h
  refine ⟨fun i j => (hEach i j).1, ?_⟩
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hEach i j).2


private theorem scaledMidpointBall {K : ℝ} (hK : 0 < K) (r : ℝ) (z : Space3) :
    let S := {p : Space3 | ‖average K p z‖ ≤ r}
    MeasurableSet S ∧ μ S ≠ (∞ : ℝ≥0∞) ∧
      (μ S).toReal = ((∫ p, ballIndicator r p ∂μ) / (2 * Real.pi) ^ 3) * K ^ 3 := by
  let S := {p : Space3 | ‖average K p z‖ ≤ r}
  have hA : Continuous (fun p : Space3 => average K p z) := by
    unfold average
    fun_prop
  have hs : MeasurableSet S := (isClosed_le hA.norm continuous_const).measurableSet
  have he : (fun p => ballIndicator r (average K p z)) = S.indicator (fun _ => (1 : ℝ)) := by
    funext p
    simp only [ballIndicator, indicator, Metric.mem_closedBall, dist_zero_right, S, mem_ofPred_eq]
  obtain ⟨hi, hvol⟩ := averageBall hK r z
  rw [he] at hi hvol
  have hfin : μ S ≠ (∞ : ℝ≥0∞) := by
    rw [integrable_indicator_iff hs, integrableOn_const_iff] at hi
    exact (hi.resolve_left (by norm_num)).ne
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one, measureReal_def] at hvol
  refine ⟨hs, hfin, hvol.trans ?_⟩
  rw [div_pow]
  ring

/-- The kernel error obtained by moving both frequency multipliers from
the endpoints to the common midpoint. -/
def momentumMultiplierRemainder (m n : Space3 → ℂ) (f : Space3 → Space3 → ℂ)
    (K : ℝ) (q : Space3 × Space3) : ℂ :=
  (m (average K q.1 0) * n (average K (q.1 + q.2) 0) -
    m (average K q.1 q.2) * n (average K q.1 q.2)) * momentumKernel f K q

private theorem endpoint_distances {K : ℝ} (hK : 0 < K) (p z : Space3) :
    ‖average K p 0 - average K p z‖ = Real.pi / K * ‖z‖ ∧
    ‖average K (p + z) 0 - average K p z‖ = Real.pi / K * ‖z‖ := by
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  have he₁ : average K p 0 - average K p z = (-(R⁻¹ / 2)) • z := by
    dsimp only [average, R]
    module
  have he₂ : average K (p + z) 0 - average K p z = (R⁻¹ / 2) • z := by
    dsimp only [average, R]
    module
  have hr : R⁻¹ / 2 = Real.pi / K := by
    dsimp [R]
    field_simp [hK.ne', Real.pi_ne_zero]
  rw [he₁, he₂, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹ / 2), hr]
  exact ⟨rfl, rfl⟩

private theorem momentumMultiplierRemainder_measurable {m n : Space3 → ℂ}
    (hm : Continuous m) (hn : Continuous n) {f : Space3 → Space3 → ℂ} {A L : ℝ}
    (hf : FourierJet f A L) (K : ℝ) : Measurable (momentumMultiplierRemainder m n f K) := by
  have h₁ : Continuous (fun q : Space3 × Space3 => average K q.1 0) := by unfold average; fun_prop
  have h₂ : Continuous (fun q : Space3 × Space3 => average K (q.1 + q.2) 0) := by unfold average; fun_prop
  have h₃ : Continuous (fun q : Space3 × Space3 => average K q.1 q.2) := by unfold average; fun_prop
  exact ((((hm.comp h₁).mul (hn.comp h₂)).sub ((hm.comp h₃).mul (hn.comp h₃))).measurable).mul
    (momentumKernel_measurable hf K)

private theorem momentumMultiplierRemainder_bound {m n : Space3 → ℂ}
    {f : Space3 → Space3 → ℂ} {A L B₁ B₂ L₁ L₂ K : ℝ} (hf : FourierJet f A L) (hK : 0 < K)
    (hL₁₀ : 0 ≤ L₁) (hL₂₀ : 0 ≤ L₂)
    (hB₁ : ∀ x, ‖m x‖ ≤ B₁) (hB₂ : ∀ x, ‖n x‖ ≤ B₂)
    (hL₁ : ∀ x y, ‖m x - m y‖ ≤ L₁ * ‖x - y‖)
    (hL₂ : ∀ x y, ‖n x - n y‖ ≤ L₂ * ‖x - y‖) (p z : Space3) :
    ‖momentumMultiplierRemainder m n f K (p,z)‖ ≤
      (Real.pi * (L₁ * B₂ + B₁ * L₂) * A / K) * inverseWeight 4 z := by
  let x := average K p 0
  let y := average K (p + z) 0
  let t := average K p z
  obtain ⟨hx, hy⟩ := endpoint_distances hK p z
  have h₁ : ‖m x - m t‖ ≤ L₁ * (Real.pi / K * ‖z‖) := by simpa only [x, t, hx] using hL₁ x t
  have h₂ : ‖n y - n t‖ ≤ L₂ * (Real.pi / K * ‖z‖) := by simpa only [y, t, hy] using hL₂ y t
  have hB₁₀ := (norm_nonneg (m t)).trans (hB₁ t)
  have hB₂₀ := (norm_nonneg (n y)).trans (hB₂ y)
  have hprod : ‖m x * n y - m t * n t‖ ≤ (L₁ * B₂ + B₁ * L₂) * (Real.pi / K * ‖z‖) := by
    rw [show m x * n y - m t * n t =
      (m x - m t) * n y + m t * (n y - n t) by ring]
    calc
      _ ≤ ‖(m x - m t) * n y‖ + ‖m t * (n y - n t)‖ := norm_add_le _ _
      _ ≤ (L₁ * (Real.pi / K * ‖z‖)) * B₂ + B₁ * (L₂ * (Real.pi / K * ‖z‖)) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h₁ (hB₂ y) (norm_nonneg _) ((norm_nonneg _).trans h₁))
          (mul_le_mul (hB₁ t) h₂ (norm_nonneg _) hB₁₀)
      _ = _ := by ring
  have hphase : ‖momentumKernel f K (p,z)‖ ≤ A * inverseWeight 5 z := by
    simpa only [momentumKernel, Prod.snd, Prod.fst, inverseWeight, norm_neg] using hf.value (-z) t
  set C := Real.pi * (L₁ * B₂ + B₁ * L₂) * A / K
  change ‖(m x * n y - m t * n t) * momentumKernel f K (p,z)‖ ≤ C * inverseWeight 4 z
  rw [norm_mul]
  calc
    _ ≤ ((L₁ * B₂ + B₁ * L₂) * (Real.pi / K * ‖z‖)) * (A * inverseWeight 5 z) :=
      mul_le_mul hprod hphase (norm_nonneg _) ((norm_nonneg _).trans hprod)
    _ = C * (‖z‖ * inverseWeight 5 z) := by dsimp [C]; ring
    _ ≤ _ := by
      have hcompare : 0 ≤ C := by dsimp [C]; positivity [hf.nonneg.1]
      exact mul_le_mul_of_nonneg_left (norm_weight5_le_weight4 z) hcompare

/-- Two bounded Lipschitz multipliers applied at the endpoints of a
literal Weyl kernel differ from the frozen midpoint product by a kernel
whose squared Lebesgue norm is at most a constant times K. -/
theorem momentumMultiplier_remainder_sq {m n : Space3 → ℂ} (hm : Continuous m) (hn : Continuous n)
    {f : Space3 → Space3 → ℂ} {A L B₁ B₂ L₁ L₂ r : ℝ} (hf : FourierJet f A L)
    (hL₁₀ : 0 ≤ L₁) (hL₂₀ : 0 ≤ L₂)
    (hB₁ : ∀ x, ‖m x‖ ≤ B₁) (hB₂ : ∀ x, ‖n x‖ ≤ B₂)
    (hL₁ : ∀ x y, ‖m x - m y‖ ≤ L₁ * ‖x - y‖)
    (hL₂ : ∀ x y, ‖n x - n y‖ ≤ L₂ * ‖x - y‖)
    (hs : ∀ d ξ, r < ‖ξ‖ → f d ξ = 0) :
    ∃ D ≥ 0, ∀ K > 0,
      Integrable (fun q => ‖momentumMultiplierRemainder m n f K q‖ ^ 2) μ₂ ∧
        (∫ q, ‖momentumMultiplierRemainder m n f K q‖ ^ 2 ∂μ₂) ≤ D * K := by
  let V := (∫ p, ballIndicator r p ∂μ) / (2 * Real.pi) ^ 3
  let C := Real.pi * (L₁ * B₂ + B₁ * L₂) * A
  have hV : 0 ≤ V := div_nonneg (integral_nonneg (ballIndicator_nonneg _)) (by positivity)
  have hI : Integrable (fun z => inverseWeight 4 z ^ 2) μ := by
    apply inverseWeight_integrable.mono' ((inverseWeight_continuous 4).pow 2).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖inverseWeight 4 z ^ 2‖ ≤ inverseWeight 4 z
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_of_le_one_right (inverseWeight_nonneg _ _) (inverseWeight_le_one _ _)
  have hInt : 0 ≤ ∫ z, inverseWeight 4 z ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg (inverseWeight 4 z)
  refine ⟨V * C ^ 2 * ∫ z, inverseWeight 4 z ^ 2 ∂μ, by positivity, ?_⟩
  intro K hK
  apply displacementKernel_sq_remainder (momentumMultiplierRemainder_measurable hm hn hf K) hI hK
  · intro z
    obtain ⟨hMeas, hFin, hVol⟩ := scaledMidpointBall hK r z
    refine ⟨_, hMeas, hFin, hVol.le, ?_⟩
    intro p hp
    have hp' : r < ‖average K p z‖ := lt_of_not_ge hp
    simp only [momentumMultiplierRemainder, momentumKernel, hs _ _ hp', mul_zero]
  · exact momentumMultiplierRemainder_bound hf hK hL₁₀ hL₂₀ hB₁ hB₂ hL₁ hL₂


/-- A bounded operator that multiplies Fourier representatives by the
prescribed function of scaled momentum. -/
def HasMomentumMultiplier (m : Space3 → ℂ) (K : ℝ) (G : Spatial →L[ℂ] Spatial) : Prop :=
  ∀ u : Spatial, (𝓕 (G u) : Spatial) =ᵐ[μ]
    fun p => m (average K p 0) * (𝓕 u : Spatial) p

def gatedSymbol (m n : Space3 → ℂ) (a : Space3 × Space3 → ℂ) (q : Space3 × Space3) : ℂ :=
  (m q.2 * n q.2) * a q

private theorem positionFourier_gated (m n : Space3 → ℂ) (a : Space3 × Space3 → ℂ) (d ξ : Space3) :
    positionFourier (gatedSymbol m n a) d ξ = (m ξ * n ξ) * positionFourier a d ξ := by
  simp only [positionFourier, Real.fourier_eq', gatedSymbol, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

set_option maxHeartbeats 1500000 in
/-- The operator sandwich by Fourier multipliers differs from Weyl
quantization of its literal midpoint symbol by a squared
Hilbert–Schmidt remainder of order K. -/
theorem weylPosition_multiplier_hilbertSchmidt_sq {m n : Space3 → ℂ}
    (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n) (hcm : HasCompactSupport m) (hcn : HasCompactSupport n)
    {a : Space3 × Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hca : HasCompactSupport a) :
    ∃ D ≥ 0, ∀ K > 0, ∀ G T H U : Spatial →L[ℂ] Spatial,
      HasMomentumMultiplier m K G → HasPositionWeylKernel a K T → HasMomentumMultiplier n K H →
      HasPositionWeylKernel (gatedSymbol m n a) K U →
      ∀ {I : Type u} [Countable I] (basis : HilbertBasis I ℂ Spatial),
        Summable (fun i => ‖(G.comp (T.comp H) - U) (basis i)‖ ^ 2) ∧
          (∑' i, ‖(G.comp (T.comp H) - U) (basis i)‖ ^ 2) ≤ D * K := by
  obtain ⟨A, L, hf⟩ := positionFourier_jet ha hca
  have hmid : ContDiff ℝ ∞ (gatedSymbol m n a) :=
    ((hm.comp contDiff_snd).mul (hn.comp contDiff_snd)).mul ha
  have hcmid : HasCompactSupport (gatedSymbol m n a) := hca.mul_left
  obtain ⟨A₀, L₀, h₀⟩ := positionFourier_jet hmid hcmid
  obtain ⟨B₁, hB₁⟩ := hcm.exists_bound_of_continuous hm.continuous
  obtain ⟨B₂, hB₂⟩ := hcn.exists_bound_of_continuous hn.continuous
  obtain ⟨L₁, hL₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcm hm (by simp)
  obtain ⟨L₂, hL₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcn hn (by simp)
  have hLip₁ (x y : Space3) : ‖m x - m y‖ ≤ (L₁ : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hL₁.dist_le_mul x y
  have hLip₂ (x y : Space3) : ‖n x - n y‖ ≤ (L₂ : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hL₂.dist_le_mul x y
  obtain ⟨r, hr⟩ := positionFourier_zero_outside hca
  obtain ⟨D, hD, hError⟩ := momentumMultiplier_remainder_sq hm.continuous hn.continuous hf
    L₁.coe_nonneg L₂.coe_nonneg hB₁ hB₂ hLip₁ hLip₂ hr
  refine ⟨D, hD, ?_⟩
  intro K hK G T H U hG hT hH hU I _ basis
  let k := momentumKernel (positionFourier a) K
  let k₀ := momentumKernel (positionFourier (gatedSymbol m n a)) K
  let k₁ := fun q : Space3 × Space3 => m (average K q.1 0) *
    n (average K (q.1 + q.2) 0) * k q
  let e := momentumMultiplierRemainder m n (positionFourier a) K
  have he : e = k₁ - k₀ := by
    funext q
    simp only [e, k₁, k₀, k, momentumMultiplierRemainder, momentumKernel, positionFourier_gated, Pi.sub_apply]
    ring
  have hB₁₀ := (norm_nonneg (m 0)).trans (hB₁ 0)
  have hB₂₀ := (norm_nonneg (n 0)).trans (hB₂ 0)
  have hk := momentumKernel_measurable hf K
  have hk₀ := momentumKernel_measurable h₀ K
  have hk₁ : Measurable k₁ := by
    have h₁ : Continuous (fun q : Space3 × Space3 => average K q.1 0) := by unfold average; fun_prop
    have h₂ : Continuous (fun q : Space3 × Space3 => average K (q.1 + q.2) 0) := by unfold average; fun_prop
    exact ((hm.continuous.comp h₁).mul (hn.continuous.comp h₂)).measurable.mul hk
  have hbd₁ (p z : Space3) : ‖k₁ (p,z)‖ ≤ (B₁ * B₂ * A) * inverseWeight 4 z := by
    simp only [k₁, norm_mul]
    rw [mul_assoc (B₁ * B₂) A]
    exact mul_le_mul (mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) hB₁₀)
      (momentumKernel_bound hf K p z) (norm_nonneg _) (mul_nonneg hB₁₀ hB₂₀)
  have hbd₀ := momentumKernel_bound h₀ K
  have hi₁ := fourthWeight_integrable.const_mul (B₁ * B₂ * A)
  have hi₀ := fourthWeight_integrable.const_mul A₀
  have hem := momentumMultiplierRemainder_measurable hm.continuous hn.continuous hf K
  have heb := momentumMultiplierRemainder_bound hf hK L₁.coe_nonneg L₂.coe_nonneg hB₁ hB₂ hLip₁ hLip₂
  let C := Real.pi * ((L₁ : ℝ) * B₂ + B₁ * (L₂ : ℝ)) * A / K
  have hei := fourthWeight_integrable.const_mul C
  let E := kernelOperator hem hei heb
  let M₁ := kernelOperator hk₁ hi₁ hbd₁
  let M₀ := momentumOperator h₀ K
  have hE : M₁ - M₀ = E := by
    ext v : 1
    apply ext_inner_right ℂ
    intro w
    change ⟪(kernelOperator hk₁ hi₁ hbd₁ - momentumOperator h₀ K) v,w⟫_ℂ =
      ⟪kernelOperator hem hei heb v,w⟫_ℂ
    rw [sub_apply, inner_sub_left, kernelOperator_inner, momentumOperator_inner,
      kernelOperator_inner]
    change (∫ q, kernelIntegrand k₁ v w q ∂μ₂) - (∫ q, kernelIntegrand k₀ v w q ∂μ₂) =
      ∫ q, kernelIntegrand e v w q ∂μ₂
    rw [he, kernelIntegrand_sub]
    exact (integral_sub (kernelIntegrand_bound hk₁ hi₁ hbd₁ v w).1
      (kernelIntegrand_bound hk₀ hi₀ hbd₀ v w).1).symm
  have hRead (v : Spatial) : (𝓕 (G (T (H v))) : Spatial) = M₁ (𝓕 v) := by
    apply Lp.ext
    have hrT : (𝓕 (T (H v)) : Spatial) =ᵐ[μ] rowRead k (𝓕 (H v)) := by
      rw [weylFourier_intertwines ha hca hf hK hT]
      exact kernelOperator_ae_rowRead hk (fourthWeight_integrable.const_mul A)
        (momentumKernel_bound hf K) _
    have hr₁ := kernelOperator_ae_rowRead hk₁ hi₁ hbd₁ (𝓕 v)
    filter_upwards [hG (T (H v)), hrT, hr₁] with p hpG hpT hp₁
    rw [hpG, hpT, hp₁, rowRead, rowRead, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(measurePreserving_add_left μ p).quasiMeasurePreserving.ae (hH v)] with z hz
    change m (average K p 0) * (k (p,z) * (𝓕 (H v) : Spatial) (p + z)) =
      k₁ (p,z) * (𝓕 v : Spatial) (p + z)
    rw [hz]
    dsimp only [k₁]
    ring
  have hF (v : Spatial) : (𝓕 ((G.comp (T.comp H) - U) v) : Spatial) = E (𝓕 v) := by
    change (Lp.fourierTransformₗᵢ Space3 ℂ) ((G.comp (T.comp H) - U) v) = _
    rw [sub_apply, map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (𝓕 (G (T (H v))) : Spatial) - (𝓕 (U v) : Spatial) = _
    rw [hRead, weylFourier_intertwines hmid hcmid h₀ hK hU, ← hE, sub_apply]
  obtain ⟨hi, hbound⟩ := hError K hK
  have h := displacementKernel_hilbertSchmidt_sq hem hi
    (kernelOperator_ae_rowRead hem hei heb) (fourierBasis basis)
  have hpoint (i : I) : ‖E (fourierBasis basis i)‖ ^ 2 = ‖(G.comp (T.comp H) - U) (basis i)‖ ^ 2 := by
    rw [fourierBasis_apply, ← hF, Lp.norm_fourier_eq]
  have hs : HasSum (fun i => ‖(G.comp (T.comp H) - U) (basis i)‖ ^ 2)
      (∫ q, ‖e q‖ ^ 2 ∂μ₂) := (congrArg (fun f : I → ℝ => HasSum f _) (funext hpoint)).mp h
  exact ⟨hs.summable, hs.tsum_eq.trans_le hbound⟩


set_option maxHeartbeats 1500000 in
/-- The finite matrix sandwich by Fourier multipliers differs from its
literal pointwise symbol product by a squared Hilbert–Schmidt remainder
of order K, summed across orthonormal components. -/
theorem matrixWeyl_multiplier_hilbertSchmidt_sq {J : Type*} [Fintype J]
    {m n : Space3 → Matrix J J ℂ} {a : Space3 × Space3 → Matrix J J ℂ}
    (hm : ∀ i j, ContDiff ℝ ∞ (fun p => m p i j))
    (hn : ∀ i j, ContDiff ℝ ∞ (fun p => n p i j))
    (hcm : ∀ i j, HasCompactSupport (fun p => m p i j))
    (hcn : ∀ i j, HasCompactSupport (fun p => n p i j))
    (ha : ∀ i j, ContDiff ℝ ∞ (fun q => a q i j))
    (hca : ∀ i j, HasCompactSupport (fun q => a q i j)) :
    ∃ D ≥ 0, ∀ K > 0, ∀ G T H U : J → J → Spatial →L[ℂ] Spatial,
      (∀ i j, HasMomentumMultiplier (fun p => m p i j) K (G i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => a q i j) K (T i j)) →
      (∀ i j, HasMomentumMultiplier (fun p => n p i j) K (H i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => (m q.2 * a q * n q.2) i j) K (U i j)) →
      ∀ {I : Type u} [Countable I] (basis : HilbertBasis I ℂ Spatial),
        (∀ i j, Summable (fun l => ‖((∑ kl : J × J, (G i kl.1).comp
          ((T kl.1 kl.2).comp (H kl.2 j))) - U i j) (basis l)‖ ^ 2)) ∧
        (∑ i, ∑ j, ∑' l, ‖((∑ kl : J × J, (G i kl.1).comp
          ((T kl.1 kl.2).comp (H kl.2 j))) - U i j) (basis l)‖ ^ 2) ≤ D * K := by
  classical
  choose D hD HD using fun i j (kl : J × J) => weylPosition_multiplier_hilbertSchmidt_sq.{u}
    (hm i kl.1) (hn kl.2 j) (hcm i kl.1) (hcn kl.2 j) (ha kl.1 kl.2) (hca kl.1 kl.2)
  let C (i j : J) := (Fintype.card (J × J) : ℝ) * ∑ kl, D i j kl
  have hC (i j : J) : 0 ≤ C i j :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun kl _ => hD i j kl)
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hC i j), ?_⟩
  intro K hK G T H U hG hT hH hU I _ basis
  have hEach (i j : J) :
      Summable (fun l => ‖((∑ kl : J × J, (G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j))) -
        U i j) (basis l)‖ ^ 2) ∧
      (∑' l, ‖((∑ kl : J × J, (G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j))) -
        U i j) (basis l)‖ ^ 2) ≤ C i j * K := by
    let c (kl : J × J) := gatedSymbol (fun p => m p i kl.1)
      (fun p => n p kl.2 j) (fun q => a q kl.1 kl.2)
    have hc (kl : J × J) : ContDiff ℝ ∞ (c kl) :=
      (((hm i kl.1).comp contDiff_snd).mul ((hn kl.2 j).comp contDiff_snd)).mul (ha kl.1 kl.2)
    have hcc (kl : J × J) : HasCompactSupport (c kl) := (hca kl.1 kl.2).mul_left
    choose W hW using fun kl => weylPosition_kernel_exists (hc kl) (hcc kl) hK
    have hUV : U i j = ∑ kl, W kl := by
      apply weylPosition_unique (hU i j)
      have hsym : (fun q => ∑ kl, c kl q) = fun q => (m q.2 * a q * n q.2) i j := by
        funext q
        simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type, c, gatedSymbol]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [← hsym]
      exact weylPosition_finsetSum Finset.univ c hc hcc hK hW
    have h := sum_sq_tsum_bound
      (v := fun kl l => ((G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j)) - W kl) (basis l))
      (D := fun kl => D i j kl * K)
      (fun kl => HD i j kl K hK _ _ _ _ (hG i kl.1) (hT kl.1 kl.2) (hH kl.2 j) (hW kl) basis)
    have he (l : I) :
        (∑ kl : J × J, ((G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j)) - W kl) (basis l)) =
        ((∑ kl : J × J, (G i kl.1).comp ((T kl.1 kl.2).comp (H kl.2 j))) - U i j) (basis l) := by
      rw [hUV, ← Finset.sum_sub_distrib, sum_apply]
    simpa only [he, C, Finset.sum_mul, mul_assoc] using h
  refine ⟨fun i j => (hEach i j).1, ?_⟩
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hEach i j).2

open PressureFillingSemiclassical (radialGate radialGate_support positiveSymbol positiveSymbol_support)
open PressureFillingWeylPhaseVolume (scalarTTProjection scalarTTProjection_idempotent widerGate_plateau)
open PressureFillingWeylTrace (fillingTT_symbolPower)
open QG.Boson.TensorTests (contDiffAt_screenCoordinate)

/-- The wider frequency multiplier on the full orthonormal components. -/
def fillingTT_gate (α β d : ℝ) (p : Space3) : Matrix Component Component ℂ :=
  (radialGate α β d ‖p‖ : ℂ) • scalarTTProjection p

theorem fillingTT_gate_smooth_compact {α β d : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d)
    (i j : Component) : ContDiff ℝ ∞ (fun p => fillingTT_gate α β d p i j) ∧
    HasCompactSupport (fun p => fillingTT_gate α β d p i j) := by
  have ha : ContDiff ℝ ∞ (fun p : Space3 => (radialGate α β d ‖p‖ : ℂ)) := by
    have hsq : ContDiff ℝ ∞ (fun p : Space3 => ‖p‖ ^ 2) := contDiff_id.norm_sq ℝ
    unfold radialGate
    exact Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const d)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const d)))
  have hz (p : Space3) (hp : ‖p‖ ≤ α) : radialGate α β d ‖p‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hp) (radialGate_support hβ hd (norm_nonneg _) h).1
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p = 0
    · have hu : {k : Space3 | ‖k‖ < α} ∈ 𝓝 p :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [hp] using hα)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hu] with k hk
      simp [fillingTT_gate, hz k (le_of_lt hk)]
    · exact ha.contDiffAt.mul (contDiffAt_screenCoordinate j i hp)
  · refine (isCompact_closedBall (0 : Space3) β).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ Metric.isClosed_closedBall
    intro p hp
    have hg : radialGate α β d ‖p‖ ≠ 0 := by
      intro he
      exact hp (by simp [fillingTT_gate, he])
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (radialGate_support hβ hd (norm_nonneg p) hg).2.le

/-- On the position symbol's support the two wider projected gates
preserve the literal scalar-plus-TT Weyl comparison symbol. -/
theorem fillingTT_widerGate_symbol {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 < ε) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2)
    (n : ℕ) (q : Space3 × Space3) :
    fillingTT_gate αGate βGate d q.2 * fillingTT_symbolPower b α β δ ε n q *
      fillingTT_gate αGate βGate d q.2 = fillingTT_symbolPower b α β δ ε n q := by
  by_cases hq : positiveSymbol b α β δ ε q = 0
  · simp [fillingTT_symbolPower, hq]
  · obtain ⟨O, _, hSupp, hGate⟩ := widerGate_plateau hb hα hβ hε hd hl hu
    have hq₀ : q.2 ≠ 0 := by
      have hp := (positiveSymbol_support hb hβ hε hq).2.1.1
      exact norm_pos_iff.mp (hα.trans_lt hp)
    rw [fillingTT_gate, hGate q (hSupp (subset_closure hq)), Complex.ofReal_one, one_smul]
    simp only [fillingTT_symbolPower, Matrix.mul_smul, Matrix.smul_mul,
      (scalarTTProjection_idempotent hq₀).eq]


/-- The ungated scalar position symbol on the full component space. -/
def fillingScalar_symbol (b α β δ ε : ℝ) (q : Space3 × Space3) : Matrix Component Component ℂ :=
  positiveSymbol b α β δ ε q • (1 : Matrix Component Component ℂ)

theorem fillingTT_widerGate_scalar_symbol {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 < ε) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2)
    (q : Space3 × Space3) :
    fillingTT_gate αGate βGate d q.2 * fillingScalar_symbol b α β δ ε q *
      fillingTT_gate αGate βGate d q.2 = fillingTT_symbolPower b α β δ ε 0 q := by
  by_cases hq : positiveSymbol b α β δ ε q = 0
  · simp [fillingScalar_symbol, fillingTT_symbolPower, hq]
  · obtain ⟨O, _, hSupp, hGate⟩ := widerGate_plateau hb hα hβ hε hd hl hu
    have hq₀ : q.2 ≠ 0 := norm_pos_iff.mp
      (hα.trans_lt (positiveSymbol_support hb hβ hε hq).2.1.1)
    obtain ⟨t, _, ht⟩ := PressureFillingSemiclassical.positiveSymbol_mem b α β δ ε q
    rw [fillingTT_gate, hGate q (hSupp (subset_closure hq)), Complex.ofReal_one, one_smul]
    simp only [fillingScalar_symbol, fillingTT_symbolPower, zero_add, pow_one, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, (scalarTTProjection_idempotent hq₀).eq, ht, Complex.ofReal_re]

/-- The literal wider-gated scalar Weyl sandwich has the projected first
comparison symbol with a squared Hilbert–Schmidt error of order K. -/
theorem fillingTT_first_comparison_sq {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) :
    ∃ D ≥ 0, ∀ K > 0, ∀ G T U : Component → Component → Spatial →L[ℂ] Spatial,
      (∀ i j, HasMomentumMultiplier (fun p => fillingTT_gate αGate βGate d p i j) K (G i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingScalar_symbol b α β δ ε q i j) K (T i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 0 q i j) K (U i j)) →
      ∀ {I : Type u} [Countable I] (basis : HilbertBasis I ℂ Spatial),
        (∀ i j, Summable (fun l => ‖((∑ kl : Component × Component, (G i kl.1).comp
          ((T kl.1 kl.2).comp (G kl.2 j))) - U i j) (basis l)‖ ^ 2)) ∧
        (∑ i, ∑ j, ∑' l, ‖((∑ kl : Component × Component, (G i kl.1).comp
          ((T kl.1 kl.2).comp (G kl.2 j))) - U i j) (basis l)‖ ^ 2) ≤ D * K := by
  have hg (i j : Component) := fillingTT_gate_smooth_compact hαGate hβGate hd i j
  have ha (i j : Component) : ContDiff ℝ ∞ (fun q => fillingScalar_symbol b α β δ ε q i j) :=
    (PressureFillingSemiclassical.positiveSymbol_smooth ..).mul contDiff_const
  have hc (i j : Component) : HasCompactSupport (fun q => fillingScalar_symbol b α β δ ε q i j) :=
    (PressureFillingSemiclassical.positiveSymbol_compact (α := α) (δ := δ) hb hβ hε).mul_right
  obtain ⟨D, hD, h⟩ := matrixWeyl_multiplier_hilbertSchmidt_sq.{u}
    (fun i j => (hg i j).1) (fun i j => (hg i j).1) (fun i j => (hg i j).2)
    (fun i j => (hg i j).2) ha hc
  refine ⟨D, hD, ?_⟩
  intro K hK G T U hG hT hU I _ basis
  exact h K hK G T G U hG hT hG
    (fun i j => by simpa only [fillingTT_widerGate_scalar_symbol hb hα hβ hε hd hl hu] using hU i j) basis

/-- Squaring the literal first comparison symbol gives the second
comparison symbol through projection idempotence. -/
theorem fillingTT_symbol_sq {b α β δ ε : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hε : 0 < ε) (q : Space3 × Space3) :
    fillingTT_symbolPower b α β δ ε 0 q * fillingTT_symbolPower b α β δ ε 0 q =
      fillingTT_symbolPower b α β δ ε 1 q := by
  by_cases hq : positiveSymbol b α β δ ε q = 0
  · simp [fillingTT_symbolPower, hq]
  · have hq₀ : q.2 ≠ 0 := norm_pos_iff.mp
      (hα.trans_lt (positiveSymbol_support hb hβ hε hq).2.1.1)
    simp only [fillingTT_symbolPower, zero_add, pow_one, Complex.ofReal_pow]
    rw [smul_mul_smul_comm, (scalarTTProjection_idempotent hq₀).eq, pow_two]



private theorem weylKernel_conj_swap (a : Space3 × Space3 → ℂ) (K : ℝ) (x z : Space3) :
    weylKernel (fun q => conj (a q)) K (x,z) = conj (weylKernel a K (x + z, -z)) := by
  have hmid : midpointOffset (x + z) (-z) = midpointOffset x z := by
    unfold midpointOffset
    module
  simp only [weylKernel, hmid, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
  rw [← Complex.exp_conj]
  congr 2
  simp [inner_neg_right]

/-- The adjoint of an exact position Weyl operator quantizes the conjugate
symbol, by exchanging input and output in the displacement coordinates. -/
theorem weylPosition_adjoint {a : Space3 × Space3 → ℂ} {K : ℝ}
    {T : Spatial →L[ℂ] Spatial} (hT : HasPositionWeylKernel a K T) :
    HasPositionWeylKernel (fun q => conj (a q)) K T.adjoint := by
  intro u v
  let e : (Space3 × Space3) ≃ᵐ (Space3 × Space3) :=
    { toFun := fun q => (q.1 + q.2,-q.2)
      invFun := fun q => (q.1 + q.2,-q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      measurable_toFun := by
        change Measurable (fun q : Space3 × Space3 => (q.1 + q.2,-q.2))
        fun_prop
      measurable_invFun := by
        change Measurable (fun q : Space3 × Space3 => (q.1 + q.2,-q.2))
        fun_prop }
  have he : MeasurePreserving e μ₂ μ₂ := by
    have hn := (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)
    exact hn.comp (measurePreserving_add_prod μ μ)
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm u (T v), hT v u, ← integral_conj]
  change (∫ q, conj (kernelIntegrand (weylKernel a K) v u q) ∂μ₂) =
    ∫ q, kernelIntegrand (weylKernel (fun p => conj (a p)) K) u v q ∂μ₂
  rw [← he.integral_comp' (fun q => conj (kernelIntegrand (weylKernel a K) v u q))]
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  obtain ⟨x,z⟩ := q
  rw [show e (x,z) = (x + z,-z) from rfl]
  simp only [kernelIntegrand, weylKernel_conj_swap, add_neg_cancel_right,
    map_mul, Complex.conj_conj]
  ring

/-- The adjoint of the first matrix Weyl comparison composed with itself
has the second comparison symbol and a squared Hilbert–Schmidt error of
order K in the orthonormal component expansion. -/
theorem fillingTT_modelGram_remainder_sq {b α β δ ε : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ D ≥ 0, ∀ K > 0, ∀ T U : Component → Component → Spatial →L[ℂ] Spatial,
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 0 q i j) K (T i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 1 q i j) K (U i j)) →
      ∀ {I : Type u} [Countable I] (basis : HilbertBasis I ℂ Spatial),
        (∀ i j, Summable (fun l => ‖((∑ k, (T k i).adjoint.comp (T k j)) - U i j) (basis l)‖ ^ 2)) ∧
        (∑ i, ∑ j, ∑' l, ‖((∑ k, (T k i).adjoint.comp (T k j)) - U i j) (basis l)‖ ^ 2) ≤ D * K := by
  have ha := PressureFillingWeylTrace.fillingTT_symbolPower_smooth (δ := δ) hb hα hβ hε 0
  have hc := PressureFillingWeylTrace.fillingTT_symbolPower_compact (α := α) (δ := δ) hb hβ hε 0
  obtain ⟨D, hD, h⟩ := matrixWeyl_product_hilbertSchmidt_sq.{u} ha hc ha hc
  refine ⟨D, hD, ?_⟩
  intro K hK T U hT hU I _ basis
  have hHerm (q : Space3 × Space3) (i j : Component) :
      conj (fillingTT_symbolPower b α β δ ε 0 q j i) = fillingTT_symbolPower b α β δ ε 0 q i j := by
    have hP := PressureFillingWeylPhaseVolume.scalarTTProjection_hermitian q.2
    have hp := congrArg (fun M : Matrix Component Component ℂ => M i j) hP
    change conj (scalarTTProjection q.2 j i) = scalarTTProjection q.2 i j at hp
    simp only [fillingTT_symbolPower, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, hp]
  exact h K hK (fun i j => (T j i).adjoint) T U
    (fun i j => by simpa only [hHerm] using weylPosition_adjoint (hT j i)) hT
    (fun i j => by simpa only [fillingTT_symbol_sq hb hα.le hβ hε] using hU i j) basis

/-- Taking adjoints preserves the Hilbert–Schmidt square on the same basis. -/
theorem adjoint_hilbertSchmidt_sq {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (basis : HilbertBasis I ℂ H) (E : H →L[ℂ] H)
    (hE : Summable (fun i => ‖E (basis i)‖ ^ 2)) :
    Summable (fun i => ‖E.adjoint (basis i)‖ ^ 2) ∧
      (∑' i, ‖E.adjoint (basis i)‖ ^ 2) = ∑' i, ‖E (basis i)‖ ^ 2 := by
  let f (i j : I) := ENNReal.ofReal (‖⟪E (basis i), basis j⟫_ℂ‖ ^ 2)
  have hf (i : I) : (∑' j, f i j) = ENNReal.ofReal (‖E (basis i)‖ ^ 2) := by
    have hs := basis_row_hasSum basis (E (basis i))
    dsimp only [f]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
  have hg (i : I) : (∑' j, f j i) = ENNReal.ofReal (‖E.adjoint (basis i)‖ ^ 2) := by
    have hs := basis_row_hasSum basis (E.adjoint (basis i))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
    refine tsum_congr fun j => ?_
    dsimp only [f]
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm (E (basis j)) (basis i),
      Complex.norm_conj]
  have hswap : (∑' i, ENNReal.ofReal (‖E.adjoint (basis i)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖E (basis i)‖ ^ 2) := by
    simp_rw [← hg, ← hf]
    exact ENNReal.tsum_comm (f := fun i j => f j i)
  have hAdj : Summable (fun i => ‖E.adjoint (basis i)‖ ^ 2) := by
    have hi := ENNReal.summable_toReal (hswap.trans_ne hE.tsum_ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hi
  refine ⟨hAdj, ?_⟩
  simpa only [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hAdj,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hE,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)] using hswap

private theorem comp_left_hilbertSchmidt_sq {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (basis : HilbertBasis I ℂ H) (T E : H →L[ℂ] H)
    (hE : Summable (fun i => ‖E (basis i)‖ ^ 2)) :
    Summable (fun i => ‖(T.comp E) (basis i)‖ ^ 2) ∧
      (∑' i, ‖(T.comp E) (basis i)‖ ^ 2) ≤ ‖T‖ ^ 2 * ∑' i, ‖E (basis i)‖ ^ 2 := by
  have hdom := hE.mul_left (‖T‖ ^ 2)
  have hpoint (i : I) : ‖(T.comp E) (basis i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖E (basis i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (E (basis i))) 2
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpoint hdom
  exact ⟨hs, (hs.tsum_le_tsum hpoint hdom).trans_eq (hE.tsum_mul_left _)⟩

set_option maxHeartbeats 1000000 in
/-- Transfer the two Hilbert–Schmidt comparisons to the positive Gram
operator. The order-K error coefficients also track the operator norms
of the two first comparison operators. -/
theorem gram_hilbertSchmidt_sq_of_remainders {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (basis : HilbertBasis I ℂ H)
    (B B₀ A₀ : H →L[ℂ] H) {K D₁ D₂ : ℝ}
    (hSummable₁ : Summable (fun i => ‖(B - B₀) (basis i)‖ ^ 2))
    (hErr₁ : (∑' i, ‖(B - B₀) (basis i)‖ ^ 2) ≤ D₁ * K)
    (hSummable₂ : Summable (fun i => ‖(B₀.adjoint.comp B₀ - A₀) (basis i)‖ ^ 2))
    (hErr₂ : (∑' i, ‖(B₀.adjoint.comp B₀ - A₀) (basis i)‖ ^ 2) ≤ D₂ * K) :
    Summable (fun i => ‖(B.adjoint.comp B - A₀) (basis i)‖ ^ 2) ∧
      (∑' i, ‖(B.adjoint.comp B - A₀) (basis i)‖ ^ 2) ≤
        (3 * ((‖B‖ ^ 2 + ‖B₀‖ ^ 2) * D₁ + D₂)) * K := by
  let E := B - B₀
  obtain ⟨hsL, hL⟩ := comp_left_hilbertSchmidt_sq basis B.adjoint E hSummable₁
  obtain ⟨hsR', hR'⟩ := comp_left_hilbertSchmidt_sq basis B₀.adjoint E hSummable₁
  obtain ⟨hsR, hR⟩ := adjoint_hilbertSchmidt_sq basis (B₀.adjoint.comp E) hsR'
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hsR hR
  have hDecomp : B.adjoint.comp B - A₀ =
      B.adjoint.comp E + E.adjoint.comp B₀ + (B₀.adjoint.comp B₀ - A₀) := by
    simp only [E, ← ContinuousLinearMap.star_eq_adjoint, star_sub, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp]
    abel
  let v (k : Fin 3) (i : I) := (![B.adjoint.comp E, E.adjoint.comp B₀,
    B₀.adjoint.comp B₀ - A₀] : Fin 3 → H →L[ℂ] H) k (basis i)
  let C : Fin 3 → ℝ := ![‖B‖ ^ 2 * (D₁ * K), ‖B₀‖ ^ 2 * (D₁ * K), D₂ * K]
  have h (k : Fin 3) : Summable (fun i => ‖v k i‖ ^ 2) ∧ (∑' i, ‖v k i‖ ^ 2) ≤ C k := by
    fin_cases k
    · change Summable (fun i => ‖(B.adjoint.comp E) (basis i)‖ ^ 2) ∧
        (∑' i, ‖(B.adjoint.comp E) (basis i)‖ ^ 2) ≤ ‖B‖ ^ 2 * (D₁ * K)
      refine ⟨hsL, hL.trans ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hErr₁ (sq_nonneg ‖B‖)
    · change Summable (fun i => ‖(E.adjoint.comp B₀) (basis i)‖ ^ 2) ∧
        (∑' i, ‖(E.adjoint.comp B₀) (basis i)‖ ^ 2) ≤ ‖B₀‖ ^ 2 * (D₁ * K)
      refine ⟨hsR, hR.trans_le (hR'.trans ?_)⟩
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left hErr₁ (sq_nonneg ‖B₀‖)
    · exact ⟨hSummable₂, hErr₂⟩
  have ht := sum_sq_tsum_bound h
  have he (i : I) : (∑ k, v k i) = (B.adjoint.comp B - A₀) (basis i) := by
    simp [v, Fin.sum_univ_three, hDecomp]
  rw [show (Fintype.card (Fin 3) : ℝ) * ∑ k, C k =
    (3 * ((‖B‖ ^ 2 + ‖B₀‖ ^ 2) * D₁ + D₂)) * K by simp [C, Fin.sum_univ_three]; ring] at ht
  simpa only [he] using ht


/-- The two trace comparisons follow from the first operator error,
the model Gram error, and the leading Weyl masses on the same Hilbert
space. Uniform operator norm bounds give scale-independent coefficients. -/
theorem positive_power_traces_of_modelGram_remainder {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (basis : HilbertBasis I ℂ H)
    (B B₀ A₀ : H →L[ℂ] H) {K V₁ V₂ D₁ D₂ M₁ M₂ : ℝ} (hK : 1 ≤ K)
    (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hB : ‖B‖ ≤ M₁) (hB₀ : ‖B₀‖ ≤ M₂)
    (hModel₁ : HasSum (fun i => ‖B₀ (basis i)‖ ^ 2) (V₁ * K ^ 3))
    (hModel₂ : HasSum (fun i => ‖A₀ (basis i)‖ ^ 2) (V₂ * K ^ 3))
    (hSummable₁ : Summable (fun i => ‖(B - B₀) (basis i)‖ ^ 2))
    (hErr₁ : (∑' i, ‖(B - B₀) (basis i)‖ ^ 2) ≤ D₁ * K)
    (hSummable₂ : Summable (fun i => ‖(B₀.adjoint.comp B₀ - A₀) (basis i)‖ ^ 2))
    (hErr₂ : (∑' i, ‖(B₀.adjoint.comp B₀ - A₀) (basis i)‖ ^ 2) ≤ D₂ * K) :
    let D := 3 * ((M₁ ^ 2 + M₂ ^ 2) * D₁ + D₂)
    let A := B.adjoint.comp B
    let Tr₁ := fun i => (⟪basis i, A (basis i)⟫_ℂ).re
    let Tr₂ := fun i => (⟪basis i, A (A (basis i))⟫_ℂ).re
    (Summable Tr₁ ∧ |(∑' i, Tr₁ i) - V₁ * K ^ 3| ≤ (2 * √D₁ * √V₁ + D₁) * K ^ 2) ∧
    (Summable Tr₂ ∧ |(∑' i, Tr₂ i) - V₂ * K ^ 3| ≤ (2 * √D * √V₂ + D) * K ^ 2) := by
  obtain ⟨hs, hsq⟩ := gram_hilbertSchmidt_sq_of_remainders basis B B₀ A₀ hSummable₁ hErr₁ hSummable₂ hErr₂
  let D := 3 * ((M₁ ^ 2 + M₂ ^ 2) * D₁ + D₂)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound : (3 * ((‖B‖ ^ 2 + ‖B₀‖ ^ 2) * D₁ + D₂)) * K ≤ D * K := by
    dsimp [D]
    have hsum := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hB 2)
      (pow_le_pow_left₀ (norm_nonneg _) hB₀ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hsum hD₁) D₂) (by norm_num)) (by linarith)
  exact PressureFillingWeylTrace.positive_power_traces_of_remainders basis B B₀ A₀
    hK hV₁ hV₂ hD₁ hD hModel₁ hModel₂
    (by simpa only [sub_apply] using hSummable₁) (by simpa only [sub_apply] using hErr₁)
    (by simpa only [sub_apply] using hs) (by simpa only [sub_apply] using hsq.trans hbound)


private theorem hasSum_sq_of_component_norms {J I H : Type*} [Fintype J] [NormedAddCommGroup H]
    (v : J × I → H) (f : J → J → I → ℝ)
    (hPoint : ∀ j l, ‖v (j,l)‖ ^ 2 = ∑ i, f i j l)
    (hf : ∀ i j, Summable (f i j)) :
    HasSum (fun p => ‖v p‖ ^ 2) (∑ i, ∑ j, ∑' l, f i j l) := by
  have hS (j : J) : Summable fun l => ‖v (j,l)‖ ^ 2 := by
    simp_rw [hPoint]
    exact summable_sum fun i _ => hf i j
  have hs : Summable fun p => ‖v p‖ ^ 2 :=
    (summable_prod_of_nonneg (fun p => sq_nonneg ‖v p‖)).mpr ⟨hS, Summable.of_finite⟩
  have hCol (j : J) : (∑' l, ‖v (j,l)‖ ^ 2) = ∑ i, ∑' l, f i j l := by
    simp_rw [hPoint]
    exact Summable.tsum_finsetSum (fun i _ => hf i j)
  have he : (∑' p, ‖v p‖ ^ 2) = ∑ i, ∑ j, ∑' l, f i j l := by
    rw [hs.tsum_prod' hS, tsum_fintype]
    simp_rw [hCol]
    exact Finset.sum_comm
  exact he ▸ hs.hasSum

/-- Phase-volume coefficient for the first or second positive trace in
the unitary Fourier normalization. -/
def fillingTT_trace_coefficient (b α β δ ε : ℝ) (n : ℕ) : ℝ :=
  3 / (2 * Real.pi) ^ 3 * ∫ q, (positiveSymbol b α β δ ε q).re ^ (2 * (n + 1)) ∂μ₂

private theorem fillingTT_model_hasSum {b α β δ ε : ℝ} (hb : 0 ≤ b)
    (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) {K : ℝ} (hK : 0 < K) (n : ℕ)
    {I H : Type*} [Countable I] [NormedAddCommGroup H] (v : Component × I → H)
    (basis : HilbertBasis I ℂ Spatial) (T : Component → Component → Spatial →L[ℂ] Spatial)
    (hT : ∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε n q i j) K (T i j))
    (hNorm : ∀ j l, ‖v (j,l)‖ ^ 2 = ∑ i, ‖T i j (basis l)‖ ^ 2) :
    HasSum (fun p => ‖v p‖ ^ 2) (fillingTT_trace_coefficient b α β δ ε n * K ^ 3) := by
  have ha := PressureFillingWeylTrace.fillingTT_symbolPower_smooth (δ := δ) hb hα hβ hε n
  have hc := PressureFillingWeylTrace.fillingTT_symbolPower_compact (α := α) (δ := δ) hb hβ hε n
  have hs := hasSum_sq_of_component_norms v _ hNorm (fun i j =>
    (PressureFillingWeylTrace.weyl_hilbertSchmidt_sq (ha i j) (hc i j) hK (hT i j) basis).summable)
  obtain ⟨T', hT', hMass⟩ := PressureFillingWeylTrace.fillingTT_model_hilbertSchmidt_sq (δ := δ)
    hb hα hβ hε hK n basis
  have he : T' = T := funext fun i => funext fun j => weylPosition_unique (hT' i j) (hT i j)
  subst T'
  rw [hMass] at hs
  convert hs using 1
  unfold fillingTT_trace_coefficient
  rw [div_pow]
  ring

set_option maxHeartbeats 1000000 in
/-- The two trace comparisons on any Hilbert realization of the literal gated matrix and
the two Weyl model matrices. The four component norm identities specify the required
orthonormal realization. -/
theorem fillingTT_trace_comparisons {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2)
    {M₁ M₂ : ℝ} :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ K ≥ 1,
      ∀ G T U V : Component → Component → Spatial →L[ℂ] Spatial,
      (∀ i j, HasMomentumMultiplier (fun p => fillingTT_gate αGate βGate d p i j) K (G i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingScalar_symbol b α β δ ε q i j) K (T i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 0 q i j) K (U i j)) →
      (∀ i j, HasPositionWeylKernel (fun q => fillingTT_symbolPower b α β δ ε 1 q i j) K (V i j)) →
      ∀ {I : Type u} [Countable I] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (spatialBasis : HilbertBasis I ℂ Spatial) (basis : HilbertBasis (Component × I) ℂ H)
        (B B₀ A₀ : H →L[ℂ] H), ‖B‖ ≤ M₁ → ‖B₀‖ ≤ M₂ →
      (∀ j l, ‖B₀ (basis (j,l))‖ ^ 2 = ∑ i, ‖U i j (spatialBasis l)‖ ^ 2) →
      (∀ j l, ‖A₀ (basis (j,l))‖ ^ 2 = ∑ i, ‖V i j (spatialBasis l)‖ ^ 2) →
      (∀ j l, ‖(B - B₀) (basis (j,l))‖ ^ 2 = ∑ i, ‖((∑ kl : Component × Component,
        (G i kl.1).comp ((T kl.1 kl.2).comp (G kl.2 j))) - U i j) (spatialBasis l)‖ ^ 2) →
      (∀ j l, ‖(B₀.adjoint.comp B₀ - A₀) (basis (j,l))‖ ^ 2 =
        ∑ i, ‖((∑ k, (U k i).adjoint.comp (U k j)) - V i j) (spatialBasis l)‖ ^ 2) →
      let A := B.adjoint.comp B
      let Tr₁ := fun p => (⟪basis p, A (basis p)⟫_ℂ).re
      let Tr₂ := fun p => (⟪basis p, A (A (basis p))⟫_ℂ).re
      (Summable Tr₁ ∧ |(∑' p, Tr₁ p) - fillingTT_trace_coefficient b α β δ ε 0 * K ^ 3| ≤
        C₁ * K ^ 2) ∧
      (Summable Tr₂ ∧ |(∑' p, Tr₂ p) - fillingTT_trace_coefficient b α β δ ε 1 * K ^ 3| ≤
        C₂ * K ^ 2) := by
  obtain ⟨D₁, hD₁, hFirst⟩ := fillingTT_first_comparison_sq.{u} hb hα.le hβ hε hαGate hβGate hd hl hu
  obtain ⟨D₂, hD₂, hSecond⟩ := fillingTT_modelGram_remainder_sq.{u} hb hα hβ hε
  let V₁ := fillingTT_trace_coefficient b α β δ ε 0
  let V₂ := fillingTT_trace_coefficient b α β δ ε 1
  let D := 3 * ((M₁ ^ 2 + M₂ ^ 2) * D₁ + D₂)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hV₁ : 0 ≤ V₁ := by
    unfold V₁ fillingTT_trace_coefficient
    exact mul_nonneg (by positivity) (integral_nonneg fun q =>
      show 0 ≤ (positiveSymbol b α β δ ε q).re ^ 2 from sq_nonneg _)
  have hV₂ : 0 ≤ V₂ := by
    unfold V₂ fillingTT_trace_coefficient
    exact mul_nonneg (by positivity) (integral_nonneg fun q => by
      rw [pow_mul]
      exact sq_nonneg _)
  refine ⟨2 * √D₁ * √V₁ + D₁, by positivity, 2 * √D * √V₂ + D, by positivity, ?_⟩
  intro K hK G T U V hG hT hU hV I _ H _ _ _ spatialBasis basis B B₀ A₀ hB hB₀ hNorm₁ hNorm₂ hNormE₁ hNormE₂
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨hs₁, hsq₁⟩ := hFirst K hKpos G T U hG hT hU spatialBasis
  obtain ⟨hs₂, hsq₂⟩ := hSecond K hKpos U V hU hV spatialBasis
  have he₁ := hasSum_sq_of_component_norms (fun p => (B - B₀) (basis p)) _ hNormE₁ hs₁
  have he₂ := hasSum_sq_of_component_norms (fun p => (B₀.adjoint.comp B₀ - A₀) (basis p)) _ hNormE₂ hs₂
  exact positive_power_traces_of_modelGram_remainder basis B B₀ A₀ hK hV₁ hV₂ hD₁ hD₂ hB hB₀
    (fillingTT_model_hasSum hb hα hβ hε hKpos 0 (fun p => B₀ (basis p)) spatialBasis U hU hNorm₁)
    (fillingTT_model_hasSum hb hα hβ hε hKpos 1 (fun p => A₀ (basis p)) spatialBasis V hV hNorm₂)
    he₁.summable (he₁.tsum_eq.trans_le hsq₁) he₂.summable (he₂.tsum_eq.trans_le hsq₂)

end QG.Scalar.Binding.PressureFillingWeylTraceRemainder
