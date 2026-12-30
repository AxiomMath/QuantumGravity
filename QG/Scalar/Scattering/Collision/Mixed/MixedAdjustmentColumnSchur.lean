import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel

/-! The isolated angular generator on the vector-valued crossing column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace BoundedFibreKernel

/-- Right angular action on a vector-valued column has the same Schur
bound as the scalar operator with the absolute transposed kernel. -/
theorem norm_columnOperator_le_schur {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (μ : Measure X) [IsFiniteMeasure μ]
    (K : BoundedFibreKernel X) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ᵐ x ∂μ, (∫ y, ‖K.value x y‖ ∂μ) ≤ R)
    (hc : ∀ᵐ y ∂μ, (∫ x, ‖K.value x y‖ ∂μ) ≤ C) :
    ‖K.columnOperator (H := H) μ‖ ≤ Real.sqrt (C * R) := by
  let B : BoundedFibreKernel X :=
    ⟨fun x y => (‖K.value y x‖ : ℂ),
      Complex.continuous_ofReal.measurable.comp (K.measurable.comp measurable_swap).norm,
      K.bound, K.bound_nonneg, fun x y => by simpa using K.entry_le y x⟩
  have hB (x y : X) : ‖B.value x y‖ = ‖K.value y x‖ := by simp [B]
  have hNorm := B.norm_operator_le_schur μ hC hR
    (by simpa only [hB] using hc) (by simpa only [hB] using hr)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  have hg : MemLp (fun x => (‖f x‖ : ℂ)) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp f).norm
  let g := hg.toLp _
  have hcoe : ⇑g =ᵐ[μ] fun x => (‖f x‖ : ℂ) := hg.coeFn_toLp
  have hgf : ‖g‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hcoe] with x hx
    simp [hx]
  have hAct (x : X) : ‖K.actColumn μ f x‖ ≤ ‖B.act μ g x‖ := by
    rw [show B.act μ g x = B.act μ (fun x => (‖f x‖ : ℂ)) x from
      congrFun (B.act_congr_ae μ hcoe) x]
    change ‖∫ y, K.value y x • f y ∂μ‖ ≤ ‖∫ y, (‖K.value y x‖ : ℂ) * (‖f y‖ : ℂ) ∂μ‖
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (norm_nonneg (K.value y x)) (norm_nonneg (f y)))]
    simpa only [norm_smul] using norm_integral_le_integral_norm (μ := μ) (fun y => K.value y x • f y)
  have hDom : ‖K.columnOperator μ f‖ ≤ ‖B.operator μ g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [K.columnOperator_ae_eq μ f, B.operator_ae_eq μ g] with x hx hy
    rw [hx, hy]
    exact hAct x
  exact hDom.trans (((B.operator μ).le_opNorm g).trans
    (mul_le_mul hNorm hgf (norm_nonneg _) (Real.sqrt_nonneg _)))

end BoundedFibreKernel

open private angularPhase_integral_le from QG.Scalar.Scattering.Collision.Angular.AngularSchur
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private RestHilbert from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel

/-- At the physical rest centre the angular generator in each signed
endpoint dressing is uniformly of order mass parameter times two logarithms. -/
theorem exists_norm_mixedAdjustmentColumnOperator_le_small_log (A : CollisionData) (c : Constants) :
    ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {T : ℝ} (r : MixedAdjustmentTrial T)
      (t : PositiveMassParameter), t.val ≤ a →
      ‖(trialMixedRestFibreKernel A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
        (physicalRestCentre c t)).columnOperator (H := RestHilbert.E) angularPhase‖ ≤
        C * (t.val * (1 + Real.log (2/t.val)^2)) := by
  have hAll := mixedAdjustmentAngularControl_small A c
  rcases hAll with ⟨e, he, S, _, hS, _, hControl⟩
  refine ⟨e, he.1, 9*S, by positivity, ?_⟩
  intro T r t ht
  let K := trialMixedRestFibreKernel A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
    (physicalRestCentre c t)
  let D := S * (t.val * (1 + Real.log (2/t.val)^2))
  have ht0 : 0 ≤ t.val := t.property.le
  have hD : 0 ≤ 9 * D := by dsimp [D]; positivity
  obtain ⟨_, hControl⟩ := hControl t ht
  have h := (hControl r r).1
  have hr (x : AngularIndex) : (∫ y, ‖K.value x y‖ ∂angularPhase) ≤ 9 * D := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
    · intro y
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le x y
    · exact h.row x.1 x.2
  have hc (y : AngularIndex) : (∫ x, ‖K.value x y‖ ∂angularPhase) ≤ 9 * D := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_id.prodMk measurable_const)).norm
    · intro x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le x y
    · intro i
      exact h.col y.1 i y.2
  refine (K.norm_columnOperator_le_schur angularPhase hD hD (Eventually.of_forall hr)
    (Eventually.of_forall hc)).trans_eq ?_
  rw [← pow_two, Real.sqrt_sq hD]
  dsimp [D]
  ring

end QG.Scalar.Scattering
