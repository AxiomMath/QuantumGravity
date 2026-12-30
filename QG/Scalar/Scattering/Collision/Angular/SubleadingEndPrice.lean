import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticOperator
import QG.Scalar.Scattering.Collision.Angular.SubleadingPhase
import QG.Scalar.Scattering.Collision.Angular.SubleadingScalarSquare

/-! The angular L¹ cost of the elastic endpoint groups. -/

noncomputable section
open Filter Function MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private BoundedFibreKernel.scale BoundedFibreKernel.operator_scale
  from QG.Scalar.Scattering.Collision.Angular.AngularOperator
open private elasticFibre_operator_integral_norm_le
  from QG.Scalar.Scattering.Collision.Angular.SubleadingElasticOperator

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem elasticEnd_exp_integral_norm_le (K : BoundedFibreKernel Angle)
    {s : ℝ} (hs : |s| ≤ 1) (u : Lp ℂ 2 phaseTwo) :
    (∫ b, ‖(exp (s • (Complex.I • K.operator phaseTwo)) - 1) u b‖ ∂phaseTwo) ≤
      (phaseTwo.real univ * (subleadingElasticFibreSeries K).bound) *
        (∫ a, ‖u a‖ ∂phaseTwo) := by
  let Kt := BoundedFibreKernel.scale (s : ℂ) K
  let J := subleadingElasticFibreSeries Kt
  have hKt : Kt.bound ≤ K.bound := by
    change ‖(s : ℂ)‖ * K.bound ≤ K.bound
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left K.bound_nonneg hs
  have hVolume : 0 ≤ phaseTwo.real univ := ENNReal.toReal_nonneg
  have hJ : J.bound ≤ (subleadingElasticFibreSeries K).bound := by
    change Kt.bound * Real.exp (phaseTwo.real univ * Kt.bound) ≤
      K.bound * Real.exp (phaseTwo.real univ * K.bound)
    exact mul_le_mul hKt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hKt hVolume))
      (Real.exp_nonneg _) K.bound_nonneg
  have hCol (a : Angle) : (∫ b, ‖J.value b a‖ ∂phaseTwo) ≤
      phaseTwo.real univ * (subleadingElasticFibreSeries K).bound := by
    have hm := (J.measurable.comp
      (measurable_id.prodMk measurable_const : Measurable (fun b : Angle => (b,a)))).norm
    have hInt : Integrable (fun b => ‖J.value b a‖) phaseTwo :=
      Integrable.of_bound hm.aestronglyMeasurable J.bound
        (Eventually.of_forall fun b => by rw [norm_norm]; exact J.entry_le b a)
    calc
      _ ≤ ∫ _ : Angle, J.bound ∂phaseTwo :=
        integral_mono hInt (integrable_const _) (fun b => J.entry_le b a)
      _ ≤ _ := by
        rw [integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hJ hVolume
  have hScale : Complex.I • Kt.operator phaseTwo = s • (Complex.I • K.operator phaseTwo) := by
    dsimp only [Kt]
    rw [BoundedFibreKernel.operator_scale]
    calc
      _ = (s : ℂ) • (Complex.I • K.operator phaseTwo) := smul_comm _ _ _
      _ = _ := IsScalarTower.algebraMap_smul ℂ s _
  rw [← hScale, subleadingElasticFibreSeries_exp, smul_apply]
  have hAE : (fun b => ‖(Complex.I • J.operator phaseTwo u : Lp ℂ 2 phaseTwo) b‖) =ᵐ[phaseTwo]
      (fun b => ‖J.operator phaseTwo u b‖) := by
    filter_upwards [Lp.coeFn_smul Complex.I (J.operator phaseTwo u)] with b hb
    rw [hb, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  rw [integral_congr_ae hAE]
  exact elasticFibre_operator_integral_norm_le J hCol u

/-- Both elastic endpoints, for either time orientation, have a common
vanishing L¹ displacement bound at small positive physical mass. -/
theorem exists_subleadingEndPrice (c : Constants) (A : CollisionData) :
    ∃ D : ℝ → ℝ, (∀ ξ > 0, 0 ≤ D ξ) ∧ Tendsto D (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ξ : ℝ) (hξ : 0 < ξ) (s : ℝ), |s| ≤ 1 → ∀ u : Lp ℂ 2 phaseTwo,
        let B := (subleadingElasticFibre c A hξ).operator phaseTwo
        let y := exp (s • (Complex.I • B)) u
        (∫ a, ‖(y-u : Lp ℂ 2 phaseTwo) a‖ ∂phaseTwo) ≤
            D ξ * (∫ a, ‖u a‖ ∂phaseTwo) ∧
          (∫ a, ‖y a‖ ∂phaseTwo) ≤ (1+D ξ) * (∫ a, ‖u a‖ ∂phaseTwo) := by
  classical
  obtain ⟨C,hC,hSmallRows⟩ := subleadingElasticRow_small_bounds c A
  let L (ξ : ℝ) := C * (ξ * (1 + |Real.log ξ|)^6)
  let small (ξ : ℝ) := L ξ ≤ 1/2 ∧
    ∀ a, (∫ b, ‖subleadingElasticRow c A ξ b a‖ ∂phaseTwo) ≤ L ξ
  let fallback (ξ : ℝ) := if hξ : 0 < ξ then
    phaseTwo.real univ * (subleadingElasticFibreSeries (subleadingElasticFibre c A hξ)).bound else 0
  let D (ξ : ℝ) := if small ξ then 2*L ξ else fallback ξ
  have hL : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    simpa only [L, mul_zero] using (subleading_log_price 6).const_mul C
  have hNear : ∀ᶠ ξ in 𝓝[>] 0, small ξ := by
    have hLlt : ∀ᶠ ξ in 𝓝[>] 0, L ξ < 1/2 :=
      hL.eventually_lt_const (by norm_num)
    have hLle : ∀ᶠ ξ in 𝓝[>] 0, L ξ ≤ 1/2 :=
      hLlt.mono fun _ h => h.le
    refine hLle.and ?_
    apply subleading_of_pow_eight
    filter_upwards [eventually_mem_nhdsWithin, hSmallRows] with t ht hRow
    have ht₀ : 0 < t := ht
    have hlog : 1 + |Real.log t| ≤ 1 + |Real.log (t^8)| := by
      rw [Real.log_pow, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ ((8 : ℕ) : ℝ))]
      exact add_le_add le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    intro a
    refine (hRow.2.1 a).trans ?_
    unfold L
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hlog 6) (mul_nonneg hC (pow_nonneg ht₀.le _))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h := hL.const_mul 2
    rw [mul_zero] at h
    exact h.congr' (hNear.mono fun ξ hξ => (ite_eq_left hξ).symm)
  refine ⟨D, ?_, hD, ?_⟩
  · intro ξ hξ
    unfold D
    split_ifs
    · unfold L
      positivity
    · unfold fallback
      rw [dite_eq_left hξ]
      exact mul_nonneg ENNReal.toReal_nonneg (subleadingElasticFibreSeries _).bound_nonneg
  · intro ξ hξ s hs u B y
    have hNorm : (∫ a, ‖(y-u : Lp ℂ 2 phaseTwo) a‖ ∂phaseTwo) ≤
        D ξ * (∫ a, ‖u a‖ ∂phaseTwo) := by
      have he : (exp (s • (Complex.I • B)) - 1) u = y-u := by
        rw [sub_apply, one_apply_eq_self]
      rw [← he]
      by_cases h : small ξ
      · have hL₀ : 0 ≤ L ξ := by unfold L; positivity
        rw [show D ξ = 2*L ξ from ite_eq_left h]
        exact subleadingElasticFibre_exp_integral_norm_le _ hL₀ h.1 hs h.2 u
      · rw [show D ξ = fallback ξ from ite_eq_right h, show fallback ξ = _ from dite_eq_left hξ]
        exact elasticEnd_exp_integral_norm_le _ hs u
    refine ⟨hNorm, ?_⟩
    have hy : Integrable y phaseTwo := (Lp.memLp y).integrable (by norm_num)
    have hu : Integrable u phaseTwo := (Lp.memLp u).integrable (by norm_num)
    have hdiff : Integrable (y-u : Lp ℂ 2 phaseTwo) phaseTwo :=
      (Lp.memLp _).integrable (by norm_num)
    calc
      _ ≤ ∫ a, ‖(y-u : Lp ℂ 2 phaseTwo) a‖ + ‖u a‖ ∂phaseTwo := by
        refine integral_mono_ae hy.norm (hdiff.norm.add hu.norm) ?_
        filter_upwards [Lp.coeFn_sub y u] with a ha
        rw [ha, Pi.sub_apply]
        exact (norm_add_le (y a-u a) (u a)).trans_eq' (by rw [sub_add_cancel])
      _ ≤ _ := by
        rw [integral_add hdiff.norm hu.norm]
        exact (add_le_add hNorm le_rfl).trans_eq (by ring)

end QG.Scalar.Scattering
