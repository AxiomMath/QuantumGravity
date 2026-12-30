import QG.Scalar.Scattering.Collision.Angular.AngularOperator
import QG.Scalar.Scattering.Collision.Angular.MixedDeflectionVariable

/-! Right action of an incident angular kernel on vector-valued exit columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
namespace BoundedFibreKernel

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (μ : Measure X)

/-- The new entry at incident point x integrates the original column at y
against the incident kernel with outgoing point y and incident point x. -/
def actColumn (K : BoundedFibreKernel X) (f : X → H) (x : X) : H :=
  ∫ y, K.value y x • f y ∂μ

private theorem integrable_column (K : BoundedFibreKernel X) {f : X → H}
    (hf : Integrable f μ) (x : X) : Integrable (fun y => K.value y x • f y) μ := by
  have hk := K.measurable.comp
    (measurable_id.prodMk measurable_const : Measurable fun y => (y,x))
  refine (hf.norm.const_mul K.bound).mono' (hk.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (K.entry_le y x) (norm_nonneg _)

private theorem actColumn_congr_ae (K : BoundedFibreKernel X) {f g : X → H} (hfg : f =ᵐ[μ] g) :
    K.actColumn μ f = K.actColumn μ g := by
  funext x
  apply integral_congr_ae
  filter_upwards [hfg] with y h
  rw [h]

private theorem norm_actColumn_le (K : BoundedFibreKernel X) {f : X → H}
    (hf : Integrable f μ) (x : X) : ‖K.actColumn μ f x‖ ≤ K.bound * ∫ y, ‖f y‖ ∂μ := by
  refine (norm_integral_le_of_norm_le (hf.norm.const_mul K.bound) ?_).trans_eq (integral_const_mul _ _)
  exact ae_of_all _ fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (K.entry_le y x) (norm_nonneg _)

variable [IsFiniteMeasure μ]

private theorem actColumn_memLp (K : BoundedFibreKernel X) (f : Lp H 2 μ) :
    MemLp (K.actColumn μ f) 2 μ := by
  have hK := (K.measurable.comp measurable_swap).aestronglyMeasurable (μ := μ.prod μ)
  have hf := (Lp.aestronglyMeasurable f).comp_snd (μ := μ)
  exact (memLp_const (K.bound * ∫ y, ‖f y‖ ∂μ)).mono'
    (hK.smul hf).integral_prod_right'
    (ae_of_all _ fun x => K.norm_actColumn_le μ ((Lp.memLp f).integrable (by norm_num)) x)

private def linearColumnAction (K : BoundedFibreKernel X) : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ where
  toFun f := (K.actColumn_memLp μ f).toLp (K.actColumn μ f)
  map_add' f g := by
    apply Lp.ext
    have hfg := K.actColumn_congr_ae μ (Lp.coeFn_add f g)
    filter_upwards [(K.actColumn_memLp μ (f+g)).coeFn_toLp, Lp.coeFn_add
      ((K.actColumn_memLp μ f).toLp (K.actColumn μ f))
      ((K.actColumn_memLp μ g).toLp (K.actColumn μ g)),
      (K.actColumn_memLp μ f).coeFn_toLp, (K.actColumn_memLp μ g).coeFn_toLp] with x h₀ h₁ h₂ h₃
    rw [h₀, h₁, Pi.add_apply, h₂, h₃, hfg]
    change (∫ y, K.value y x • (f y + g y) ∂μ) = _
    simp_rw [smul_add]
    exact integral_add (K.integrable_column μ ((Lp.memLp f).integrable (by norm_num)) x)
      (K.integrable_column μ ((Lp.memLp g).integrable (by norm_num)) x)
  map_smul' a f := by
    apply Lp.ext
    have haf := K.actColumn_congr_ae μ (Lp.coeFn_smul a f)
    filter_upwards [(K.actColumn_memLp μ (a • f)).coeFn_toLp, Lp.coeFn_smul a
      ((K.actColumn_memLp μ f).toLp (K.actColumn μ f)),
      (K.actColumn_memLp μ f).coeFn_toLp] with x h₀ h₁ h₂
    simp only [RingHom.id_apply]
    rw [h₀, h₁, Pi.smul_apply, h₂, haf]
    change (∫ y, K.value y x • (a • f y) ∂μ) = a • ∫ y, K.value y x • f y ∂μ
    simp_rw [smul_comm (K.value _ x) a]
    exact integral_smul a _

omit [InnerProductSpace ℂ H] in
private theorem integral_norm_column_le (f : Lp H 2 μ) :
    (∫ y, ‖f y‖ ∂μ) ≤ ‖f‖ * μ.real univ ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  have ht : eLpNorm f 2 μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    refine ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) ?_
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ (by finiteness)).ne
    norm_num
  have h' := ENNReal.toReal_mono ht h
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)]
  rw [← toReal_eLpNorm, Lp.norm_def, Measure.real]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_one, one_div, inv_one,
    ENNReal.toReal_ofNat, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using h'

private theorem norm_linearColumnAction_le (K : BoundedFibreKernel X) (f : Lp H 2 μ) :
    ‖K.linearColumnAction μ f‖ ≤ (K.bound * μ.real univ) * ‖f‖ := by
  let C := K.bound * ∫ y, ‖f y‖ ∂μ
  have hC : 0 ≤ C := mul_nonneg K.bound_nonneg (integral_nonneg fun _ => norm_nonneg _)
  have hi := integral_norm_column_le μ f
  change ‖(K.actColumn_memLp μ f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (fun _ : X => C) 2 μ :=
      lpNorm_mono_real (memLp_const C) (K.norm_actColumn_le μ ((Lp.memLp f).integrable (by norm_num)))
    _ = C * μ.real univ ^ (1 / 2 : ℝ) := by
      rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hC]
      norm_num
    _ ≤ (K.bound * (‖f‖ * μ.real univ ^ (1 / 2 : ℝ))) * μ.real univ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi K.bound_nonneg) (by positivity)
    _ = _ := by
      rw [← Real.sqrt_eq_rpow]
      have hm : 0 ≤ μ.real (univ : Set X) := ENNReal.toReal_nonneg
      nlinarith only [Real.sq_sqrt hm, congrArg (fun a => K.bound * ‖f‖ * a) (Real.sq_sqrt hm)]

/-- The bounded angular operator acting on the incident variable of an exit
column, leaving the vector-valued outgoing variable intact. -/
def columnOperator (K : BoundedFibreKernel X) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  (K.linearColumnAction μ).mkContinuous (K.bound * μ.real univ) (K.norm_linearColumnAction_le μ)

theorem columnOperator_ae_eq (K : BoundedFibreKernel X) (f : Lp H 2 μ) :
    K.columnOperator μ f =ᵐ[μ] K.actColumn μ f := (K.actColumn_memLp μ f).coeFn_toLp

theorem norm_columnOperator_le (K : BoundedFibreKernel X) :
    ‖K.columnOperator (H := H) μ‖ ≤ K.bound * μ.real univ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K.bound_nonneg ENNReal.toReal_nonneg)
    (K.norm_linearColumnAction_le μ)

open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionVariable

set_option maxHeartbeats 600000 in
/-- A difference in the scalar Hilbert–Schmidt kernel controls the
operator-norm difference on vector-valued exit columns. -/
theorem norm_columnOperator_sub_le (K J : BoundedFibreKernel X) :
    ‖K.columnOperator (H := H) μ - J.columnOperator μ‖ ≤
      Real.sqrt (∫ z : X × X, ‖K.value z.2 z.1 - J.value z.2 z.1‖ ^ 2 ∂μ.prod μ) := by
  let d (x y : X) := K.value y x - J.value y x
  let r (x : X) := ∫ y, ‖d x y‖ ^ 2 ∂μ
  have hd : Measurable (Function.uncurry d) :=
    (K.measurable.comp measurable_swap).sub (J.measurable.comp measurable_swap)
  have hBd (x y : X) : ‖d x y‖ ≤ K.bound + J.bound :=
    (norm_sub_le _ _).trans (add_le_add (K.entry_le y x) (J.entry_le y x))
  have hr : Integrable (fun z : X × X => ‖d z.1 z.2‖ ^ 2) (μ.prod μ) :=
    (integrable_const ((K.bound + J.bound)^2)).mono' (hd.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBd z.1 z.2) 2)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  let L := K.columnOperator μ f - J.columnOperator μ f
  have hf : MemLp (fun y => ‖f y‖) 2 μ := (Lp.memLp f).norm
  have hact (x : X) :
      ‖K.actColumn μ f x - J.actColumn μ f x‖ ^ 2 ≤ r x * ‖f‖ ^ 2 := by
    have hm : MemLp (fun y => ‖d x y‖) 2 μ :=
      (memLp_const (K.bound + J.bound)).mono'
        ((hd.comp (measurable_const.prodMk measurable_id : Measurable fun y => (x,y))).norm.aestronglyMeasurable)
        (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hBd x y)
    have hProd := hm.integrable_mul hf
    have hC := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (Real.holderConjugate_iff.mpr (by norm_num)) (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ => norm_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using hm) (by simpa only [ENNReal.ofReal_ofNat] using hf)
    unfold actColumn
    rw [← integral_sub (K.integrable_column μ ((Lp.memLp f).integrable (by norm_num)) x)
      (J.integrable_column μ ((Lp.memLp f).integrable (by norm_num)) x)]
    simp_rw [← sub_smul]
    have h₀ := norm_integral_le_of_norm_le hProd (ae_of_all _ fun y => norm_smul (d x y) (f y) |>.le)
    have h₁ : ‖∫ y, d x y • f y ∂μ‖ ≤ Real.sqrt (r x) * ‖f‖ := by
      simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hC
      rw [← norm_sq_L2_eq_integral f, Real.sqrt_sq (norm_nonneg _)] at hC
      exact h₀.trans hC
    calc
      _ ≤ (Real.sqrt (r x) * ‖f‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  change ‖L‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_L2_eq_integral L, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hLp : ∀ᵐ x ∂μ, ‖L x‖ ^ 2 ≤ r x * ‖f‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (K.columnOperator μ f) (J.columnOperator μ f),
      K.columnOperator_ae_eq μ f, J.columnOperator_ae_eq μ f] with x hx hK hJ
    change (L : X → H) x = _ at hx
    rw [hx, Pi.sub_apply, hK, hJ]
    exact hact x
  calc
    _ ≤ ∫ x, r x * ‖f‖ ^ 2 ∂μ :=
      integral_mono_ae ((Lp.memLp L).integrable_norm_pow (by decide : 2 ≠ 0))
        (hr.integral_prod_left.mul_const _) hLp
    _ = _ := by rw [integral_mul_const, integral_integral hr]

open scoped Topology in
/-- A locally uniform bound and almost-everywhere convergence of bounded
angular kernels give operator-norm convergence on Hilbert-valued columns. -/
theorem tendsto_columnOperator {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (K : I → BoundedFibreKernel X) (J : BoundedFibreKernel X) {C : ℝ}
    (hB : ∀ᶠ i in l, ∀ x y, ‖(K i).value y x‖ ≤ C)
    (hK : ∀ᵐ z : X × X ∂μ.prod μ,
      Tendsto (fun i => (K i).value z.2 z.1) l (𝓝 (J.value z.2 z.1))) :
    Tendsto (fun i => (K i).columnOperator (H := H) μ) l (𝓝 (J.columnOperator μ)) := by
  have hInner : Tendsto (fun i => ∫ z : X × X, ‖(K i).value z.2 z.1 - J.value z.2 z.1‖^2 ∂μ.prod μ)
      l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := l) (μ := μ.prod μ)
      (F := fun i (z : X × X) => ‖(K i).value z.2 z.1 - J.value z.2 z.1‖^2)
      (f := fun _ => (0 : ℝ)) (fun _ => (C + J.bound)^2)
    rw [integral_zero] at h
    refine h (Eventually.of_forall fun i => ?_) (hB.mono fun i hi => ae_of_all _ fun z => ?_)
      (integrable_const _) (hK.mono fun z hz => ?_)
    · exact ((((K i).measurable.comp measurable_swap).sub
        (J.measurable.comp measurable_swap)).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hi _ _) (J.entry_le _ _))) _
    · simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (hz.sub (tendsto_const_nhds (x := J.value z.2 z.1))).norm.pow 2
  refine (tendsto_iff_norm_sub_tendsto_zero (α := I)
    (f := fun i => (K i).columnOperator (H := H) μ) (a := l) (b := J.columnOperator μ)).mpr ?_
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hInner
  rw [Real.sqrt_zero] at hS
  exact squeeze_zero
    (fun i => norm_nonneg ((K i).columnOperator (H := H) μ - J.columnOperator μ))
    (fun i => norm_columnOperator_sub_le (H := H) μ (K i) J) hS

end BoundedFibreKernel
end QG.Scalar.Scattering
