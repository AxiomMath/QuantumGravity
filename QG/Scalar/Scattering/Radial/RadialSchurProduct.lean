import QG.Scalar.Scattering.Radial.RadialEnergyKernel
import QG.Scalar.Scattering.Collision.Angular.AngularSchur

/-! A measurable Schur kernel may depend on the spectator without mixing fibres. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

/-- A product radial kernel with uniform two-sided Schur and entry bounds. -/
structure RadialSchurKernel (X : Type*) [MeasurableSpace X] where
  value : X → ℝ → ℝ → ℂ
  measurable : Measurable (fun z : (X × ℝ) × ℝ => value z.1.1 z.1.2 z.2)
  entryBound : ℝ
  entryBound_nonneg : 0 ≤ entryBound
  entry_le : ∀ s x y, ‖value s x y‖ ≤ entryBound
  schurBound : ℝ
  schurBound_nonneg : 0 ≤ schurBound
  row_le : ∀ s x, (∫⁻ y, ENNReal.ofReal ‖value s x y‖) ≤ ENNReal.ofReal schurBound
  col_le : ∀ s y, (∫⁻ x, ENNReal.ofReal ‖value s x y‖) ≤ ENNReal.ofReal schurBound

namespace RadialSchurKernel

variable {X : Type*} [MeasurableSpace X] (K : RadialSchurKernel X)
variable {μ : Measure X}

abbrev ProductL2 (μ : Measure X) := Lp ℂ 2 (μ.prod (volume : Measure ℝ))

/-- Integration in the radial variable at an unchanged spectator. -/
def act (f : X × ℝ → ℂ) (z : X × ℝ) : ℂ :=
  ∫ y, K.value z.1 z.2 y * f (z.1,y)

private theorem measurable_row (s : X) (x : ℝ) : Measurable (K.value s x) :=
  K.measurable.comp (measurable_const (a := (s, x)).prodMk measurable_id)

private theorem measurable_rowCol (s : X) : Measurable (fun z : ℝ × ℝ => K.value s z.1 z.2) :=
  K.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem integrable_rowNorm (s : X) (x : ℝ) : Integrable (fun y => ‖K.value s x y‖) := by
  refine ⟨(K.measurable_row s x).norm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [Real.enorm_eq_ofReal (norm_nonneg _)] using (K.row_le s x).trans_lt ENNReal.ofReal_lt_top

private theorem row_memLp (s : X) (x : ℝ) : MemLp (K.value s x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (K.measurable_row s x).aestronglyMeasurable).2 ?_
  refine ((K.integrable_rowNorm s x).const_mul K.entryBound).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((K.measurable_row s x).norm.pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (K.entry_le s x y) (norm_nonneg _)

theorem integrable_row_mul (s : X) (x : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    Integrable (fun y => K.value s x y * g y) := (K.row_memLp s x).integrable_mul hg

private theorem row_sq_le (s : X) (x : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    ‖∫ y, K.value s x y * g y‖ ^ 2 ≤
      K.schurBound * (∫ y, ‖K.value s x y‖ * ‖g y‖ ^ 2) := by
  let w (y : ℝ) := ‖K.value s x y‖
  let U (y : ℝ) := Real.sqrt (w y)
  let V (y : ℝ) := U y * ‖g y‖
  have hw : Measurable w := (K.measurable_row s x).norm
  have hU (y : ℝ) : U y ^ 2 = w y := Real.sq_sqrt (norm_nonneg _)
  have hV (y : ℝ) : V y ^ 2 = w y * ‖g y‖ ^ 2 := by
    change (U y * ‖g y‖) ^ 2 = _
    rw [mul_pow, hU]
  have hU2 : MemLp U 2 volume := by
    apply (memLp_two_iff_integrable_sq hw.sqrt.aestronglyMeasurable).2
    change Integrable (fun y => U y ^ 2) volume
    simp_rw [hU]
    exact K.integrable_rowNorm s x
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hG : Integrable (fun y => w y * ‖g y‖ ^ 2) := by
    refine (hg2.const_mul K.entryBound).mono' (hw.aestronglyMeasurable.mul hg2.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (K.entry_le s x y) (sq_nonneg _)
  have hV2 : MemLp V 2 volume := by
    apply (memLp_two_iff_integrable_sq (hw.sqrt.aestronglyMeasurable.mul hg.aestronglyMeasurable.norm)).2
    change Integrable (fun y => V y ^ 2) volume
    simp_rw [hV]
    exact hG
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := U) (g := V) (ae_of_all _ fun y => Real.sqrt_nonneg _)
    (ae_of_all _ fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa using hU2) (by simpa using hV2)
  have hUV (y : ℝ) : U y * V y = w y * ‖g y‖ := by
    change U y * (U y * ‖g y‖) = _
    rw [← mul_assoc, ← pow_two, hU]
  simp_rw [hUV, Real.rpow_two, hU, hV, ← Real.sqrt_eq_rpow] at hcs
  have hnorm : ‖∫ y, K.value s x y * g y‖ ≤ ∫ y, w y * ‖g y‖ := by
    simpa only [norm_mul, w] using norm_integral_le_integral_norm (fun y => K.value s x y * g y)
  have hR : (∫ y, w y) ≤ K.schurBound := by
    apply (ENNReal.ofReal_le_ofReal_iff K.schurBound_nonneg).1
    rw [ofReal_integral_eq_lintegral_ofReal (K.integrable_rowNorm s x) (ae_of_all _ fun _ => norm_nonneg _)]
    exact K.row_le s x
  refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => norm_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hR (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))

private theorem slice_sq_le (s : X) {g : ℝ → ℂ} (hm : Measurable g) (hg : MemLp g 2 volume) :
    (∫⁻ x, ENNReal.ofReal (‖∫ y, K.value s x y * g y‖ ^ 2)) ≤
      ENNReal.ofReal (K.schurBound ^ 2) * (∫⁻ y, ENNReal.ofReal (‖g y‖ ^ 2)) := by
  let A (x y : ℝ) := ENNReal.ofReal ‖K.value s x y‖ * ENNReal.ofReal (‖g y‖ ^ 2)
  have hA : Measurable (fun z : ℝ × ℝ => A z.1 z.2) :=
    (K.measurable_rowCol s).norm.ennreal_ofReal.mul ((hm.comp measurable_snd).norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal K.schurBound * (∫⁻ y, A x y) := by
      apply lintegral_mono
      intro x
      refine (ENNReal.ofReal_le_ofReal (K.row_sq_le s x hg)).trans_eq ?_
      rw [ENNReal.ofReal_mul K.schurBound_nonneg]
      congr 1
      have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
      have hI : Integrable (fun y => ‖K.value s x y‖ * ‖g y‖ ^ 2) := by
        refine (hg2.const_mul K.entryBound).mono'
          ((K.measurable_row s x).norm.aestronglyMeasurable.mul hg2.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (K.entry_le s x y) (sq_nonneg _)
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact lintegral_congr fun y => ENNReal.ofReal_mul (norm_nonneg _)
    _ = ENNReal.ofReal K.schurBound * (∫⁻ y, ∫⁻ x, A x y) := by
      rw [lintegral_const_mul _ hA.lintegral_prod_right', lintegral_lintegral_swap hA.aemeasurable]
    _ ≤ _ := by
      rw [pow_two, ENNReal.ofReal_mul K.schurBound_nonneg, mul_assoc, ← lintegral_const_mul _
        ((hm.norm.pow_const 2).ennreal_ofReal)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine lintegral_mono fun y => ?_
      unfold A
      have hmCol : Measurable (fun x => ENNReal.ofReal ‖K.value s x y‖) :=
        ((K.measurable_rowCol s).comp (measurable_id.prodMk (measurable_const (a := y)))).norm.ennreal_ofReal
      rw [lintegral_mul_const _ hmCol]
      exact mul_le_mul_of_nonneg_right (K.col_le s y) (by positivity)

private theorem measurable_act {f : X × ℝ → ℂ} (hf : Measurable f) : Measurable (K.act f) := by
  have hm : Measurable (fun z : (X × ℝ) × ℝ => K.value z.1.1 z.1.2 z.2 * f (z.1.1,z.2)) :=
    K.measurable.mul (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private theorem lintegral_prod_le_of_slices {F A : X × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hA : Measurable A) {R : ℝ≥0∞}
    (h : ∀ᵐ s ∂μ, (∫⁻ x : ℝ, A (s,x)) ≤ R * (∫⁻ y : ℝ, F (s,y))) :
    (∫⁻ z, A z ∂μ.prod (volume : Measure ℝ)) ≤ R * (∫⁻ z, F z ∂μ.prod (volume : Measure ℝ)) := by
  rw [lintegral_prod A hA.aemeasurable, lintegral_prod F hF.aemeasurable,
    ← lintegral_const_mul R hF.lintegral_prod_right']
  exact lintegral_mono_ae h

private theorem product_sq_le (f : ProductL2 μ) :
    (∫⁻ z, ENNReal.ofReal (‖K.act f z‖ ^ 2) ∂μ.prod (volume : Measure ℝ)) ≤
      ENNReal.ofReal (K.schurBound ^ 2) * (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ.prod (volume : Measure ℝ)) := by
  have hf : Measurable (f : X × ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hs : ∀ᵐ s ∂μ, MemLp (fun y : ℝ => f (s,y)) 2 volume := ae_memLp_radialSection (Lp.memLp f)
  have hF : Measurable (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) := (hf.norm.pow_const 2).ennreal_ofReal
  have hA : Measurable (fun z => ENNReal.ofReal (‖K.act f z‖ ^ 2)) :=
    ((K.measurable_act hf).norm.pow_const 2).ennreal_ofReal
  have hslice : ∀ᵐ s ∂μ, (∫⁻ x : ℝ, ENNReal.ofReal (‖K.act f (s,x)‖ ^ 2)) ≤
      ENNReal.ofReal (K.schurBound ^ 2) * (∫⁻ y : ℝ, ENNReal.ofReal (‖f (s,y)‖ ^ 2)) := by
    refine hs.mono fun s hm => ?_
    have hfs : Measurable (fun y : ℝ => f (s,y)) := hf.comp (measurable_const (a := s).prodMk measurable_id)
    change (∫⁻ x, ENNReal.ofReal (‖∫ y, K.value s x y * f (s,y)‖ ^ 2)) ≤ _
    exact K.slice_sq_le s hfs hm
  exact lintegral_prod_le_of_slices hF hA hslice

private theorem ofReal_sq_eLpNorm {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℂ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ (2 : ℕ) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.ofReal_pow (norm_nonneg _)]

private theorem act_memLp (f : ProductL2 μ) : MemLp (K.act f) 2 (μ.prod (volume : Measure ℝ)) := by
  have hmeas : AEStronglyMeasurable (K.act f) (μ.prod (volume : Measure ℝ)) :=
    (K.measurable_act (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  rw [memLp_iff]
  have h := K.product_sq_le f
  rw [← ofReal_sq_eLpNorm hmeas, ← ofReal_sq_eLpNorm (Lp.aestronglyMeasurable f)] at h
  have hfin : eLpNorm f 2 (μ.prod (volume : Measure ℝ)) ^ (2 : ℕ) ≠ ⊤ := by
    rw [pow_two]
    exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top f)
  have htop := h.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin).lt_top
  by_contra! hfail
  simp [top_unique hfail] at htop

private theorem act_congr {f g : X × ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[μ.prod (volume : Measure ℝ)] g) :
    K.act f =ᵐ[μ.prod (volume : Measure ℝ)] K.act g := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (K.measurable_act hf) (K.measurable_act hg))).2
  filter_upwards [ae_ae_eq_curry_of_prod he] with s hs
  exact ae_of_all _ fun x => integral_congr_ae (hs.mono fun y hy => congrArg (K.value s x y * ·) hy)

private def linearAction : ProductL2 μ →ₗ[ℂ] ProductL2 μ where
  toFun f := (K.act_memLp f).toLp _
  map_add' f g := by
    let F := (K.act_memLp f).toLp _
    let G := (K.act_memLp g).toLp _
    have he := K.act_congr (Lp.stronglyMeasurable (f+g)).measurable
      ((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable) (Lp.coeFn_add f g)
    apply Lp.ext
    filter_upwards [(K.act_memLp (f+g)).coeFn_toLp, (K.act_memLp f).coeFn_toLp,
      (K.act_memLp g).coeFn_toLp, Lp.coeFn_add F G, he,
      quasiMeasurePreserving_fst.ae (ae_memLp_radialSection (Lp.memLp f)),
      quasiMeasurePreserving_fst.ae (ae_memLp_radialSection (Lp.memLp g))] with z h₀ h₁ h₂ h₃ h₄ hf hg
    rw [h₀, h₃, h₄, Pi.add_apply, h₁, h₂]
    simp only [act, Pi.add_apply, mul_add]
    exact integral_add (K.integrable_row_mul z.1 z.2 hf) (K.integrable_row_mul z.1 z.2 hg)
  map_smul' a f := by
    let F := (K.act_memLp f).toLp _
    have he := K.act_congr (Lp.stronglyMeasurable (a • f)).measurable
      (measurable_const.smul (Lp.stronglyMeasurable f).measurable) (Lp.coeFn_smul a f)
    apply Lp.ext
    filter_upwards [(K.act_memLp (a • f)).coeFn_toLp, (K.act_memLp f).coeFn_toLp,
      Lp.coeFn_smul a F, he] with z h₀ h₁ h₂ h₃
    simp only [RingHom.id_apply]
    rw [h₀, h₂, Pi.smul_apply, h₁, h₃]
    change (∫ y, K.value z.1 z.2 y * (a * f (z.1,y))) = a * ∫ y, K.value z.1 z.2 y * f (z.1,y)
    simp_rw [mul_left_comm (K.value z.1 z.2 _) a]
    exact integral_const_mul _ _

private theorem norm_linearAction_le (f : ProductL2 μ) : ‖K.linearAction f‖ ≤ K.schurBound * ‖f‖ := by
  have ho := (K.act_memLp f).aestronglyMeasurable
  have h := K.product_sq_le f
  rw [← ofReal_sq_eLpNorm ho, ← ofReal_sq_eLpNorm (Lp.aestronglyMeasurable f)] at h
  have ht : ENNReal.ofReal (K.schurBound ^ 2) * eLpNorm f 2 (μ.prod (volume : Measure ℝ)) ^ (2 : ℕ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [pow_two]
      exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top f))
  have hb := ENNReal.toReal_mono ht h
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg K.schurBound)] at hb
  change ‖(K.act_memLp f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg K.schurBound_nonneg ENNReal.toReal_nonneg)
  simpa only [mul_pow] using hb

/-- The bounded complex-linear operator of the measurable spectator-dependent kernel. -/
def operator (μ : Measure X) : ProductL2 μ →L[ℂ] ProductL2 μ :=
  K.linearAction.mkContinuous K.schurBound K.norm_linearAction_le

theorem norm_operator_le (μ : Measure X) : ‖K.operator μ‖ ≤ K.schurBound :=
  K.linearAction.mkContinuous_norm_le K.schurBound_nonneg K.norm_linearAction_le

theorem operator_ae (f : ProductL2 μ) : K.operator μ f =ᵐ[μ.prod (volume : Measure ℝ)] K.act f :=
  (K.act_memLp f).coeFn_toLp

end RadialSchurKernel

end QG.Scalar.Scattering
