import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Energy-centre averaging of the positive spin and momentum filtered law. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Binding.PressureFillingEnergyCentre

private theorem integrable_affine {f : ℝ → ℝ} (hf : Integrable f) {A : ℝ} (hA : 0 < A) (x : ℝ) :
    Integrable (fun e => f (A * (x - e))) :=
  (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
    (hf.comp_mul_left' hA.ne')

private theorem integral_affine (f : ℝ → ℝ) {A : ℝ} (hA : 0 < A) (x : ℝ) :
    (∫ e : ℝ, f (A * (x - e))) = (∫ t : ℝ, f t) / A := by
  rw [integral_sub_left_eq_self (fun e => f (A * e)) volume x, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hA), smul_eq_mul, div_eq_inv_mul]

private theorem core_integral_le (f : ℝ → ℝ) (hf : Integrable f) (h₀ : ∀ t, 0 ≤ f t)
    {A b lo hi x : ℝ} (hA : 0 < A) (hb : 0 < b) (hx : x ∈ Icc lo hi) :
    (∫ t in Icc (-b) b, f t) / A ≤ ∫ e in Icc (lo - b / A) (hi + b / A), f (A * (x - e)) := by
  have hw : 0 < b / A := div_pos hb hA
  have hinner : x - b / A ≤ x + b / A := by linarith
  have hsub : Icc (x - b / A) (x + b / A) ⊆ Icc (lo - b / A) (hi + b / A) :=
    Icc_subset_Icc (sub_le_sub_right hx.1 _) (by linarith [hx.2])
  calc
    _ = ∫ e in Icc (x - b / A) (x + b / A), f (A * (x - e)) := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hinner, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_comp_sub_mul f hA.ne']
      have he : A * (b / A) = b := by field_simp
      rw [mul_add, mul_sub, he, sub_add_cancel_left, sub_sub_cancel, smul_eq_mul, div_eq_inv_mul]
    _ ≤ _ :=
      setIntegral_mono_set (integrable_affine hf hA x).integrableOn
        (ae_of_all _ fun _ => h₀ _) (Eventually.of_forall hsub)

private def kernel (A : ℝ) (w : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  w p.1 * f (A * (p.1.1 - p.2))

private theorem kernel_integrable {μ : Measure (ℝ × ℝ)} {A : ℝ} (hA : 0 < A)
    {w : ℝ × ℝ → ℝ} (hwm : Measurable w) (hw : Integrable w μ)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (kernel A w f) (μ.prod volume) := by
  have hm : Measurable (kernel A w f) := by
    unfold kernel
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun y => (integrable_affine hf hA y.1).const_mul (w y)), ?_⟩
  simp_rw [kernel, norm_mul, integral_const_mul, integral_affine (fun t => ‖f t‖) hA]
  exact hw.norm.mul_const _

private theorem kernel_average_le {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {A : ℝ} (hA : 0 < A) {J : Set ℝ} {w : ℝ × ℝ → ℝ} (hw : Integrable w μ)
    (hw₀ : ∀ᵐ y ∂μ, 0 ≤ w y) {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ t, 0 ≤ f t)
    (hk : Integrable (kernel A w f) (μ.prod (volume.restrict J))) :
    (∫ e in J, ∫ y, kernel A w f (y, e) ∂μ) ≤ (∫ y, w y ∂μ) * ((∫ t, f t) / A) := by
  rw [← integral_integral_swap (f := fun y e => kernel A w f (y, e)) hk, ← integral_mul_const]
  refine integral_mono_ae hk.integral_prod_left (hw.mul_const _) ?_
  filter_upwards [hw₀] with y hy
  rw [show (fun e => kernel A w f (y, e)) = (fun e => w y * f (A * (y.1 - e))) from rfl,
    integral_const_mul, ← integral_affine f hA y.1]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (integrable_affine hf hA y.1) (ae_of_all _ fun _ => hf₀ _)) hy

/-- The energy filter multiplies the compressed form by the squared Fourier
weight. A sample is a pair of energy and squared momentum. -/
def energyCentreForm (χ : ℝ → ℝ) (A c₀ e : ℝ) (y : ℝ × ℝ) : ℝ :=
  (1 - c₀ * ((A * (y.1 - e)) ^ 2 + A ^ 2 * y.2)) * χ (A * (y.1 - e))

set_option maxHeartbeats 1000000 in
/-- Averaging over the energy support enlarged by `b/A` at each end
selects a positive trace of the compressed form. The denominator is four
times the length of the enlarged interval in scaled energy units. -/
theorem exists_energy_centre {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ₀ : ∀ t, 0 ≤ χ t)
    (hχ : Integrable χ) (hχ₂ : Integrable (fun t : ℝ => t ^ 2 * χ t))
    {b : ℝ} (hb : 0 < b) (hcore : 0 < ∫ t in Icc (-b) b, χ t)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    {lo hi A M c₀ : ℝ} (hlohi : lo ≤ hi) (hA : 0 < A)
    (hE : ∀ᵐ y ∂μ, y.1 ∈ Icc lo hi) (hP₀ : ∀ᵐ y ∂μ, 0 ≤ y.2)
    (hP : Integrable (fun y : ℝ × ℝ => y.2) μ)
    (hmom : A ^ 2 * (∫ y, y.2 ∂μ) ≤ M * μ.real univ) (hc₀ : 0 ≤ c₀)
    (hpen : c₀ * ((∫ t : ℝ, t ^ 2 * χ t) + M * (∫ t, χ t)) ≤ (∫ t in Icc (-b) b, χ t) / 2) :
    ∃ e ∈ Icc (lo - b / A) (hi + b / A),
      Integrable (energyCentreForm χ A c₀ e) μ ∧
        (∫ t in Icc (-b) b, χ t) * μ.real univ / (4 * (A * (hi - lo) + 2 * b)) <
          ∫ y, energyCentreForm χ A c₀ e y ∂μ := by
  let J := Icc (lo - b / A) (hi + b / A)
  let ν := volume.restrict J
  let C := ∫ t in Icc (-b) b, χ t
  let W := ∫ t, χ t
  let Q := ∫ t : ℝ, t ^ 2 * χ t
  let m := μ.real univ
  let K₀ := kernel A (fun _ => 1) χ
  let K₁ := kernel A (fun _ => 1) (fun t => t ^ 2 * χ t)
  let K₂ := kernel A (fun y => A ^ 2 * y.2) χ
  let D e := ∫ y, K₀ (y, e) ∂μ
  let E e := ∫ y, K₁ (y, e) ∂μ
  let P e := ∫ y, K₂ (y, e) ∂μ
  let F e := D e - c₀ * (E e + P e)
  have hν : μ.prod ν ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hK₀ : Integrable K₀ (μ.prod ν) :=
    (kernel_integrable hA measurable_const (integrable_const 1) hχm hχ).mono_measure hν
  have hQm : Measurable (fun t : ℝ => t ^ 2 * χ t) := by fun_prop
  have hK₁ : Integrable K₁ (μ.prod ν) :=
    (kernel_integrable hA measurable_const (integrable_const 1) hQm hχ₂).mono_measure hν
  have hPm : Measurable (fun y : ℝ × ℝ => A ^ 2 * y.2) := by fun_prop
  have hPi : Integrable (fun y : ℝ × ℝ => A ^ 2 * y.2) μ := hP.const_mul _
  have hK₂ : Integrable K₂ (μ.prod ν) :=
    (kernel_integrable hA hPm hPi hχm hχ).mono_measure hν
  have hD : m * (C / A) ≤ ∫ e, D e ∂ν := by
    calc
      m * (C / A) = ∫ _ : ℝ × ℝ, C / A ∂μ := by rw [integral_const, smul_eq_mul]
      _ ≤ ∫ y, ∫ e, K₀ (y, e) ∂ν ∂μ := by
        refine integral_mono_ae (integrable_const _) hK₀.integral_prod_left ?_
        filter_upwards [hE] with y hy
        simpa only [K₀, kernel, one_mul] using core_integral_le χ hχ hχ₀ hA hb hy
      _ = ∫ e, D e ∂ν := integral_integral_swap (f := fun y e => K₀ (y, e)) hK₀
  have hEavg : (∫ e, E e ∂ν) ≤ m * (Q / A) := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      kernel_average_le hA (integrable_const (1 : ℝ)) (ae_of_all _ fun _ => zero_le_one)
        hχ₂ (fun t => mul_nonneg (sq_nonneg t) (hχ₀ t)) hK₁
  have hW : 0 ≤ W := integral_nonneg hχ₀
  have hPavg : (∫ e, P e ∂ν) ≤ M * m * (W / A) :=
    (kernel_average_le hA hPi (hP₀.mono fun _ h => mul_nonneg (sq_nonneg A) h) hχ hχ₀ hK₂).trans
      (mul_le_mul_of_nonneg_right (by rwa [integral_const_mul]) (div_nonneg hW hA.le))
  have hF : Integrable F ν :=
    hK₀.integral_prod_right.sub ((hK₁.integral_prod_right.add hK₂.integral_prod_right).const_mul c₀)
  have hFavg : m * C / (2 * A) ≤ ∫ e, F e ∂ν := by
    have hcalc : m * C / (2 * A) ≤ m * (C / A) - c₀ * (m * (Q / A) + M * m * (W / A)) := by
      have hpen' := mul_le_mul_of_nonneg_left hpen (div_nonneg hμ.le hA.le)
      convert sub_le_sub_left hpen' (m * (C / A)) using 1 <;> ring
    refine hcalc.trans ?_
    change _ ≤ ∫ e, D e - c₀ * (E e + P e) ∂ν
    have hEP : Integrable (fun e => E e + P e) ν :=
      hK₁.integral_prod_right.add hK₂.integral_prod_right
    rw [integral_sub hK₀.integral_prod_right (hEP.const_mul c₀),
      integral_const_mul, integral_add hK₁.integral_prod_right hK₂.integral_prod_right]
    exact sub_le_sub hD (mul_le_mul_of_nonneg_left (add_le_add hEavg hPavg) hc₀)
  have hread : ∀ᵐ e ∂ν, Integrable (energyCentreForm χ A c₀ e) μ ∧
      (∫ y, energyCentreForm χ A c₀ e y ∂μ) = F e := by
    filter_upwards [hK₀.prod_left_ae, hK₁.prod_left_ae, hK₂.prod_left_ae] with e he₀ he₁ he₂
    have hkernel : energyCentreForm χ A c₀ e =
        fun y => K₀ (y, e) - c₀ * (K₁ (y, e) + K₂ (y, e)) := by
      funext y
      simp only [energyCentreForm, K₀, K₁, K₂, kernel, one_mul]
      ring
    refine ⟨by rw [hkernel]; exact he₀.sub ((he₁.add he₂).const_mul c₀), ?_⟩
    have he₁₂ : Integrable (fun y => K₁ (y, e) + K₂ (y, e)) μ := he₁.add he₂
    rw [hkernel, integral_sub he₀ (he₁₂.const_mul c₀), integral_const_mul, integral_add he₁ he₂]
  have hwidth : 0 < A * (hi - lo) + 2 * b := by positivity
  have hJle : lo - b / A ≤ hi + b / A := by
    have := div_nonneg hb.le hA.le
    linarith
  have hνreal : ν.real univ = (A * (hi - lo) + 2 * b) / A := by
    change (((volume : Measure ℝ).restrict J) univ).toReal = _
    rw [Measure.restrict_apply_univ]
    change volume.real (Icc (lo - b / A) (hi + b / A)) = _
    rw [Real.volume_real_Icc_of_le hJle]
    field_simp
    ring
  let T := C * m / (4 * (A * (hi - lo) + 2 * b))
  by_contra! h
  have hbnd : ∀ᵐ e ∂ν, F e ≤ T := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Icc,
      hread] with e he hr
    rw [← hr.2]
    exact h e he hr.1
  have hupper := integral_mono_ae hF (integrable_const T) hbnd
  rw [integral_const, smul_eq_mul, hνreal] at hupper
  have hsmall : ((A * (hi - lo) + 2 * b) / A) * T = m * C / (4 * A) := by
    dsimp only [T]
    field_simp
  rw [hsmall] at hupper
  have hpos : 0 < m * C / (4 * A) := by
    exact div_pos (mul_pos hμ hcore) (mul_pos (by norm_num) hA)
  linarith [show m * C / (2 * A) = 2 * (m * C / (4 * A)) by ring]

/-- A single positive penalty coefficient works at every scale and for
any finite law satisfying the same bound on its scaled momentum moment. -/
theorem exists_uniform_energy_centre {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ₀ : ∀ t, 0 ≤ χ t)
    (hχ : Integrable χ) (hχ₂ : Integrable (fun t : ℝ => t ^ 2 * χ t))
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hcore : 0 < ∫ t in Icc (-b) b, χ t) :
    ∃ c₀ > 0, ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], 0 < μ.real univ →
      ∀ {lo hi A : ℝ}, lo ≤ hi → 0 < A →
        (∀ᵐ y ∂μ, y.1 ∈ Icc lo hi) → (∀ᵐ y ∂μ, 0 ≤ y.2) →
        Integrable (fun y : ℝ × ℝ => y.2) μ →
        A ^ 2 * (∫ y, y.2 ∂μ) ≤ M * μ.real univ →
        ∃ e ∈ Icc (lo - b / A) (hi + b / A),
          Integrable (energyCentreForm χ A c₀ e) μ ∧
            (∫ t in Icc (-b) b, χ t) * μ.real univ / (4 * (A * (hi - lo) + 2 * b)) <
              ∫ y, energyCentreForm χ A c₀ e y ∂μ := by
  let C := ∫ t in Icc (-b) b, χ t
  let L := (∫ t : ℝ, t ^ 2 * χ t) + M * (∫ t, χ t)
  have hL : 0 ≤ L :=
    add_nonneg (integral_nonneg fun t => mul_nonneg (sq_nonneg t) (hχ₀ t))
      (mul_nonneg hM (integral_nonneg hχ₀))
  let c₀ := C / (2 * (L + 1))
  have hc₀ : 0 < c₀ := div_pos hcore (by positivity)
  have hpen : c₀ * L ≤ C / 2 := by
    calc
      c₀ * L ≤ c₀ * (L + 1) := by gcongr; linarith
      _ = C / 2 := by dsimp only [c₀]; field_simp
  refine ⟨c₀, hc₀, ?_⟩
  intro μ inst hμ lo hi A hlohi hA hE hP₀ hP hmom
  exact exists_energy_centre hχm hχ₀ hχ hχ₂ hb hcore μ hμ hlohi hA hE hP₀ hP hmom hc₀.le hpen

/-- Squared Schwartz weights and their second moments are integrable.
This applies to the Fourier transform of a smooth short-time bump. -/
theorem schwartzSquare_integrable (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun t => ‖φ t‖ ^ 2) ∧ Integrable (fun t => t ^ 2 * ‖φ t‖ ^ 2) := by
  have hnorm : ∀ t, ‖φ t‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
    SchwartzMap.norm_le_seminorm ℝ φ
  have h₀ : Integrable (fun t => ‖φ t‖) := φ.integrable.norm
  have h₂ : Integrable (fun t => t ^ 2 * ‖φ t‖) := by
    simpa only [Real.norm_eq_abs, sq_abs] using φ.integrable_pow_mul volume 2
  have hm : AEStronglyMeasurable (fun t => ‖φ t‖) (volume : Measure ℝ) :=
    φ.continuous.norm.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa only [pow_two] using h₀.bdd_mul hm (ae_of_all _ fun t => by simpa using hnorm t)
  · convert h₂.bdd_mul hm (ae_of_all _ fun t => by simpa using hnorm t) using 1
    funext t
    ring

/-- A nonzero point of the Schwartz amplitude inside the core interval
gives strictly positive squared Fourier weight on that interval. -/
theorem schwartzSquare_core_pos (φ : SchwartzMap ℝ ℂ) {b t : ℝ}
    (ht : t ∈ Ioo (-b) b) (hφ : φ t ≠ 0) :
    0 < ∫ u in Icc (-b) b, ‖φ u‖ ^ 2 := by
  have hcont : Continuous (fun u => ‖φ u‖ ^ 2) := φ.continuous.norm.pow 2
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (schwartzSquare_integrable φ).1.integrableOn,
    Measure.restrict_apply hcont.isOpen_support.measurableSet]
  have hO := hcont.isOpen_support.inter (isOpen_Ioo : IsOpen (Ioo (-b) b))
  have hne : (Function.support (fun u => ‖φ u‖ ^ 2) ∩ Ioo (-b) b).Nonempty :=
    ⟨t, pow_ne_zero _ (norm_ne_zero_iff.mpr hφ), ht⟩
  exact (hO.measure_pos volume hne).trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))

end QG.Scalar.Binding.PressureFillingEnergyCentre
