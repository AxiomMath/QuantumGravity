import QG.ScalarModel.Packets
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Lebesgue change of variables with radial, cosine and azimuth coordinates. -/

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace QG.Scalar.Binding.ReceiptFarPolarChart

abbrev Cartesian := Fin 3 → ℝ

def domain : Set Cartesian := {p | 0 < p 0 ∧ p 1 ∈ Ioo (-1) 1 ∧ p 2 ∈ Ioo (-Real.pi) Real.pi}

private def latitude (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2)

/-- Spherical parametrization with `t` equal to the cosine of the polar angle. -/
def chart (p : Cartesian) : Cartesian :=
  ![p 0 * latitude (p 1) * Real.cos (p 2), p 0 * latitude (p 1) * Real.sin (p 2), p 0 * p 1]

private theorem latitude_square {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    latitude t ^ 2 = 1 - t ^ 2 := by
  unfold latitude
  apply Real.sq_sqrt
  nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]

private theorem latitude_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < latitude t := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]

private theorem chart_radius_sq (p : Cartesian) (hp : p ∈ domain) :
    (chart p 0) ^ 2 + (chart p 1) ^ 2 + (chart p 2) ^ 2 = (p 0) ^ 2 := by
  have htrig := Real.sin_sq_add_cos_sq (p 2)
  have hl := latitude_square hp.2.1
  change (p 0 * latitude (p 1) * Real.cos (p 2)) ^ 2 +
    (p 0 * latitude (p 1) * Real.sin (p 2)) ^ 2 + (p 0 * p 1) ^ 2 = _
  calc
    _ = (p 0) ^ 2 * (latitude (p 1) ^ 2 * (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2) +
        (p 1) ^ 2) := by ring
    _ = _ := by rw [htrig, hl]; ring

private def jacobianMatrix (p : Cartesian) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := p 0
  let t := p 1
  let a := latitude t
  let q := p 2
  !![a * Real.cos q, -r * (t / a) * Real.cos q, -r * a * Real.sin q;
     a * Real.sin q, -r * (t / a) * Real.sin q, r * a * Real.cos q;
     t, r, 0]

private def chartDerivative (p : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (jacobianMatrix p).toLin'.toContinuousLinearMap

private theorem chart_hasFDerivAt (p : Cartesian) (hp : p ∈ domain) :
    HasFDerivAt chart (chartDerivative p) p := by
  let e (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have he (i : Fin 3) : HasFDerivAt (fun x : Cartesian => x i) (e i) p := (e i).hasFDerivAt
  have ht := ((he 1).pow 2).const_sub 1
  have ha := ht.sqrt (Real.sqrt_pos.mp (latitude_pos hp.2.1)).ne'
  have ha' : HasFDerivAt (fun x : Cartesian => latitude (x 1))
      (-(p 1 / latitude (p 1)) • e 1) p := by
    have h : (1 / (2 * latitude (p 1))) • -((2 * p 1) • e 1) =
        (-(p 1 / latitude (p 1))) • e 1 := by
      ext x
      simp [e, smul_eq_mul]
      field_simp
    convert ha using 1
    · rfl
    · simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one, latitude, two_smul, ← two_mul] using h.symm
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · have hf := ((he 0).mul ha').mul (he 2).cos
    convert hf using 1
    · rfl
    · ext x
      simp [chartDerivative, jacobianMatrix, dotProduct, Fin.sum_univ_three, e]
      ring
  · have hf := ((he 0).mul ha').mul (he 2).sin
    convert hf using 1
    · rfl
    · ext x
      simp [chartDerivative, jacobianMatrix, dotProduct, Fin.sum_univ_three, e]
      ring
  · have hf := (he 0).mul (he 1)
    convert hf using 1
    · rfl
    · ext x
      simp [chartDerivative, jacobianMatrix, dotProduct, Fin.sum_univ_three, e]
      ring

private theorem chart_det (p : Cartesian) (hp : p ∈ domain) :
    |(chartDerivative p).toLinearMap.det| = (p 0) ^ 2 := by
  have ha := latitude_pos hp.2.1
  have hq := Real.sin_sq_add_cos_sq (p 2)
  have ht := latitude_square hp.2.1
  change |(jacobianMatrix p).toLin'.det| = _
  rw [LinearMap.det_toLin']
  have he : latitude (p 1) ^ 2 + (p 1) ^ 2 = 1 := by rw [ht]; ring
  have h : (jacobianMatrix p).det = - (p 0) ^ 2 := by
    calc
      _ = -(p 0) ^ 2 * ((latitude (p 1) ^ 2 + (p 1) ^ 2) *
          (Real.sin (p 2) ^ 2 + Real.cos (p 2) ^ 2)) := by
        rw [Matrix.det_fin_three]
        simp [jacobianMatrix, Matrix.of_apply]
        field_simp
        linear_combination -(p 0) ^ 2 * (latitude (p 1) ^ 2 + (p 1) ^ 2) * hq
      _ = _ := by rw [he, hq]; ring
  rw [h, abs_neg, abs_of_nonneg (sq_nonneg _)]

private def horizontal (p : Cartesian) : ℂ := ⟨p 0, p 1⟩

private theorem chart_argument (p : Cartesian) (hp : p ∈ domain) :
    (horizontal (chart p)).arg = p 2 := by
  have h := Complex.arg_mul_cos_add_sin_mul_I (mul_pos hp.1 (latitude_pos hp.2.1))
    (Ioo_subset_Ioc_self hp.2.2)
  have he : horizontal (chart p) =
      (↑(p 0 * latitude (p 1)) : ℂ) * (↑(Real.cos (p 2)) + ↑(Real.sin (p 2)) * Complex.I) := by
    apply Complex.ext <;>
      simp only [horizontal, chart, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [he, Complex.ofReal_cos, Complex.ofReal_sin]
  exact h

private theorem chart_injOn : InjOn chart domain := by
  intro p hp q hq h
  have hR : p 0 = q 0 := by
    have he : (p 0)^2 = (q 0)^2 := by rw [← chart_radius_sq p hp, h, chart_radius_sq q hq]
    exact (sq_eq_sq₀ hp.1.le hq.1.le).mp he
  have ht : p 1 = q 1 := by
    have he := congrFun h 2
    change p 0 * p 1 = q 0 * q 1 at he
    rw [← hR] at he
    exact mul_left_cancel₀ hp.1.ne' he
  have ha : p 2 = q 2 := by rw [← chart_argument p hp, h, chart_argument q hq]
  funext i
  fin_cases i <;> assumption

private theorem chart_image_ae : chart '' domain =ᵐ[volume] univ := by
  have hline : ∀ᵐ y : Cartesian ∂volume, y 1 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 1 0
  filter_upwards [hline] with y hy
  rw [eq_iff_iff]
  simp only [Set.mem_univ, iff_true]
  let z := horizontal y
  let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
  have hρ : 0 < y 0 ^ 2 + y 1 ^ 2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr (hρ.trans_le (le_add_of_nonneg_right (sq_nonneg _)))
  have hr2 : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
    Real.sq_sqrt ((le_of_lt hρ).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have ht : y 2 / r ∈ Ioo (-1 : ℝ) 1 := by
    have habs : |y 2| < r := by
      have hsq : |y 2| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith
      nlinarith [abs_nonneg (y 2)]
    rw [mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  have hz : z.arg ∈ Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr (.inr hy)⟩
  let p : Cartesian := ![r, y 2 / r, z.arg]
  refine ⟨p, ⟨hr, ht, hz⟩, ?_⟩
  have hs : r * latitude (y 2 / r) = ‖z‖ := by
    apply (sq_eq_sq₀ (mul_nonneg hr.le (latitude_pos ht).le) (norm_nonneg _)).mp
    rw [mul_pow, latitude_square ht, Complex.sq_norm]
    have hh : Complex.normSq z = y 0 ^ 2 + y 1 ^ 2 := by simp [z, horizontal, Complex.normSq_apply, pow_two]
    rw [hh]
    rw [mul_sub, mul_one, div_pow, mul_comm (r ^ 2),
      div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'), hr2]
    ring
  funext i
  fin_cases i
  · change r * latitude (y 2 / r) * Real.cos z.arg = y 0
    rw [hs, Complex.norm_mul_cos_arg]
    rfl
  · change r * latitude (y 2 / r) * Real.sin z.arg = y 1
    rw [hs, Complex.norm_mul_sin_arg]
    rfl
  · change r * (y 2 / r) = y 2
    field_simp

private theorem domain_measurable : MeasurableSet domain := by
  unfold domain
  exact ((measurable_pi_apply 0) measurableSet_Ioi).inter
    (((measurable_pi_apply 1) measurableSet_Ioo).inter ((measurable_pi_apply 2) measurableSet_Ioo))

/-- The cosine chart covers Lebesgue space up to the azimuth seam and has
absolute determinant `r²` on the whole open chart. -/
theorem integral_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cartesian → E) : (∫ x, F x) = ∫ p in domain, (p 0) ^ 2 • F (chart p) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set chart_image_ae]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume domain_measurable
    (fun x hx => (chart_hasFDerivAt x hx).hasFDerivWithinAt) chart_injOn]
  exact setIntegral_congr_fun domain_measurable (fun x hx => by rw [chart_det x hx])

/-- Integrability with the same Jacobian weight. -/
theorem integrableOn_chart_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cartesian → E) : IntegrableOn (fun p => (p 0) ^ 2 • F (chart p)) domain ↔ Integrable F := by
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume domain_measurable
    (fun x hx => (chart_hasFDerivAt x hx).hasFDerivWithinAt) chart_injOn F
  rw [integrableOn_congr_set_ae chart_image_ae, integrableOn_univ] at he
  rw [he]
  exact (integrableOn_congr_fun (fun x hx => by rw [chart_det x hx]) domain_measurable).symm

private def bands : Fin 3 → Set ℝ := ![Ioi 0, Ioo (-1) 1, Ioo (-Real.pi) Real.pi]

private theorem domain_eq_pi : domain = univ.pi bands := by
  ext p
  constructor
  · intro hp i _
    fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  · intro hp
    exact ⟨hp 0 (mem_univ _), hp 1 (mem_univ _), hp 2 (mem_univ _)⟩

private abbrev μ (S : Set ℝ) : Measure ℝ := volume.restrict S

private theorem domain_volume_eq : (volume : Measure Cartesian).restrict domain =
    Measure.pi (fun i => μ (bands i)) := by
  rw [volume_pi, domain_eq_pi, Measure.restrict_pi_pi]

private def splitAzimuth : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (1 : Fin 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)))

private def splitDomain : Cartesian ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) splitAzimuth)

private theorem splitDomain_preserving : MeasurePreserving splitDomain
    ((volume : Measure Cartesian).restrict domain)
    ((μ (Ioi 0)).prod ((μ (Ioo (-Real.pi) Real.pi)).prod (μ (Ioo (-1) 1)))) := by
  rw [domain_volume_eq]
  let m (i : Fin 3) := μ (bands i)
  have h1 := measurePreserving_piFinSuccAbove m (0 : Fin 3)
  let m' (i : Fin 2) := m ((0 : Fin 3).succAbove i)
  have h2 := measurePreserving_piFinSuccAbove m' (1 : Fin 2)
  have h3 := measurePreserving_piUnique (fun i : Fin 1 => m' ((1 : Fin 2).succAbove i))
  exact ((MeasurePreserving.id (m 0)).prod
    (((MeasurePreserving.id (m' 1)).prod h3).comp h2)).comp h1

private theorem splitDomain_symm_apply (z : ℝ × (ℝ × ℝ)) :
    splitDomain.symm z = ![z.1, z.2.2, z.2.1] := by
  apply splitDomain.injective
  rw [splitDomain.apply_symm_apply]
  rfl

/-- Lebesgue integration in the open chart in radial, azimuth and cosine order. -/
theorem integral_nested {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Cartesian → E} (hF : IntegrableOn F domain) :
    (∫ p in domain, F p) = ∫ r in Ioi (0 : ℝ), ∫ φ in Ioo (-Real.pi) Real.pi,
      ∫ t in Ioo (-1 : ℝ) 1, F ![r, t, φ] := by
  let G (z : ℝ × (ℝ × ℝ)) := F ![z.1, z.2.2, z.2.1]
  have hG : Integrable G ((μ (Ioi 0)).prod ((μ (Ioo (-Real.pi) Real.pi)).prod (μ (Ioo (-1) 1)))) := by
    have h := (splitDomain_preserving.symm.integrable_comp_emb splitDomain.symm.measurableEmbedding
        (g := F)).mpr hF
    have he : F ∘ ⇑splitDomain.symm = G := funext fun z => congrArg F (splitDomain_symm_apply z)
    rwa [he] at h
  rw [← splitDomain_preserving.symm.integral_comp' F]
  simp only [splitDomain_symm_apply]
  change (∫ z, G z ∂_) = _
  rw [integral_prod _ hG]
  have he := hG.prod_right_ae
  apply integral_congr_ae
  filter_upwards [he] with r hr
  exact integral_prod _ hr

end QG.Scalar.Binding.ReceiptFarPolarChart
