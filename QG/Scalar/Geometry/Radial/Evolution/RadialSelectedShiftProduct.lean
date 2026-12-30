import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftSpectrum

/-! Pointwise physical readout of the normalized coefficient convolution. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Convolution FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Scalar.Fields
open private radial_inverseReal_continuous radial_partialD_inverseReal from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum
open private radial_frequency_axis_sum from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrumPrice

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

private theorem radial_angularInverse_of_reality {s : Space3 → ℂ}
    (hS : (fun k => conj (s (-k))) =ᵐ[volume] s) (x : Space3) :
    radialAngularInverse s x = (inverseReal s x : ℂ) := by
  have hFixed (y : Space3) : conj (𝓕⁻ s y) = 𝓕⁻ s y := by
    rw [Real.fourierInv_eq', ← integral_conj]
    rw [← integral_neg_eq_self (fun k : Space3 =>
      Complex.exp ((↑(2 * Real.pi * ⟪k, y⟫_ℝ) * Complex.I)) • s k) volume]
    apply integral_congr_ae
    have hn := Measure.measurePreserving_neg (volume : Measure Space3)
    filter_upwards [hn.quasiMeasurePreserving.ae hS] with k hk
    change conj (s (-(-k))) = s (-k) at hk
    rw [neg_neg] at hk
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul, hk]
  have hReal : conj (radialAngularInverse s x) = radialAngularInverse s x := by
    rw [radialAngularInverse, map_mul, Complex.conj_ofReal, hFixed]
  have hIm : (radialAngularInverse s x).im = 0 := by
    have h := congrArg Complex.im hReal
    rw [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, radialAngularInverse_re]
  · rw [Complex.ofReal_im, hIm]

/-- The complex angular convolution against a spectrum of a real slot
has real inverse equal to multiplication of the two physical fields.
The first coefficient can use its homogeneous spectrum. -/
theorem radial_inverseReal_product_of_slotSpectrum {f : Function3} {d s : Space3 → ℂ}
    (hd : Integrable d) (H : SpatialLpJets 2 2 f)
    (hs : s =ᵐ[volume] slotFourier f H.value) :
    inverseReal (radialAngularProductSpectrum d s) = inverseReal d * f := by
  have hs₁ := (slotFourier_integrable H).congr hs.symm
  have hf : f = inverseReal s :=
    Measure.eq_of_ae_eq (slotFourier_inverse_ae (H.lower (by decide)) hs₁ hs.symm)
      (H.smooth 0).continuous (radial_inverseReal_continuous hs₁)
  have hReflect : (fun k => s (-k)) =ᵐ[volume]
      fun k => slotFourier f H.value (-k) :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hs
  have hReal : (fun k => conj (s (-k))) =ᵐ[volume] s :=
    (hReflect.fun_comp conj).trans ((angularFourierL2_reality (H.lower (by decide))).trans hs.symm)
  funext x
  rw [← radialAngularInverse_re, radialAngularInverse_product hd hs₁,
    radial_angularInverse_of_reality hReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, radialAngularInverse_re, Pi.mul_apply, ← hf]

private theorem radial_strain_first_moment {f : Function3} {s : Space3 → ℂ}
    (H : SpatialLpJets 2 3 f) (hs : s =ᵐ[volume] slotFourier f H.value) :
    Integrable (fun k => ‖k‖ * ‖s k‖) := by
  have hi (i : Axis) : Integrable (derivWeight i s) := by
    apply (slotFourier_integrable (H.diff i)).congr
    filter_upwards [hs, angularFourierL2_partialD (H.lower (by decide : 1 ≤ 3)) i] with k hk h
    exact h.trans (by simp only [derivWeight, hk, mul_comm Complex.I])
  apply (integrable_finsetSum Finset.univ (fun i _ => (hi i).norm)).mono'
    (continuous_norm.aestronglyMeasurable.mul
      (((Lp.aestronglyMeasurable (angularFourierL2 (H.value.toLp f))).congr hs.symm).norm))
  apply Eventually.of_forall
  intro k
  change ‖‖k‖ * ‖s k‖‖ ≤ ∑ i : Axis, ‖derivWeight i s k‖
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [derivWeight, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (radial_frequency_axis_sum k) (norm_nonneg _)

private theorem radial_angularProduct_first_moment {d s : Space3 → ℂ}
    (hd : Integrable d) (hs : Integrable s)
    (hD : Integrable (fun k => ‖k‖ * ‖d k‖))
    (hS : Integrable (fun k => ‖k‖ * ‖s k‖)) :
    Integrable (fun k => ‖k‖ * ‖radialAngularProductSpectrum d s k‖) := by
  let f (k : Space3) := ‖k‖ * ‖d k‖
  let g (k : Space3) := ‖k‖ * ‖s k‖
  let L := ContinuousLinearMap.mul ℝ ℝ
  let M (k : Space3) := ∫ q, f q * ‖s (k - q)‖ + ‖d q‖ * g (k - q)
  have ha := hD.integrable_convolution (L := L) hs.norm
  have hb := hd.norm.integrable_convolution (L := L) hS
  have hM : Integrable M := by
    refine (ha.add hb).congr ?_
    filter_upwards [hD.ae_convolution_exists (L := L) hs.norm,
      hd.norm.ae_convolution_exists (L := L) hS] with k h₁ h₂
    exact (integral_add h₁ h₂).symm
  have hProd : Integrable (radialAngularProductSpectrum d s) := by
    exact (hd.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hs).smul _
  refine (hM.const_mul ‖(radialAngularFactor : ℂ)‖).mono'
    (continuous_norm.aestronglyMeasurable.mul hProd.aestronglyMeasurable.norm) ?_
  filter_upwards [hD.ae_convolution_exists (L := L) hs.norm,
    hd.norm.ae_convolution_exists (L := L) hS] with k h₁ h₂
  change Integrable (fun q => f q * ‖s (k - q)‖) at h₁
  change Integrable (fun q => ‖d q‖ * g (k - q)) at h₂
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  change ‖k‖ * ‖(radialAngularFactor : ℂ) * (∫ q, d q * s (k - q))‖ ≤ _
  rw [norm_mul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ = ‖∫ q, (‖k‖ : ℂ) * (d q * s (k - q))‖ := by
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ M k := norm_integral_le_of_norm_le (h₁.add h₂) (.of_forall fun q => by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), f, g]
      have hk : ‖k‖ ≤ ‖q‖ + ‖k - q‖ := norm_le_insert' k q
      calc
        _ ≤ (‖q‖ + ‖k - q‖) * (‖d q‖ * ‖s (k - q)‖) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
        _ = _ := by ring)

/-- The output derivative in the normalized angular product agrees
pointwise with the physical derivative of the product. -/
theorem radial_partialD_product_of_slotSpectrum {f : Function3} {d s : Space3 → ℂ}
    (hd : Integrable d) (hD : Integrable (fun k => ‖k‖ * ‖d k‖))
    (H : SpatialLpJets 2 3 f) (hs : s =ᵐ[volume] slotFourier f H.value) (i : Axis) :
    partialD (inverseReal d * f) i = inverseReal (derivWeight i (radialAngularProductSpectrum d s)) := by
  have hs₁ := (slotFourier_integrable (H.lower (by decide : 2 ≤ 3))).congr hs.symm
  have hProd : Integrable (radialAngularProductSpectrum d s) :=
    (hd.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hs₁).smul _
  have hMoment := radial_angularProduct_first_moment hd hs₁ hD (radial_strain_first_moment H hs)
  rw [← radial_inverseReal_product_of_slotSpectrum hd (H.lower (by decide)) hs]
  exact (radial_partialD_inverseReal hProd hMoment).2 i

end QG.Scalar.Geometry

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The exact angular product reconstructs the nonconstant part of the
conformal coefficient times the actual physical shift strain. -/
theorem tangent_strain_angularProduct_readout (r : SelectedScalarDirection A K C)
    {d : Space3 → ℂ} {Y : Space3 → Axis → ℂ} (hd : Integrable d)
    (hCon : (A.a r.t).1.1 = inverseReal d) (i j : Axis)
    (H : SpatialLpJets 2 6 (r.tangentShiftStrain i j))
    (hStrain : (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
      slotFourier (r.tangentShiftStrain i j) H.value) :
    inverseReal (radialAngularProductSpectrum d (fun k => radialNativeShiftStrain Y k (tt i j))) =
      (A.a r.t).1.1 * r.tangentShiftStrain i j := by
  rw [hCon]
  exact radial_inverseReal_product_of_slotSpectrum hd (H.lower (by decide)) hStrain

/-- Read out the exact nonconstant shift-strain term with the physical
gradient used by the native metric equation. -/
theorem tangent_strain_angularProduct_derivative_readout (r : SelectedScalarDirection A K C)
    {d : Space3 → ℂ} {Y : Space3 → Axis → ℂ} (hd : Integrable d)
    (hD : Integrable (fun k => ‖k‖ * ‖d k‖))
    (hCon : (A.a r.t).1.1 = inverseReal d) (a i j : Axis)
    (H : SpatialLpJets 2 6 (r.tangentShiftStrain i j))
    (hStrain : (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
      slotFourier (r.tangentShiftStrain i j) H.value) :
    partialD ((A.a r.t).1.1 * r.tangentShiftStrain i j) a =
      inverseReal (derivWeight a
        (radialAngularProductSpectrum d (fun k => radialNativeShiftStrain Y k (tt i j)))) := by
  rw [hCon]
  exact radial_partialD_product_of_slotSpectrum hd hD (H.lower (by decide)) hStrain a

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
