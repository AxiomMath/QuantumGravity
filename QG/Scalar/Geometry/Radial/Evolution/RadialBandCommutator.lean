import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Uniform energy-order commutator estimates for the smooth radial frequency cutoffs in
Volume IV. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel

open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2
open private cartesian_mul_integrable_ae from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- One derivative of the difference between applying the taper before
and after multiplication by the spatial coefficient. -/
def radialTaperCommutatorKernel (χ : Space3 → ℝ) (outputDerivative : Bool)
    (d u : Space3 → ℂ) (i : Axis) (k q : Space3) : ℂ :=
  (χ k - χ (k - q) : ℝ) *
    (Complex.I * (((if outputDerivative then k else k - q) i : ℝ) : ℂ)) *
    d q * u (k - q)

/-- The differentiated cutoff commutator costs one Fourier derivative
of the coefficient in Lebesgue L¹ and no derivative of the input in L².
The symbol estimates for the upper and two-sided radial tapers give
the constant independently of their edges. -/
theorem radial_taper_commutator_L2 {χ : Space3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hχ : Measurable χ)
    (hSymbol : ∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖)
    {d u : Space3 → ℂ} (hd : Measurable d) (hu : Measurable u)
    (hd₁ : MemLp (fun q => ‖q‖ * ‖d q‖) 1 volume) (hu₂ : MemLp u 2 volume)
    (i : Axis) (out : Bool) :
    let K := radialTaperCommutatorKernel χ out d u i
    (∀ᵐ k ∂volume, Integrable (K k)) ∧
      MemLp (fun k => ∫ q, K k q) 2 volume ∧
      eLpNorm (fun k => ∫ q, K k q) 2 volume ≤
        ‖C‖ₑ * eLpNorm (fun q => ‖q‖ * ‖d q‖) 1 volume * eLpNorm u 2 volume := by
  intro K
  let f (q : Space3) := ‖q‖ * ‖d q‖
  let F (q : Space3) := ‖C * f q‖ₑ
  let G (k : Space3) := ‖u k‖ₑ
  have hf : Measurable f := measurable_norm.mul hd.norm
  have hF : Measurable F := (measurable_const.mul hf).enorm
  have hNormF : eLpNorm F 1 volume = ‖C‖ₑ * eLpNorm f 1 volume := by
    change eLpNorm (fun q => ‖(C • f) q‖ₑ) 1 volume = _
    rw [eLpNorm_enorm _ (hf.aestronglyMeasurable.const_smul C), eLpNorm_const_smul]
  have hNormG : eLpNorm G 2 volume = eLpNorm u 2 volume :=
    eLpNorm_enorm _ hu.aestronglyMeasurable
  have hSub : Measurable (fun p : Space3 × Space3 => p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hCoord : Measurable (fun p : Space3 × Space3 =>
      ((if out then p.1 else p.1 - p.2) i : ℝ)) := by
    have hi : Measurable (fun k : Space3 => k i) :=
      (PiLp.continuous_apply 2 _ i).measurable
    cases out
    exacts [hi.comp hSub, hi.comp measurable_fst]
  have hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2) :=
    (((Complex.continuous_ofReal.measurable.comp
      ((hχ.comp measurable_fst).sub (hχ.comp hSub))).mul
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hCoord))).mul
      (hd.comp measurable_snd)).mul (hu.comp hSub)
  have hDom (k q : Space3) : ‖K k q‖ₑ ≤ F q * G (k - q) := by
    let l := k - q
    let v := if out then k else l
    have he : k-l = q := by simp [l]
    have hV : ‖v‖ * |χ k - χ l| ≤ C * ‖q‖ := by
      rw [← he]
      cases out
      exacts [(hSymbol k l).2, (hSymbol k l).1]
    have hi : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le _ _
    change ‖K k q‖ₑ ≤ ‖C * f q‖ₑ * ‖u l‖ₑ
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change ‖((χ k - χ l : ℝ) : ℂ) * (Complex.I * (v i : ℂ)) * d q * u l‖ ≤
      ‖C * f q‖ * ‖u l‖
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs,
      abs_of_nonneg hC, f, abs_of_nonneg (norm_nonneg q), abs_of_nonneg (norm_nonneg (d q))]
    rw [← mul_assoc C ‖q‖ ‖d q‖, mul_comm |χ k - χ l| |v i|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans hV) (norm_nonneg _))
      (norm_nonneg _)
  have hFfin : eLpNorm F 1 volume < ∞ := by
    rw [hNormF]
    exact ENNReal.mul_lt_top enorm_lt_top hd₁.eLpNorm_lt_top
  have hGfin : eLpNorm G 2 volume < ∞ := hNormG.trans_lt hu₂.eLpNorm_lt_top
  have h := cartesianIntegral_bound hF hu.enorm hFfin hGfin hK hDom
  rw [hNormF, hNormG] at h
  exact h

/-- The input-derivative kernel is the exact difference of the two
angular product spectra with the taper on the output and on the input. -/
theorem radial_taper_commutator_inputDerivative_ae {χ : Space3 → ℝ} (hχ : Measurable χ)
    (hB : ∀ k, |χ k| ≤ 1) {d u : Space3 → ℂ} (hd : Measurable d) (hu : Measurable u)
    (hd₁ : Integrable d) (i : Axis) (hdu : MemLp (derivWeight i u) 2 volume) :
    (fun k => (radialAngularFactor : ℂ) * ∫ q, radialTaperCommutatorKernel χ false d u i k q) =ᵐ[volume]
      fun k => (χ k : ℂ) * radialAngularProductSpectrum d (derivWeight i u) k -
        radialAngularProductSpectrum d (fun k => (χ k : ℂ) * derivWeight i u k) k := by
  let v := derivWeight i u
  let f (k : Space3) := (χ k : ℂ) * v k
  have hv : Measurable v := by
    change Measurable (fun k : Space3 => (k i : ℂ) * Complex.I * u k)
    exact ((Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply 2 _ i).measurable).mul measurable_const).mul hu
  have hf : Measurable f := (Complex.continuous_ofReal.measurable.comp hχ).mul hv
  have hf₂ : MemLp f 2 volume := hdu.mono hf.aestronglyMeasurable (.of_forall fun k => by
    change ‖(χ k : ℂ) * v k‖ ≤ ‖v k‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hB k))
  filter_upwards [cartesian_mul_integrable_ae hd hv hd₁ hdu,
    cartesian_mul_integrable_ae hd hf hd₁ hf₂] with k h₁ h₂
  change (radialAngularFactor : ℂ) * (∫ q, radialTaperCommutatorKernel χ false d u i k q) =
    (χ k : ℂ) * ((radialAngularFactor : ℂ) * ∫ q, d q * v (k - q)) -
      (radialAngularFactor : ℂ) * ∫ q, d q * f (k - q)
  have he : (∫ q, radialTaperCommutatorKernel χ false d u i k q) =
      ∫ q, (χ k : ℂ) * (d q * v (k - q)) - d q * f (k - q) := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [radialTaperCommutatorKernel, Bool.false_eq_true, ite_false, f, v,
      derivWeight, Complex.ofReal_sub]
    ring
  rw [he, integral_sub (h₁.const_mul _) h₂, integral_const_mul]
  ring

end QG.Scalar.Geometry
