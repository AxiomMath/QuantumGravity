import QG.Scalar.Fields.Returns.Laws.MixedScalarRate
import QG.Geometry.Constraints.TestProduct
import Mathlib.Analysis.Fourier.Convolution

/-! Angular Fourier representation of the mixed scalar current. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Boson.Labels
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def complexTest (f : Test) : 𝓢(Space3, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM f

private def angularScale : ℝ := 2 * Real.pi

private def angularFactor : ℝ := angularScale ^ (-3 / 2 : ℝ)

private theorem angularScale_pos : 0 < angularScale := by
  unfold angularScale
  positivity

private theorem angularFactor_jacobian : angularFactor ^ 2 * angularScale ^ 3 = 1 := by
  unfold angularFactor
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul angularScale_pos.le, ← Real.rpow_natCast _ 3,
    ← Real.rpow_add angularScale_pos]
  norm_num

private theorem transform_angular (f : Test) (k : Space3) :
    transform f k = (angularFactor : ℂ) * 𝓕 (complexTest f) (angularScale⁻¹ • k) := by
  exact (transformSchwartz_apply f k).symm

private theorem complexTest_mul (f g : Test) :
    complexTest (multiplyTest f g) = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (complexTest f) (complexTest g) := by
  ext x
  simp [complexTest, multiplyTest_apply, SchwartzMap.pairing_apply_apply]

private theorem schwartz_fourier_product (f g : 𝓢(Space3, ℂ)) (k : Space3) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) k =
      ∫ l, (𝓕 f) l * (𝓕 g) (k - l) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let F := SchwartzMap.convolution B (𝓕 f) (𝓕 g)
  have hF : 𝓕⁻ F = SchwartzMap.pairing B f g := by
    ext x
    rw [SchwartzMap.fourierInv_coe]
    have h : (F : Space3 → ℂ) = ((𝓕 f : 𝓢(Space3, ℂ)) ⋆[B] (𝓕 g : 𝓢(Space3, ℂ))) :=
      funext (SchwartzMap.convolution_apply B (𝓕 f) (𝓕 g))
    rw [h, Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq
      (𝓕 f : 𝓢(Space3, ℂ)).integrable (𝓕 g : 𝓢(Space3, ℂ)).integrable]
    rw [← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe]
    simp [B, SchwartzMap.pairing_apply_apply]
  rw [← hF, FourierTransform.fourier_fourierInv_eq, SchwartzMap.convolution_apply]
  rfl

private theorem transform_mul (f g : Test) (k : Space3) :
    transform (multiplyTest f g) k =
      (angularFactor : ℂ) * ∫ l : Space3, transform f l * transform g (k - l) := by
  rw [transform_angular, complexTest_mul, schwartz_fourier_product]
  let F : Space3 → ℂ := fun l => (𝓕 (complexTest f)) l *
    (𝓕 (complexTest g)) (angularScale⁻¹ • k - l)
  have h : (∫ l, transform f l * transform g (k - l)) =
      ((angularFactor ^ 2 : ℝ) : ℂ) * ∫ l, F (angularScale⁻¹ • l) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    rw [transform_angular, transform_angular, smul_sub]
    simp only [F, Complex.ofReal_pow]
    ring
  rw [h, Measure.integral_comp_smul_of_nonneg volume F _ (hR := inv_nonneg.mpr angularScale_pos.le)]
  simp only [F, finrank_euclideanSpace_fin, inv_pow, inv_inv, Complex.real_smul]
  push_cast
  have hC : (angularFactor : ℂ) ^ 2 * (angularScale : ℂ) ^ 3 = 1 := by
    exact_mod_cast angularFactor_jacobian
  rw [← mul_assoc ((angularFactor : ℂ) ^ 2), hC, one_mul]

private theorem transform_testD (f : Test) (i : Axis) (k : Space3) :
    transform (testD i f) k = Complex.I * (k i : ℂ) * transform f k := by
  simp only [← transformSchwartz_apply]
  exact transformSchwartz_lineDeriv f k i

/-- A real Schwartz representative of the explicit mixed scalar force. -/
def mixedScalarForceTest (c : Constants) (q : TT) (f : Test) : Test :=
  ∑ i : Axis, ∑ j : Axis, (-c.kappa) • testD i (multiplyTest (q.val i j) (testD j f))

/-- The physical divergence in the mixed momentum rate is a real Schwartz test. -/
theorem mixedScalarForceTest_eq (c : Constants) (q p : TT) (f g : Test) :
    (mixedScalarForceTest c q f : Function3) =
      divergence (mixedScalarCurrent c ((q, f), (p, g))) := by
  funext x
  unfold divergence
  simp only [mixedScalarForceTest, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, (-c.kappa) * partialD (multiplyTest (q.val i j) (testD j f)) i x) =
    partialD (fun y => ∑ j, (-c.kappa * q.val i j y) * partialD f j y) i x
  have h (j : Axis) : (fun y => (-c.kappa * q.val i j y) * partialD f j y) =
      fun y => (-c.kappa) * multiplyTest (q.val i j) (testD j f) y := by
    funext y
    rw [multiplyTest_apply, testD_apply]
    ring
  have he : (fun y => ∑ j, (-c.kappa * q.val i j y) * partialD f j y) =
      fun y => ∑ j, (-c.kappa) * multiplyTest (q.val i j) (testD j f) y :=
    funext fun y => Finset.sum_congr rfl fun j _ => congrFun (h j) y
  rw [he, partialD_sum]
  · exact Finset.sum_congr rfl fun j _ => (congrFun
      (partialD_scale (-c.kappa) (multiplyTest (q.val i j) (testD j f)) i) x).symm
  · intro j _
    exact ((multiplyTest (q.val i j) (testD j f)).differentiable x).const_mul _

/-- The Fourier transform of the mixed scalar momentum rate is the finite
angular convolution of the TT and differentiated scalar profiles. -/
theorem mixedScalarForceTest_transform (c : Constants) (q : TT) (f : Test) (k : Space3) :
    transform (mixedScalarForceTest c q f) k =
      ∑ i : Axis, ∑ j : Axis,
        ∫ l : Space3, ((-c.kappa : ℂ) * Complex.I * (k i : ℂ) * (angularFactor : ℂ)) *
          transform (q.val i j) l * transform (testD j f) (k - l) := by
  simp only [← transformSchwartz_apply, mixedScalarForceTest, map_sum, sum_apply,
    map_smul, smul_apply]
  simp only [transformSchwartz_apply, transform_testD, transform_mul, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with l
  push_cast
  ring

/-- A low TT position band and a separated high scalar position band put
the mixed scalar force in the compact output annulus. -/
theorem mixedScalarForceTest_transform_annulus (c : Constants) (q : TT) (f : Test)
    {a b d : ℝ} (hq : ∀ i j k, a < ‖k‖ → transform (q.val i j) k = 0)
    (hf : ∀ k, ‖k‖ ∉ Icc b d → transform f k = 0)
    {k : Space3} (hk : ‖k‖ ∉ Icc (b - a) (a + d)) :
    transform (mixedScalarForceTest c q f) k = 0 := by
  rw [mixedScalarForceTest_transform]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  apply mixedConvolution_annulus (hq i j) _ hk
  intro l hl
  rw [transform_testD, hf l hl, mul_zero]

/-- Angular Fourier inversion on a real Schwartz test. -/
theorem mixedScalar_inverseReal_transform (f : Test) (x : Space3) :
    inverseReal (transform f) x = f x := by
  let G : Space3 → ℂ := fun p => cis (angularScale * ⟪p, x⟫_ℝ) * 𝓕 (complexTest f) p
  have hterm (k : Space3) : cis ⟪k, x⟫_ℝ * transform f k = (angularFactor : ℂ) * G (angularScale⁻¹ • k) := by
    rw [transform_angular]
    change cis ⟪k, x⟫_ℝ * ((angularFactor : ℂ) * 𝓕 (complexTest f) (angularScale⁻¹ • k)) =
      (angularFactor : ℂ) * (cis (angularScale * ⟪angularScale⁻¹ • k, x⟫_ℝ) *
        𝓕 (complexTest f) (angularScale⁻¹ • k))
    rw [real_inner_smul_left, ← mul_assoc angularScale, mul_inv_cancel₀ angularScale_pos.ne',
      one_mul, mul_left_comm]
  have hInv : (∫ k, G k) = complexTest f x := by
    calc
      _ = (𝓕⁻ (𝓕 (complexTest f))) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by
          simp only [G, angularScale, cis, smul_eq_mul, mul_comm Complex.I]
      _ = _ := by rw [FourierTransform.fourierInv_fourier_eq]
  change angularFactor * (∫ k, cis ⟪k, x⟫_ℝ * transform f k).re = f x
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume G angularScale_pos.le,
    finrank_euclideanSpace_fin, hInv]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, complexTest, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  calc
    _ = (angularFactor ^ 2 * angularScale ^ 3) * f x := by ring
    _ = _ := by rw [angularFactor_jacobian, one_mul]

end QG.Scalar.Fields
