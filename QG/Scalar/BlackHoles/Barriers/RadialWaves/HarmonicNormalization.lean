import QG.Scalar.BlackHoles.Barriers.RadialWaves.HarmonicDimension
import Mathlib.MeasureTheory.Function.L2Space

/-! Normalizing the solid-angle restrictions of Cartesian polynomial modes. -/

noncomputable section

open QG.ScalarModel MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Barriers

/-- The Euclidean polynomial determined by a member of the Laplacian kernel. -/
def harmonicFunction {l : ℕ} (P : HarmonicPolynomial l) : Function3 :=
  polynomialFunction P.val.val

theorem harmonicFunction_contDiff {l : ℕ} (P : HarmonicPolynomial l) (m : ℕ) :
    ContDiff ℝ m (harmonicFunction P) :=
  polynomialFunction_contDiff _ _

theorem harmonicFunction_homogeneous {l : ℕ} (P : HarmonicPolynomial l)
    (a : ℝ) (x : Space3) : harmonicFunction P (a • x) = a ^ l * harmonicFunction P x :=
  polynomialFunction_homogeneous P.val.property _ _

theorem harmonicFunction_harmonic {l : ℕ} (P : HarmonicPolynomial l) :
    grad2 (harmonicFunction P) = 0 := by
  have hp : homogeneousLaplacian l P.val = 0 := P.property
  have he : polynomialLaplacian P.val.val = 0 := congrArg Subtype.val hp
  rw [harmonicFunction, grad2_polynomialFunction, he, polynomialFunction_zero]

private theorem harmonicFunction_injective {l : ℕ} :
    Function.Injective (harmonicFunction (l := l)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (polynomialFunction_injective h))

private theorem harmonicFunction_eq_of_sphere {l : ℕ} {P Q : HarmonicPolynomial l}
    (h : ∀ n : Angle, harmonicFunction P n.val = harmonicFunction Q n.val) : P = Q := by
  apply harmonicFunction_injective
  funext x
  by_cases hx : x = 0
  · let e : Angle := ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
    rw [hx, ← zero_smul ℝ e.val, harmonicFunction_homogeneous, harmonicFunction_homogeneous,
      h e]
  · let n : Angle := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he : x = ‖x‖ • n.val := by
      rw [show n.val = ‖x‖⁻¹ • x by rfl, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    conv_lhs => rw [he, harmonicFunction_homogeneous]
    conv_rhs => rw [he, harmonicFunction_homogeneous]
    rw [h n]

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : (solid : Measure Angle).IsOpenPosMeasure := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem harmonicFunction_measure {l : ℕ} (P : HarmonicPolynomial l) :
    MemLp (fun n : Angle => harmonicFunction P n.val) 2 solid :=
  Continuous.memLp_of_hasCompactSupport
    ((harmonicFunction_contDiff P 0).continuous.comp continuous_subtype_val)
    (HasCompactSupport.of_compactSpace _)

private def sphereEval (l : ℕ) : HarmonicPolynomial l →ₗ[ℝ] Lp ℝ 2 solid where
  toFun P := (harmonicFunction_measure P).toLp (fun n : Angle => harmonicFunction P n.val)
  map_add' P Q := by
    let hP := harmonicFunction_measure P
    let hQ := harmonicFunction_measure Q
    rw [← MemLp.toLp_add hP hQ, MemLp.toLp_eq_toLp_iff]
    exact Filter.Eventually.of_forall fun n => congrFun (polynomialFunction_add P.val.val Q.val.val)
      n.val
  map_smul' a P := by
    let hP := harmonicFunction_measure P
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul a hP, MemLp.toLp_eq_toLp_iff]
    exact Filter.Eventually.of_forall fun n => congrFun (polynomialFunction_smul a P.val.val)
      n.val

private theorem sphereEval_injective (l : ℕ) : Function.Injective (sphereEval l) := by
  intro P Q hpq
  apply harmonicFunction_eq_of_sphere
  have hP := (harmonicFunction_contDiff P 0).continuous.comp (continuous_subtype_val
    (p := (· ∈ Metric.sphere (0 : Space3) 1)))
  have hQ := (harmonicFunction_contDiff Q 0).continuous.comp (continuous_subtype_val
    (p := (· ∈ Metric.sphere (0 : Space3) 1)))
  exact congrFun (Measure.eq_of_ae_eq ((MemLp.toLp_eq_toLp_iff
    (harmonicFunction_measure P) (harmonicFunction_measure Q)).mp hpq) hP hQ)

private def sphereEquiv (l : ℕ) : HarmonicPolynomial l ≃ₗ[ℝ] (sphereEval l).range :=
  LinearEquiv.ofInjective (sphereEval l) (sphereEval_injective l)

private theorem finrank_sphereEval_range (l : ℕ) :
    Module.finrank ℝ (sphereEval l).range = 2 * l + 1 := by
  rw [← (sphereEquiv l).finrank_eq]
  exact finrank_harmonicPolynomial l

/-- Pull back the orthonormal basis in the solid-angle image of the Laplacian kernel. -/
def normalizedHarmonicBasis (l : ℕ) : Module.Basis (Fin (2 * l + 1)) ℝ (HarmonicPolynomial l) :=
  ((stdOrthonormalBasis ℝ (sphereEval l).range).toBasis.map (sphereEquiv l).symm).reindex
    (finCongr (finrank_sphereEval_range l))

abbrev normalizedHarmonicPolynomial (l : ℕ) (i : Fin (2 * l + 1)) : HarmonicPolynomial l :=
  normalizedHarmonicBasis l i

theorem normalizedHarmonicPolynomial_orthonormal (l : ℕ) (i j : Fin (2 * l + 1)) :
    (∫ n : Angle, harmonicFunction (normalizedHarmonicPolynomial l i) n.val *
      harmonicFunction (normalizedHarmonicPolynomial l j) n.val ∂solid) =
      if i = j then 1 else 0 := by
  let b := stdOrthonormalBasis ℝ (sphereEval l).range
  let k := (finCongr (finrank_sphereEval_range l)).symm
  let P := normalizedHarmonicPolynomial l i
  let Q := normalizedHarmonicPolynomial l j
  have hb (n : Fin (2 * l + 1)) : sphereEquiv l (normalizedHarmonicBasis l n) = b (k n) := by
    simp [normalizedHarmonicBasis, b, k]
  have hI : (∫ n : Angle, harmonicFunction P n.val * harmonicFunction Q n.val ∂solid) =
      ⟪sphereEquiv l P, sphereEquiv l Q⟫_ℝ := by
    change _ = ⟪sphereEval l P, sphereEval l Q⟫_ℝ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(harmonicFunction_measure P).coeFn_toLp,
      (harmonicFunction_measure Q).coeFn_toLp] with n hn hm
    change harmonicFunction P n.val * harmonicFunction Q n.val =
      ⟪(sphereEval l P) n, (sphereEval l Q) n⟫_ℝ
    rw [show (sphereEval l P) n = harmonicFunction P n.val from hn,
      show (sphereEval l Q) n = harmonicFunction Q n.val from hm]
    exact mul_comm _ _
  rw [hI, hb, hb, orthonormal_iff_ite.mp b.orthonormal]
  simp only [k.injective.eq_iff]

end QG.Scalar.Barriers
