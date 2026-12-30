import QG.Scalar.Fields.Peierls.ScalarWaveVariation
import QG.ScalarModel.NullFace

/-! Tangents of the affine coordinate change and its Einstein–scalar fields. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.Gauge

/-- A coordinate change with the prescribed infinitesimal generator. -/
def affineGaugeMap (X : Four → Four) (s : ℝ) (p : Four) : Four := p + s • X p

@[simp] theorem affineGaugeMap_zero (X : Four → Four) (p : Four) :
    affineGaugeMap X 0 p = p := by simp [affineGaugeMap]

theorem affineGaugeMap_hasDerivAt (X : Four → Four) (p : Four) :
    HasDerivAt (fun s => affineGaugeMap X s p) (X p) 0 := by
  simpa only [affineGaugeMap, one_smul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (X p)).const_add p)

theorem jacobian_affineGaugeMap {X : Four → Four} {p : Four}
    (hX : DifferentiableAt ℝ X p) (s : ℝ) (i j : Index) :
    jacobian (affineGaugeMap X s) p i j = (1 : Tensor) i j + s * jacobian X p i j := by
  have hd := ((hasFDerivAt_id p).add (hX.hasFDerivAt.const_smul s)).fderiv
  have he := congrArg (fun L : Four →L[ℝ] Four => coordinate i (L (unit4 j))) hd
  change coordinate i (fderiv ℝ (affineGaugeMap X s) p (unit4 j)) = _ at he
  simp only [_root_.add_apply, _root_.smul_apply, map_add,
    map_smul, smul_eq_mul, coordinate_apply, ← matrixOf_apply, matrixOf_id] at he
  exact he

private theorem tensorMul_hasDerivAt {A B : ℝ → Tensor} {D E : Tensor}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) 0)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (E i j) 0) (i j : Index) :
    HasDerivAt (fun s => (A s * B s) i j) ((D * B 0 + A 0 * E) i j) 0 := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

private theorem affineGaugeScalar_hasDerivAt {φ ψ : Function4} {X : Four → Four} {p : Four}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    HasDerivAt (fun s => affineScalar φ ψ s (affineGaugeMap X s p))
      (ψ p + fderiv ℝ φ p (X p)) 0 := by
  have hmap := affineGaugeMap_hasDerivAt X p
  have hφ' := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmap (affineGaugeMap_zero X p).symm
  have hψ' := hψ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmap (affineGaugeMap_zero X p).symm
  simpa only [affineScalar, affineGaugeMap_zero, one_mul, zero_mul, add_zero, zero_add,
    add_comm, Function.comp_apply, Pi.add_apply, Pi.mul_apply] using
    hφ'.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul hψ')

/-- The scalar tangent of the pulled affine family is the `movePoints` scalar. -/
theorem affineGaugePullScalar_hasDerivAt {g : Metric4} {φ : Function4} {V : Source}
    {X : Four → Four} {p : Four} (hφ : DifferentiableAt ℝ φ p)
    (hψ : DifferentiableAt ℝ V.2 p) :
    HasDerivAt (fun s => affineScalar φ V.2 s (affineGaugeMap X s p))
      ((Null.movePoints g φ V X).2 p) 0 := affineGaugeScalar_hasDerivAt hφ hψ

/-- The metric tangent of the pulled affine family is the `movePoints` metric. -/
theorem affineGaugePullMetric_hasDerivAt {g : Metric4} {φ : Function4} {V : Source}
    {X : Four → Four} {p : Four} (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => V.1 q i j) p)
    (hX : DifferentiableAt ℝ X p) (i j : Index) :
    HasDerivAt (fun s => pullMetric (affineGaugeMap X s) (affineMetric g V.1 s) p i j)
      ((Null.movePoints g φ V X).1 p i j) 0 := by
  let J (s : ℝ) := jacobian (affineGaugeMap X s) p
  let D := jacobian X p
  let M (s : ℝ) := affineMetric g V.1 s (affineGaugeMap X s p)
  let T : Tensor := Matrix.of fun i j => fderiv ℝ (fun q => g q i j) p (X p)
  have hJ₀ : J 0 = 1 := by
    ext i j
    simp only [J, jacobian_affineGaugeMap hX, zero_mul, add_zero]
  have hJ (i j : Index) : HasDerivAt (fun s => J s i j) (D i j) 0 := by
    simp only [J, D, jacobian_affineGaugeMap hX]
    exact hasDerivAt_affine_value _ _
  have hM₀ : M 0 = g p := by simp only [M, affineMetric_zero, affineGaugeMap_zero]
  have hM (i j : Index) : HasDerivAt (fun s => M s i j) ((V.1 p + T) i j) 0 :=
    affineGaugeScalar_hasDerivAt (hg i j) (hm i j)
  have hleft := tensorMul_hasDerivAt (A := fun s => (J s)ᵀ) (B := M)
    (D := Dᵀ) (E := V.1 p + T) (fun i j => hJ j i) hM
  have h := tensorMul_hasDerivAt (A := fun s => (J s)ᵀ * M s) (B := J) hleft hJ i j
  have hD (a b : Index) : D a b = d4 (fun q => at4 (X q) a) b p := by
    simpa only [D, Function.comp_def, coordinate_apply] using (d4_coord hX a b).symm
  have hT : T i j = ∑ k, at4 (X p) k * d4 (fun q => g q i j) k p :=
    linear_expansion (fderiv ℝ (fun q => g q i j) p) (X p)
  have hLie : ((Dᵀ * g p + (V.1 p + T)) + g p * D) i j =
      (Null.movePoints g φ V X).1 p i j := by
    have hLeft : (∑ k, d4 (fun q => at4 (X q) k) i p * g p k j) =
        ∑ k, g p k j * d4 (fun q => at4 (X q) k) i p :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [Null.movePoints, Pi.add_apply, Matrix.add_apply, Null.lie, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply, hD, hT, Finset.sum_add_distrib, hLeft]
    ring
  change HasDerivAt (fun s => pullMetric (affineGaugeMap X s) (affineMetric g V.1 s) p i j) _ 0 at h
  simpa only [hJ₀, hM₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hLie] using h

/-- A varying density contributes no derivative term at a zero Euler value. -/
theorem HasDerivAt.euler_with_background_density {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → E} {ρ : ℝ → ℝ}
    {D : E} {d : ℝ} (hF : HasDerivAt F D 0) (hρ : HasDerivAt ρ d 0)
    (hzero : F 0 = 0) : HasDerivAt (fun s => ρ s • F s) (ρ 0 • D) 0 := by
  simpa only [hzero, smul_zero, add_zero, Pi.smul_apply] using hρ.fun_smul hF

end QG.Scalar.Fields
