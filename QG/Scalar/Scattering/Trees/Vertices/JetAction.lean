import QG.Scalar.Scattering.Trees.Vertices.JetMetric
import QG.Scalar.Scattering.Trees.Vertices.JetCurvature
import QG.Scalar.Scattering.Trees.Vertices.CoeffEuler

/-! Finite coefficient evaluation of the canonical Einstein–scalar action. -/

open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

abbrev JetTensor (ι K : Type) := Finset ι → Matrix Index Index K

def jetMatrixMul (f g : JetTensor ι K) (A : Finset ι) : Matrix Index Index K :=
  ∑ B ∈ A.powerset, f B * g (A \ B)

def jetMatrixScale (f : Finset ι → K) (g : JetTensor ι K) (A : Finset ι) : Matrix Index Index K :=
  ∑ B ∈ A.powerset, f B • g (A \ B)

def jetTrace (f g : JetTensor ι K) (A : Finset ι) : K :=
  ∑ i : Index, ∑ j : Index, jetMul (fun B => f B i j) (fun B => g B i j) A

def jetTraceAdjust (half : K) (g h R : JetTensor ι K) (A : Finset ι) : Matrix Index Index K :=
  R A - jetMatrixScale (fun B => half * jetTrace h R B) g A

/-- Assemble the Euler coefficients from the metric, Ricci and scalar data.
The curvature prefactor is (2/g_{
m a}^2). -/
def jetEuler (vertex curvatureScale half : K) (g h R T : JetTensor ι K)
    (volume box : Finset ι → K) (A : Finset ι) : Matrix Index Index K × K :=
  let J := fun B =>
    -curvatureScale • jetTraceAdjust half g h R B + half • jetTraceAdjust half g h T B
  (jetMatrixScale volume (fun B => vertex • jetMatrixMul (jetMatrixMul h J) h B) A,
    jetMul volume box A)

/-- Assemble the Lagrangian coefficient from the metric, Ricci and scalar data. -/
def jetLagrangian (curvatureScale half : K) (h R T : JetTensor ι K)
    (volume : Finset ι → K) (A : Finset ι) : K :=
  jetMul volume (jetTrace h (fun B => curvatureScale • R B - half • T B)) A

noncomputable section
variable [Fintype ι]

private theorem plane_matrixMul {k : ι → Four}
    {F G : (ι → ℝ) → Four → CTensor} {f g : JetTensor ι ℂ}
    (hF : ∀ i j, HasPlaneCoefficients k (fun t X => F t X i j) (fun A => f A i j))
    (hG : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => (F t X * G t X) i j) (fun A => jetMatrixMul f g A i j) := by
  have hh := HasPlaneCoefficients.sum Finset.univ
    (fun a _ => (hF i a).mul (hG a j))
  convert hh using 1
  · funext t X
    exact Matrix.mul_apply
  · funext A
    simp only [jetMatrixMul, Matrix.sum_apply, Matrix.mul_apply]
    exact Finset.sum_comm

private theorem plane_matrixScale {k : ι → Four}
    {F : (ι → ℝ) → Four → ℂ} {G : (ι → ℝ) → Four → CTensor} {f : Finset ι → ℂ}
    {g : JetTensor ι ℂ}
    (hF : HasPlaneCoefficients k F f)
    (hG : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => (F t X • G t X) i j) (fun A => jetMatrixScale f g A i j) := by
  simpa only [jetMatrixScale, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hF.mul (hG i j)

private theorem plane_trace {k : ι → Four}
    {F G : (ι → ℝ) → Four → CTensor} {f g : JetTensor ι ℂ}
    (hF : ∀ i j, HasPlaneCoefficients k (fun t X => F t X i j) (fun A => f A i j))
    (hG : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j)) :
    HasPlaneCoefficients k (fun t X => traceWith (F t X) (G t X)) (jetTrace f g) :=
  HasPlaneCoefficients.sum Finset.univ fun i _ =>
    HasPlaneCoefficients.sum Finset.univ fun j _ => (hF i j).mul (hG i j)

private theorem plane_traceAdjust {k : ι → Four}
    {G H R : (ι → ℝ) → Four → CTensor} {g h r : JetTensor ι ℂ} (half : ℂ)
    (hG : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (hH : ∀ i j, HasPlaneCoefficients k (fun t X => H t X i j) (fun A => h A i j))
    (hR : ∀ i j, HasPlaneCoefficients k (fun t X => R t X i j) (fun A => r A i j))
    (i j : Index) :
    HasPlaneCoefficients k (fun t X => (R t X -
      (half * traceWith (H t X) (R t X)) • G t X) i j)
      (fun A => jetTraceAdjust half g h r A i j) :=
  (hR i j).sub (plane_matrixScale ((plane_trace hH hR).scale half) hG i j)

private theorem plane_eulerTensor {k : ι → Four}
    {G H R T : (ι → ℝ) → Four → CTensor} {V : (ι → ℝ) → Four → ℂ}
    {g h r s : JetTensor ι ℂ} {v : Finset ι → ℂ} (vertex α half : ℂ)
    (hG : ∀ i j, HasPlaneCoefficients k (fun t X => G t X i j) (fun A => g A i j))
    (hH : ∀ i j, HasPlaneCoefficients k (fun t X => H t X i j) (fun A => h A i j))
    (hR : ∀ i j, HasPlaneCoefficients k (fun t X => R t X i j) (fun A => r A i j))
    (hT : ∀ i j, HasPlaneCoefficients k (fun t X => T t X i j) (fun A => s A i j))
    (hV : HasPlaneCoefficients k V v) (i j : Index) :
    let J := fun t X =>
      -α • (R t X - (half * traceWith (H t X) (R t X)) • G t X) +
      half • (T t X - (half * traceWith (H t X) (T t X)) • G t X)
    HasPlaneCoefficients k (fun t X => (V t X • (vertex • (H t X * J t X * H t X))) i j)
      (fun A => (jetEuler vertex α half g h r s v 0 A).1 i j) := by
  dsimp only
  have hJ (i j : Index) := ((plane_traceAdjust half hG hH hR i j).scale (-α)).add
    ((plane_traceAdjust half hG hH hT i j).scale half)
  have hh (i j : Index) := (plane_matrixMul (plane_matrixMul hH hJ) hH i j).scale vertex
  exact plane_matrixScale hV hh i j

/-- The actual Euler coefficient is obtained by the finite action calculus. -/
theorem coefficient_euler_of_plane {k : ι → Four} (c : Constants) {v : (ι → ℝ) → PlaneField}
    {g : JetTensor ι ℂ} {φ : Finset ι → ℂ}
    (hv : ContDiffAt ℝ ∞ (Function.uncurry v) (0, 0)) (hz : v 0 0 = 0)
    (hg : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry fun t => tensorMetric c (v t)) (0, X))
    (h0 : ∀ X, tensorMetric c (v 0) X = eta)
    (hm : ∀ i j, HasPlaneCoefficients k (fun t X => tensorMetric c (v t) X i j) (fun A => g A i j))
    (hφ : HasPlaneCoefficients k (fun t X => (v t X).2) φ) (A : Finset ι) :
    let h := inverseMetricJet g
    let d := derivativeMultiplier k
    let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
    coefficient A (euler c ∘ v) =
      jetEuler (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ g h
        (jetRicci d Γ) (jetGradProduct d φ) (volumeFactorJet (metricDeterminantJet g))
        (jetBox d h Γ φ) A := by
  let h := inverseMetricJet g
  let d := derivativeMultiplier k
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  have hh := hasPlaneCoefficients_inverseMetric k hg h0 hm
  have hΓ : ∀ a i j, HasPlaneCoefficients k (fun t X => christoffel (tensorMetric c (v t)) X a i j)
      (Γ a i j) := christoffel_planeCoefficients hm hh
  have hV := hasPlaneCoefficients_volumeFactor k hg h0 hm
  change coefficient A (euler c ∘ v) = jetEuler (c.vertex : ℂ) _ _ g h
    (jetRicci d Γ) (jetGradProduct d φ) (volumeFactorJet (metricDeterminantJet g))
    (jetBox d h Γ φ) A
  apply Prod.ext
  · have hTensor := plane_eulerTensor (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹
      hm hh (ricci_planeCoefficients hΓ) (gradProduct_planeCoefficients hφ) hV
    refine Matrix.ext fun i j => ?_
    let L : Mode →L[ℝ] ℂ :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ CTensor ℂ)
    change L (coefficient A (fun t => euler c (v t))) = _
    calc
      _ = coefficient A (fun t => L (euler c (v t))) :=
        (coefficient_clm L A (smooth_euler c v 0 hv hz)).symm
      _ = (jetEuler (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ g h
          (jetRicci d Γ) (jetGradProduct d φ) (volumeFactorJet (metricDeterminantJet g)) 0 A).1 i j := by
        simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, euler,
          Prod.smul_mk, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, div_eq_inv_mul, mul_one, mul_neg] using (hTensor i j).origin A
      _ = _ := rfl
  · have hb := box_planeCoefficients hh hΓ hφ
    let F (t : ι → ℝ) (X : Four) :=
      ∑ i, ∑ j, (tensorMetric c (v t) X)⁻¹ i j *
        (complexD (complexD (fun Y => (v t Y).2) j) i X -
          ∑ a, christoffel (tensorMetric c (v t)) X a i j * complexD (fun Y => (v t Y).2) a X)
    have hc : (coefficient A (euler c ∘ v)).2 =
        coefficient A (fun t => (-(tensorMetric c (v t) 0).det) ^ (1 / 2 : ℂ) * F t 0) :=
      (coefficient_clm (ContinuousLinearMap.snd ℝ CTensor ℂ) A (smooth_euler c v 0 hv hz)).symm
    exact hc.trans ((hV.mul hb).origin A)

/-- The actual Lagrangian coefficient is obtained by the finite action calculus. -/
theorem coefficient_lagrangian_of_plane {k : ι → Four} (c : Constants)
    {v : (ι → ℝ) → PlaneField} {g : JetTensor ι ℂ} {φ : Finset ι → ℂ}
    (hg : ∀ X, ContDiffAt ℝ ∞ (Function.uncurry fun t => tensorMetric c (v t)) (0, X))
    (h0 : ∀ X, tensorMetric c (v 0) X = eta)
    (hm : ∀ i j, HasPlaneCoefficients k (fun t X => tensorMetric c (v t) X i j) (fun A => g A i j))
    (hφ : HasPlaneCoefficients k (fun t X => (v t X).2) φ) (A : Finset ι) :
    let h := inverseMetricJet g
    let d := derivativeMultiplier k
    let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
    coefficient A (lagrangian c ∘ v) =
      jetLagrangian (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ h
        (jetRicci d Γ) (jetGradProduct d φ) (volumeFactorJet (metricDeterminantJet g)) A := by
  let h := inverseMetricJet g
  let d := derivativeMultiplier k
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  have hh := hasPlaneCoefficients_inverseMetric k hg h0 hm
  have hΓ : ∀ a i j, HasPlaneCoefficients k (fun t X => christoffel (tensorMetric c (v t)) X a i j)
      (Γ a i j) := christoffel_planeCoefficients hm hh
  have hV := hasPlaneCoefficients_volumeFactor k hg h0 hm
  have ht (i j : Index) := (hh i j).mul
    ((((ricci_planeCoefficients hΓ i j).scale (2 / (c.vertex : ℂ)^2)).sub
      ((gradProduct_planeCoefficients hφ i j).scale (2 : ℂ)⁻¹)))
  have hs := HasPlaneCoefficients.sum Finset.univ (fun i _ =>
    HasPlaneCoefficients.sum Finset.univ (fun j _ => ht i j))
  change coefficient A (fun t => lagrangian c (v t)) = _
  simpa only [lagrangian, traceWith, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    one_div, jetLagrangian, jetTrace, jetMul] using (hV.mul hs).origin A

end

end QG.Scalar.Scattering
