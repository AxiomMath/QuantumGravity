import QG.Scalar.Scattering.Trees.Vertices.JetTree
import QG.Scalar.Scattering.Trees.Vertices.JetMetricMap
import QG.Scalar.Scattering.Trees.Vertices.JetCurvatureMap

/-! Ring evaluation of the finite action and tree recurrences. -/

open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K L : Type} [DecidableEq ι] [CommRing K] [CommRing L]

def jetModeMap (F : K →+* L) : JetMode K →+ JetMode L where
  toFun a := (F.mapMatrix a.1, F a.2)
  map_zero' := Prod.ext (map_zero F.mapMatrix) (map_zero F)
  map_add' a b := Prod.ext (map_add F.mapMatrix a.1 b.1) (map_add F a.2 b.2)

theorem map_jetMatrix_smul (F : K →+* L) (c : K) (M : Matrix Index Index K) :
    F.mapMatrix (c • M) = F c • F.mapMatrix M := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem map_jetMode_smul (F : K →+* L) (c : K) (M : JetMode K) :
    jetModeMap F (c • M) = F c • jetModeMap F M :=
  Prod.ext (map_jetMatrix_smul F c M.1) (map_mul F c M.2)

theorem map_jetMatrixMul (F : K →+* L) (f g : JetTensor ι K) (A : Finset ι) :
    F.mapMatrix (jetMatrixMul f g A) =
      jetMatrixMul (fun B => F.mapMatrix (f B)) (fun B => F.mapMatrix (g B)) A := by
  simp only [jetMatrixMul, map_sum, map_mul]

theorem map_jetMatrixScale (F : K →+* L) (f : Finset ι → K) (g : JetTensor ι K) (A : Finset ι) :
    F.mapMatrix (jetMatrixScale f g A) =
      jetMatrixScale (fun B => F (f B)) (fun B => F.mapMatrix (g B)) A := by
  simp only [jetMatrixScale, map_sum, map_jetMatrix_smul]

theorem map_jetTrace (F : K →+* L) (f g : JetTensor ι K) (A : Finset ι) :
    F (jetTrace f g A) =
      jetTrace (fun B => F.mapMatrix (f B)) (fun B => F.mapMatrix (g B)) A := by
  simp only [jetTrace, map_sum, map_jetMul, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem map_jetTraceAdjust (F : K →+* L) (half : K) (g h R : JetTensor ι K) (A : Finset ι) :
    F.mapMatrix (jetTraceAdjust half g h R A) = jetTraceAdjust (F half)
      (fun B => F.mapMatrix (g B)) (fun B => F.mapMatrix (h B)) (fun B => F.mapMatrix (R B)) A := by
  simp only [jetTraceAdjust, map_sub, map_jetMatrixScale, map_mul, map_jetTrace]

theorem map_jetEuler (F : K →+* L) (vertex α half : K) (g h R T : JetTensor ι K)
    (v box : Finset ι → K) (A : Finset ι) :
    jetModeMap F (jetEuler vertex α half g h R T v box A) =
      jetEuler (F vertex) (F α) (F half)
        (fun B => F.mapMatrix (g B)) (fun B => F.mapMatrix (h B))
        (fun B => F.mapMatrix (R B)) (fun B => F.mapMatrix (T B))
        (fun B => F (v B)) (fun B => F (box B)) A := by
  change (_, _) = _
  simp only [jetEuler, map_jetMatrixScale, map_jetMatrix_smul, map_jetMatrixMul, map_add, map_neg,
    map_jetTraceAdjust, map_jetMul]

theorem map_jetLagrangian (F : K →+* L) (α half : K) (h R T : JetTensor ι K)
    (v : Finset ι → K) (A : Finset ι) :
    F (jetLagrangian α half h R T v A) =
      jetLagrangian (F α) (F half) (fun B => F.mapMatrix (h B))
        (fun B => F.mapMatrix (R B)) (fun B => F.mapMatrix (T B)) (fun B => F (v B)) A := by
  simp only [jetLagrangian, map_jetMul, map_jetTrace, map_sub, map_jetMatrix_smul]

theorem map_jetMetric (F : K →+* L) (vertex : K) (u : Finset ι → JetMode K) (A : Finset ι) :
    F.mapMatrix (jetMetric vertex u A) = jetMetric (F vertex) (fun B => jetModeMap F (u B)) A := by
  simp only [jetMetric, map_add, map_jetMatrix_smul, apply_ite F.mapMatrix, map_zero, map_metricEta]
  rfl

theorem map_jetEulerAt (F : K →+* L) (vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) (A : Finset ι) :
    jetModeMap F (jetEulerAt vertex α half j d u A) =
      jetEulerAt (F vertex) (F α) (F half) (F j)
        (fun B i => F (d B i)) (fun B => jetModeMap F (u B)) A := by
  simp only [jetEulerAt, map_jetEuler, map_jetMatrix_smul, map_jetRicci, map_jetGradProduct,
    map_volumeFactorJetWithHalf, map_metricDeterminantJet, map_jetBox, map_mul, map_jetChristoffel,
    map_inverseMetricJet, map_jetMetric]
  rfl

theorem map_jetLagrangianAt (F : K →+* L) (vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) (A : Finset ι) :
    F (jetLagrangianAt vertex α half j d u A) =
      jetLagrangianAt (F vertex) (F α) (F half) (F j)
        (fun B i => F (d B i)) (fun B => jetModeMap F (u B)) A := by
  simp only [jetLagrangianAt, map_jetLagrangian, map_jetMatrix_smul, map_jetRicci, map_jetGradProduct,
    map_volumeFactorJetWithHalf, map_metricDeterminantJet, map_jetChristoffel,
    map_inverseMetricJet, map_jetMetric]
  rfl

theorem map_jetDeDonder (F : K →+* L) (half w : K) (u : JetMode K) :
    jetModeMap F (jetDeDonder half w u) = jetDeDonder (F half) (F w) (jetModeMap F u) := by
  rw [jetDeDonder, jetDeDonder, map_jetMode_smul]
  congr 1
  apply Prod.ext
  · let η : Matrix Index Index K := metricEta
    let H : Matrix Index Index L := metricEta
    change F.mapMatrix (η * u.1 * η - (half * (∑ i, ∑ j, η i j * u.1 i j)) • η) =
      H * F.mapMatrix u.1 * H -
        (F half * (∑ i, ∑ j, H i j * F.mapMatrix u.1 i j)) • H
    have hη : F.mapMatrix η = H := map_metricEta F
    have he (i j : Index) : F (η i j) = H i j := congrArg (fun M => M i j) hη
    simp only [map_sub, map_mul, map_jetMatrix_smul, map_sum, hη, he]
    rfl
  · rfl

theorem map_jetPartialTree [Fintype ι] (F : K →+* L) (vertex α half j : K)
    (d : Finset ι → Index → K) (w : Finset ι → K) (u : ι → JetMode K) (n : ℕ) (A : Finset ι) :
    jetModeMap F (jetPartialTree vertex α half j d w u n A) =
      jetPartialTree (F vertex) (F α) (F half) (F j) (fun B i => F (d B i))
        (fun B => F (w B)) (fun i => jetModeMap F (u i)) n A := by
  induction n generalizing A with
  | zero => simp only [jetPartialTree, jetSeed, map_sum, apply_ite (jetModeMap F), map_zero]
  | succ n ih =>
    simp only [jetPartialTree, map_add, apply_ite (jetModeMap F), map_zero, ih, map_jetDeDonder,
      map_jetEulerAt]

theorem map_jetTree [Fintype ι] (F : K →+* L) (vertex α half j : K)
    (d : Finset ι → Index → K) (w : Finset ι → K) (u : ι → JetMode K) :
    F (jetTree vertex α half j d w u) =
      jetTree (F vertex) (F α) (F half) (F j) (fun B i => F (d B i))
        (fun B => F (w B)) (fun i => jetModeMap F (u i)) := by
  simp only [jetTree, map_jetLagrangianAt, map_jetPartialTree]

theorem jetEulerAt_scale_derivative (z vertex α half j : K)
    (d : Finset ι → Index → K) (u : Finset ι → JetMode K) (A : Finset ι) :
    jetEulerAt vertex α half j (fun B i => z * d B i) u A =
      jetEulerAt vertex α half (j * z^2) d u A := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  have hΓ : jetChristoffel half (fun B i => z * d B i) g h =
      (fun a i j B => z * jetChristoffel half d g h a i j B) :=
    funext fun a => funext fun i => funext fun j => funext (jetChristoffel_scale z half d g h a i j)
  dsimp only [g, h] at hΓ
  simp only [jetEulerAt, hΓ, jetRicci_scale, jetGradProduct_scale, jetBox_scale, smul_smul, mul_assoc]

theorem jetLagrangianAt_scale_derivative (z vertex α half j : K)
    (d : Finset ι → Index → K) (u : Finset ι → JetMode K) (A : Finset ι) :
    jetLagrangianAt vertex α half j (fun B i => z * d B i) u A =
      jetLagrangianAt vertex α half (j * z^2) d u A := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  have hΓ : jetChristoffel half (fun B i => z * d B i) g h =
      (fun a i j B => z * jetChristoffel half d g h a i j B) :=
    funext fun a => funext fun i => funext fun j => funext (jetChristoffel_scale z half d g h a i j)
  dsimp only [g, h] at hΓ
  simp only [jetLagrangianAt, hΓ, jetRicci_scale, jetGradProduct_scale, smul_smul]

theorem jetPartialTree_scale_derivative [Fintype ι] (z vertex α half j : K)
    (d : Finset ι → Index → K) (w : Finset ι → K) (u : ι → JetMode K) (n : ℕ) (A : Finset ι) :
    jetPartialTree vertex α half j (fun B i => z * d B i) w u n A =
      jetPartialTree vertex α half (j * z^2) d w u n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [jetPartialTree, funext ih, jetEulerAt_scale_derivative]

theorem jetTree_scale_derivative [Fintype ι] (z vertex α half j : K)
    (d : Finset ι → Index → K) (w : Finset ι → K) (u : ι → JetMode K) :
    jetTree vertex α half j (fun B i => z * d B i) w u =
      jetTree vertex α half (j * z^2) d w u := by
  simp only [jetTree, funext (jetPartialTree_scale_derivative z vertex α half j d w u _),
    jetLagrangianAt_scale_derivative]

noncomputable section

/-- For real input modes the actual complex tree is the cast of a real ring
calculation. The pair of spacetime derivatives supplies the sign −1. -/
theorem tree_eq_realJetTree [Fintype ι] (c : Constants) (k : ι → Four) (u : ι → JetMode ℝ) :
    tree c k (fun i => jetModeMap Complex.ofRealHom (u i)) =
      (jetTree c.vertex (2 / c.vertex ^ 2) (2 : ℝ)⁻¹ (-1)
        (fun A i => minkowski (∑ a ∈ A, k a) (unit4 i))
        (fun B => (squareMass k B)⁻¹) u : ℝ) := by
  rw [tree_eq_jetTree]
  change jetTree (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
      (fun A i => Complex.I * (minkowski (∑ a ∈ A, k a) (unit4 i) : ℂ))
      (fun B => ((squareMass k B)⁻¹ : ℝ)) (fun i => jetModeMap Complex.ofRealHom (u i)) =
    Complex.ofRealHom _
  rw [jetTree_scale_derivative, Complex.I_sq, one_mul]
  have hcast := map_jetTree Complex.ofRealHom c.vertex (2 / c.vertex ^ 2) (2 : ℝ)⁻¹ (-1)
    (fun A i => minkowski (∑ a ∈ A, k a) (unit4 i)) (fun B => (squareMass k B)⁻¹) u
  have hv : Complex.ofRealHom c.vertex = (c.vertex : ℂ) := rfl
  have hα : Complex.ofRealHom (2 / c.vertex ^ 2) = 2 / (c.vertex : ℂ)^2 := by
    rw [map_div₀, map_ofNat, map_pow, hv]
  have hh : Complex.ofRealHom (2 : ℝ)⁻¹ = (2 : ℂ)⁻¹ := by simp
  have hj : Complex.ofRealHom (-1 : ℝ) = -1 := by simp
  rw [hv, hα, hh, hj] at hcast
  exact hcast.symm

end

end QG.Scalar.Scattering
