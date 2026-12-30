import QG.Scalar.Scattering.Trees.Vertices.WardCoordinateFlow
import QG.Scalar.Scattering.Trees.Vertices.WardRestriction
import QG.Scalar.Scattering.Trees.Vertices.WardEulerReadback

/-! The omitted-label and singleton coefficients of a coordinate pullback. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrixAtSlot_transpose (A : Finset ι) (g : Tensor (WardJet ι)) :
    matrixAtSlot A gᵀ = (matrixAtSlot A g)ᵀ := rfl

theorem flowPull_atOrigin (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (f : WardJet ι) :
    flowPull p ξ hξ f ∅ = f ∅ := by
  change (f + transportScalar p ξ f) ∅ = _
  rw [add_apply, transportScalar_supported p ξ hξ f _ (Finset.notMem_empty l), add_zero]

theorem flowPull_atSingleton (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (f : WardJet ι) :
    flowPull p ξ hξ f {l} = f {l} := by
  change (f + transportScalar p ξ f) {l} = _
  rw [add_apply, transportScalar, sum_apply, add_eq_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [mul_apply]
  rw [wardJetMul_singleton (fun B => ξ a B) (fun B => diff p a f B)]
  simp [diff_apply, hξ a ∅ (Finset.notMem_empty l)]

theorem omitLabel_flowPull (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (f : WardJet ι) :
    omitLabel l (flowPull p ξ hξ f) = omitLabel l f := by
  apply (omitLabel_eq_iff l _ _).mpr
  have he : flowPull p ξ hξ f - f = transportScalar p ξ f := by
    change f + transportScalar p ξ f - f = _
    abel
  rw [he]
  exact transportScalar_supported p ξ hξ f

theorem omitLabel_idempotent (l : ι) (f : WardJet ι) :
    omitLabel l (omitLabel l f) = omitLabel l f := by
  ext A
  simp only [omitLabel_apply]
  split <;> simp_all

theorem omitLabel_derivatives (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) :
    (omitLabel l).mapMatrix (flowDerivatives p ξ) = 0 := by
  apply Matrix.ext
  intro i j
  have he := (omitLabel_eq_iff l (diff p j (ξ i)) 0).mpr (by simpa using supportedAt_diff p j (hξ i))
  exact he.trans (map_zero _)

theorem omitLabel_flow_tensor (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (g : Tensor (WardJet ι)) :
    ((flowCoordinate p ξ hξ).pullTensor (g.map (omitLabel l))).map (omitLabel l) =
      g.map (omitLabel l) := by
  let P := omitLabel l
  let N := flowDerivatives p ξ
  let J := (1 : Tensor (WardJet ι)) + N
  let F := flowPull p ξ hξ
  have hj : P.mapMatrix J = 1 := by
    change (omitLabel l).mapMatrix (1 + flowDerivatives p ξ) = 1
    rw [map_add, map_one, omitLabel_derivatives p ξ hξ, add_zero]
  have hjt : P.mapMatrix Jᵀ = 1 := by
    change (P.mapMatrix J)ᵀ = 1
    rw [hj, Matrix.transpose_one]
  have hm : P.mapMatrix ((g.map P).map F) = P.mapMatrix g := by
    apply Matrix.ext
    intro i j
    exact (omitLabel_flowPull p ξ hξ _).trans (omitLabel_idempotent l _)
  change P.mapMatrix (Jᵀ * (g.map P).map F * J) = P.mapMatrix g
  rw [map_mul, map_mul, hj, hjt, hm, one_mul, mul_one]

theorem omitLabel_flow_inverse (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (h : Tensor (WardJet ι)) :
    ((flowCoordinate p ξ hξ).pullInverse (h.map (omitLabel l))).map (omitLabel l) =
      h.map (omitLabel l) := by
  let P := omitLabel l
  let N := flowDerivatives p ξ
  let K := (1 : Tensor (WardJet ι)) - N
  let F := flowPull p ξ hξ
  have hk : P.mapMatrix K = 1 := by
    change (omitLabel l).mapMatrix (1 - flowDerivatives p ξ) = 1
    rw [map_sub, map_one, omitLabel_derivatives p ξ hξ, sub_zero]
  have hkt : P.mapMatrix Kᵀ = 1 := by
    change (P.mapMatrix K)ᵀ = 1
    rw [hk, Matrix.transpose_one]
  have hm : P.mapMatrix ((h.map P).map F) = P.mapMatrix h := by
    apply Matrix.ext
    intro i j
    exact (omitLabel_flowPull p ξ hξ _).trans (omitLabel_idempotent l _)
  change P.mapMatrix (K * (h.map P).map F * Kᵀ) = P.mapMatrix h
  rw [map_mul, map_mul, hk, hkt, hm, one_mul, mul_one]

theorem omitLabel_flow_volume (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (V : WardJet ι) :
    omitLabel l ((flowCoordinate p ξ hξ).jacobian.det * flowPull p ξ hξ (omitLabel l V)) = omitLabel l V := by
  let P := omitLabel l
  let J := (flowCoordinate p ξ hξ).jacobian
  have hj : P.mapMatrix J = 1 := by
    change (omitLabel l).mapMatrix (1 + flowDerivatives p ξ) = 1
    rw [map_add, map_one, omitLabel_derivatives p ξ hξ, add_zero]
  change P (J.det * flowPull p ξ hξ (P V)) = P V
  rw [map_mul, P.map_det, hj, Matrix.det_one, one_mul, omitLabel_flowPull, omitLabel_idempotent]

theorem flow_tensor_singleton (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (g : Tensor (WardJet ι)) :
    matrixAtSlot {l} ((flowCoordinate p ξ hξ).pullTensor (g.map (omitLabel l))) =
      (matrixAtSlot {l} (flowDerivatives p ξ))ᵀ * matrixAtSlot ∅ g +
        matrixAtSlot ∅ g * matrixAtSlot {l} (flowDerivatives p ξ) := by
  let J := (flowCoordinate p ξ hξ).jacobian
  let G := (g.map (omitLabel l)).map (flowPull p ξ hξ)
  let N := flowDerivatives p ξ
  have hJ₀ : matrixAtSlot ∅ J = 1 := by
    change matrixAtSlot ∅ (1 + N) = 1
    rw [matrixAtSlot_add, matrixAtSlot_one]
    simp only [ite_true, add_eq_left]
    apply Matrix.ext
    intro i j
    change diff p j (ξ i) ∅ = 0
    simp [diff_apply]
  have hJ₁ : matrixAtSlot {l} J = matrixAtSlot {l} N := by
    change matrixAtSlot {l} (1 + N) = matrixAtSlot {l} N
    rw [matrixAtSlot_add, matrixAtSlot_one]
    simp
  have hG₀ : matrixAtSlot ∅ G = matrixAtSlot ∅ g := Matrix.ext fun i j => by
    change flowPull p ξ hξ (omitLabel l (g i j)) ∅ = g i j ∅
    rw [flowPull_atOrigin, omitLabel_apply]
    simp
  have hG₁ : matrixAtSlot {l} G = 0 := Matrix.ext fun i j => by
    change flowPull p ξ hξ (omitLabel l (g i j)) {l} = 0
    rw [flowPull_atSingleton, omitLabel_apply]
    simp
  change matrixAtSlot {l} (Jᵀ * G * J) = _
  rw [matrixAtSlot_mul, wardJetMatrixMul_singleton, matrixAtSlot_mul, wardJetMatrixMul_empty,
    matrixAtSlot_mul, wardJetMatrixMul_singleton]
  simp only [matrixAtSlot_transpose, hJ₀, hJ₁, hG₀, hG₁, Matrix.transpose_one, one_mul, mul_one,
    mul_zero, zero_add, add_comm]
  rfl

end QG.Scalar.Scattering.WardJet
