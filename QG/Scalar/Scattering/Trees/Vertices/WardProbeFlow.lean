import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! A coordinate flow supported on an auxiliary label preserves the other slots. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [DecidableEq ι]

theorem omitLabel_flow_data (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (g h : Tensor (WardJet ι)) (V : WardJet ι) :
    let C := flowCoordinate p ξ hξ
    let P := omitLabel l
    (C.pullTensor g).map P = g.map P ∧ (C.pullInverse h).map P = h.map P ∧
      P (C.jacobian.det * C.pull V) = P V := by
  intro C P
  let N := flowDerivatives p ξ
  let J := C.jacobian
  let K := C.inverse
  have hj : P.mapMatrix J = 1 := by
    change (omitLabel l).mapMatrix (1 + N) = 1
    rw [map_add, map_one, omitLabel_derivatives p ξ hξ, add_zero]
  have hK : P.mapMatrix K = 1 := by
    change (omitLabel l).mapMatrix (1 - N) = 1
    rw [map_sub, map_one, omitLabel_derivatives p ξ hξ, sub_zero]
  have hjt : P.mapMatrix Jᵀ = 1 := by
    change (P.mapMatrix J)ᵀ = 1
    rw [hj, Matrix.transpose_one]
  have hKt : P.mapMatrix Kᵀ = 1 := by
    change (P.mapMatrix K)ᵀ = 1
    rw [hK, Matrix.transpose_one]
  have hm (G : Tensor (WardJet ι)) : P.mapMatrix (G.map C.pull) = P.mapMatrix G :=
    Matrix.ext fun i j => omitLabel_flowPull p ξ hξ (G i j)
  refine ⟨?_, ?_, ?_⟩
  · change P.mapMatrix (Jᵀ * g.map C.pull * J) = P.mapMatrix g
    rw [map_mul, map_mul, hj, hjt, hm, one_mul, mul_one]
  · change P.mapMatrix (K * h.map C.pull * Kᵀ) = P.mapMatrix h
    rw [map_mul, map_mul, hK, hKt, hm, one_mul, mul_one]
  · change P (J.det * flowPull p ξ hξ V) = P V
    rw [map_mul, P.map_det, hj, Matrix.det_one, one_mul, omitLabel_flowPull]

theorem flow_volume_square (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (g : Tensor (WardJet ι)) (V : WardJet ι)
    (hv : V * V = -g.det) :
    let C := flowCoordinate p ξ hξ
    let V' := C.jacobian.det * C.pull V
    V' * V' = -(C.pullTensor g).det := by
  intro C V'
  let J := C.jacobian
  let P := C.pull
  have hd : (C.pullTensor g).det = J.det * P g.det * J.det := by
    change (Jᵀ * P.mapMatrix g * J).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← P.map_det]
  change (J.det * P V) * (J.det * P V) = _
  calc
    _ = J.det * (P V * P V) * J.det := by ring
    _ = _ := by rw [← map_mul, hv, map_neg, hd]; ring

theorem flow_tensor_delta_singleton (p : ι → Index → ℂ) (ξ : Index → WardJet ι) {l : ι}
    (hξ : ∀ i, SupportedAt l (ξ i)) (g : Tensor (WardJet ι)) :
    matrixAtSlot {l} ((flowCoordinate p ξ hξ).pullTensor g - g) =
      (matrixAtSlot {l} (flowDerivatives p ξ))ᵀ * matrixAtSlot ∅ g +
        matrixAtSlot ∅ g * matrixAtSlot {l} (flowDerivatives p ξ) := by
  let J := (flowCoordinate p ξ hξ).jacobian
  let G := g.map (flowPull p ξ hξ)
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
  have hG₀ : matrixAtSlot ∅ G = matrixAtSlot ∅ g :=
    Matrix.ext fun i j => flowPull_atOrigin p ξ hξ (g i j)
  have hG₁ : matrixAtSlot {l} G = matrixAtSlot {l} g :=
    Matrix.ext fun i j => flowPull_atSingleton p ξ hξ (g i j)
  change matrixAtSlot {l} (Jᵀ * G * J - g) = _
  rw [matrixAtSlot_sub, matrixAtSlot_mul, wardJetMatrixMul_singleton, matrixAtSlot_mul,
    wardJetMatrixMul_empty, matrixAtSlot_mul, wardJetMatrixMul_singleton]
  change _ = (matrixAtSlot {l} N)ᵀ * matrixAtSlot ∅ g + matrixAtSlot ∅ g * matrixAtSlot {l} N
  simp only [matrixAtSlot_transpose, hJ₀, hJ₁, hG₀, hG₁, Matrix.transpose_one, one_mul, mul_one]
  abel

theorem probe_product (A : Finset ι) {l : ι} (hl : l ∉ A) {q E : WardJet ι}
    (hq : SupportedAt l q) (hE : ∀ B ⊂ A, E B = 0) :
    (q * E) (insert l A) = q {l} * E A := by
  rw [mul_apply]
  unfold jetMul
  have hl' : ({l} : Finset ι) ∈ (insert l A).powerset :=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  rw [Finset.sum_eq_single_of_mem {l} hl']
  · have he : insert l A \ {l} = A := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ha, hn⟩ => ha.resolve_left hn, fun ha =>
        ⟨Or.inr ha, fun h => hl (h ▸ ha)⟩⟩
    rw [he]
  · intro B hB hne
    by_cases hBl : l ∈ B
    · have hsub : insert l A \ B ⊆ A := by
        intro a ha
        obtain ⟨haU, haB⟩ := Finset.mem_sdiff.mp ha
        exact (Finset.mem_insert.mp haU).resolve_left (fun he => haB (he ▸ hBl))
      have hlt : insert l A \ B ⊂ A := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub, ?_⟩
        intro he
        apply hne
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hBl)
        intro a ha
        have hbA := Finset.mem_insert.mp (Finset.mem_powerset.mp hB ha)
        rcases hbA with h | h
        · exact Finset.mem_singleton.mpr h
        · have hf : a ∈ insert l A \ B := he.symm ▸ h
          exact False.elim ((Finset.mem_sdiff.mp hf).2 ha)
      rw [hE _ hlt, mul_zero]
    · rw [hq _ hBl, zero_mul]

end QG.Scalar.Scattering.WardJet
