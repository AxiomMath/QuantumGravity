import QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingProduct

/-! Graph and matrix-element transfer from projected tensor pairs to the
full combined energy subspace. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral

open private facePairBorel faceSignedClamp_le faceProductClamp faceProductClamp_le faceProductClamp_tendsto
  from QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingProduct

variable {H K Y : Hilbert}

private theorem faceTensorPair_continuous (J : Split H K Y) :
    Continuous (fun p : H.E × K.E => J.pair p.1 p.2) := by
  let J' := QG.Scalar.Records.swapLegs J
  let f : H.E →ₗ[ℂ] K.E →ₗ[ℂ] Y.E :=
    LinearMap.mk₂ ℂ J.pair
      (fun x y a => (pairWith J a).map_add x y) (fun c x a => (pairWith J a).map_smul c x)
      (fun x a b => (pairWith J' x).map_add a b) (fun c x a => (pairWith J' x).map_smul c a)
  let g := f.mkContinuous₂ 1 (fun x a => by
    change ‖J.pair x a‖ ≤ 1 * ‖x‖ * ‖a‖
    rw [pairNorm, one_mul])
  change Continuous (fun p : H.E × K.E => g p.1 p.2)
  exact g.continuous₂

theorem faceJointQuadrature_pair_graph (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    {x a : H.E} {y b : K.E} (hx : Graph (A.mult freq) x a) (hy : Graph (B.mult freq) y b) :
    Graph ((faceJointQuadratureSpectrum J A B).mult faceQuadratureProduct) (J.pair x y) (J.pair a b) := by
  let S := faceJointQuadratureSpectrum J A B
  have ht (z : ℝ) : Tendsto (fun n : ℕ => faceSignedClamp n z) atTop (𝓝 (freq z)) := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge |z|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hz : |z| ≤ (n : ℝ) := hn₀.trans (Nat.cast_le.mpr hn)
    simp only [faceSignedClamp, freq, min_eq_right (abs_le.mp hz).2,
      max_eq_right (abs_le.mp hz).1]
  have hb (n : ℕ) := faceSignedClamp_borel (Nat.cast_nonneg n)
  have hx' := (graphByCuts freqMeas hb
    (Eventually.of_forall fun n => ae_of_all _ (faceSignedClamp_le n)) (ae_of_all _ ht)).mp hx
  have hy' := (graphByCuts freqMeas hb
    (Eventually.of_forall fun n => ae_of_all _ (faceSignedClamp_le n)) (ae_of_all _ ht)).mp hy
  have h (n : ℕ) : S.bounded (faceProductClamp n) (J.pair x y) =
      J.pair (A.bounded (faceSignedClamp n) x) (B.bounded (faceSignedClamp n) y) := by
    unfold S faceProductClamp faceJointQuadratureSpectrum
    rw [(faceJointQuadrature_exists J A B).choose_spec.2 (hb n) (hb n), mul_apply_eq_comp, J.second, J.first]
  apply (graphByCuts faceQuadratureProduct_measurable (fun n => facePairBorel (hb n) (hb n))
    (Eventually.of_forall fun n => ae_of_all _ (faceProductClamp_le n))
    (ae_of_all _ faceProductClamp_tendsto)).mpr
  change Tendsto (fun n => S.bounded (faceProductClamp n) (J.pair x y)) atTop _
  simp only [h]
  exact ((faceTensorPair_continuous J).tendsto (a,b)).comp (hx'.prodMk_nhds hy')

private theorem faceCombined_cut_rectangle (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hA : ∀ x, ∀ᵐ a ∂A.law x, 0 ≤ a) (hB : ∀ y, ∀ᵐ b ∂B.law y, 0 ≤ b)
    (D : ℝ) (v : Y.E) (hv : C.P (Iic D) v = v) :
    (J.left.pull (A.P (Iic D)) * J.right.pull (B.P (Iic D))) v = v := by
  rw [mul_apply_eq_comp, faceCombined_cut_right J A B C hC hA D v hv,
    faceCombined_cut_left J A B C hC hB D v hv]

/-- Spectral product representatives on the separate cuts give the graph on
every vector of the original combined cut. -/
theorem faceJointQuadrature_cut_graph (J : Split H K Y) (A left : Spectrum H) (B right : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hA : ∀ x, ∀ᵐ a ∂A.law x, 0 ≤ a) (hB : ∀ y, ∀ᵐ b ∂B.law y, 0 ≤ b)
    (D : ℝ) (X : Op H) (Z : Op K)
    (hX : ∀ x, A.P (Iic D) x = x → Graph (left.mult freq) x (X x))
    (hZ : ∀ a, B.P (Iic D) a = a → Graph (right.mult freq) a (Z a))
    (v : Y.E) (hv : C.P (Iic D) v = v) :
    Graph ((faceJointQuadratureSpectrum J left right).mult faceQuadratureProduct) v
      ((J.left.pull X * J.right.pull Z) v) := by
  let P := J.left.pull (A.P (Iic D)) * J.right.pull (B.P (Iic D))
  let W := J.left.pull X * J.right.pull Z
  let T := (faceJointQuadratureSpectrum J left right).mult faceQuadratureProduct
  let M := P.prod (W.comp P)
  let V := T.graph.comap M.toLinearMap
  have hClosed : IsClosed (V : Set Y.E) :=
    (multClosed _ faceQuadratureProduct_measurable).preimage M.continuous
  have hSpan : Submodule.span ℂ (range (fun p : H.E × K.E => J.pair p.1 p.2)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    apply graphMem.mp
    change Graph T (P (J.pair x y)) (W (P (J.pair x y)))
    simp only [P, W, mul_apply_eq_comp, J.second, J.first]
    exact faceJointQuadrature_pair_graph J left right
      (hX _ (faceProjection_idem A measurableSet_Iic x)) (hZ _ (faceProjection_idem B measurableSet_Iic y))
  have hAll : v ∈ V :=
    (hClosed.closure_subset_iff.mpr hSpan) (((totalSpan _).mp (pairTotal J)) v)
  have he : P v = v := faceCombined_cut_rectangle J A B C hC hA hB D v hv
  have hg : Graph T (P v) (W (P v)) := graphMem.mpr hAll
  rwa [he] at hg

/-- An identity of matrix elements on the rectangle identifies bounded
representatives on the original combined energy cut. -/
theorem faceCombined_cut_eq_of_pair (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hA : ∀ x, ∀ᵐ a ∂A.law x, 0 ≤ a) (hB : ∀ y, ∀ᵐ b ∂B.law y, 0 ≤ b)
    (D : ℝ) (M N : Op Y)
    (h : ∀ x y, A.P (Iic D) x = x → B.P (Iic D) y = y →
      ∀ z a, ⟪J.pair z a, M (J.pair x y)⟫_ℂ = ⟪J.pair z a, N (J.pair x y)⟫_ℂ)
    (v : Y.E) (hv : C.P (Iic D) v = v) : M v = N v := by
  let P := J.left.pull (A.P (Iic D)) * J.right.pull (B.P (Iic D))
  have he : M * P = N * P := by
    apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    simp only [P, mul_apply_eq_comp, J.second, J.first]
    apply eqByTotal (pairTotal J)
    rintro ⟨z,a⟩
    exact h _ _ (faceProjection_idem A measurableSet_Iic x) (faceProjection_idem B measurableSet_Iic y) z a
  have hp : P v = v := faceCombined_cut_rectangle J A B C hC hA hB D v hv
  have hg := DFunLike.congr_fun he v
  simpa only [mul_apply_eq_comp, hp] using hg

end QG.Scalar.Laboratory
