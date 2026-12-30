import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScreenDivergence

/-! The conformal chart formula for the divergence of a trace-free block. -/

noncomputable section

open QG.ScalarModel hiding angularPair
open Matrix
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereoTangent stereoTangent_inner angularPair
  stereoTangent_orth stereo_norm sphereFactor sphereFactor_pos dconst
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_stereoBasis from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScreenDivergence

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem flatRicci_rotatedTangent_differentiable (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (j : Index) (p : Four) : DifferentiableAt ℝ (fun q => O (stereoTangent j q)) p :=
  O.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp p
    (((stereo_smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero p)

private theorem flatRicci_rotatedTangent_derivative (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (i j : Index) (p : Four) :
    fderiv ℝ (fun q => O (stereoTangent j q)) p (unit4 i) =
      O (fderiv ℝ (stereoTangent j) p (unit4 i)) := by
  let L := O.toLinearIsometry.toContinuousLinearMap
  have hT : DifferentiableAt ℝ (stereoTangent j) p :=
    ((stereo_smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero p
  change fderiv ℝ (L ∘ stereoTangent j) p (unit4 i) = _
  rw [(L.hasFDerivAt.comp p hT.hasFDerivAt).fderiv]
  rfl

/-- The connection terms in the differentiated angular frame cancel
against a tangential, symmetric, trace-free block. -/
private theorem flatRicci_tensor_connection_cancel (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (v₂ v₃ : Space3) (j : Index) (hj : j = 2 ∨ j = 3)
    (hn₂ : ⟪O (stereo p),v₂⟫_ℝ = 0) (hn₃ : ⟪O (stereo p),v₃⟫_ℝ = 0)
    (hSym : ⟪v₂,O (stereoTangent 3 p)⟫_ℝ = ⟪v₃,O (stereoTangent 2 p)⟫_ℝ)
    (hTr : ⟪v₂,O (stereoTangent 2 p)⟫_ℝ + ⟪v₃,O (stereoTangent 3 p)⟫_ℝ = 0) :
    ⟪v₂,O (fderiv ℝ (stereoTangent j) p (unit4 2))⟫_ℝ +
      ⟪v₃,O (fderiv ℝ (stereoTangent j) p (unit4 3))⟫_ℝ = 0 := by
  let t (i : Index) := stereoTangent i p
  let K (i j : Index) := fderiv ℝ (stereoTangent j) p (unit4 i)
  have hP (a b k : Index) :
      2*⟪O (t k),O (K a b)⟫_ℝ =
        d4 (fun q => angularPair q b k) a p + d4 (fun q => angularPair q a k) b p -
          d4 (fun q => angularPair q a b) k p := by
    rw [O.inner_map_map,real_inner_comm]
    exact flatRicci_stereoTangent_connection p a b k
  have h₂ := flatRicci_stereoFrame_pair p O v₂ (O (K 2 j)) hn₂
  have h₃ := flatRicci_stereoFrame_pair p O v₃ (O (K 3 j)) hn₃
  change sphereFactor p * ⟪v₂,O (K 2 j)⟫_ℝ = _ at h₂
  change sphereFactor p * ⟪v₃,O (K 3 j)⟫_ℝ = _ at h₃
  change ⟪v₂,O (K 2 j)⟫_ℝ + ⟪v₃,O (K 3 j)⟫_ℝ = 0
  apply (mul_eq_zero.mp ?_).resolve_left (sphereFactor_pos p).ne'
  rw [mul_add,h₂,h₃]
  simp only [O.inner_map_map]
  have h22 := hP 2 j 2
  have h23 := hP 2 j 3
  have h32 := hP 3 j 2
  have h33 := hP 3 j 3
  let a := ⟪v₂,O (t 2)⟫_ℝ
  let b := ⟪v₂,O (t 3)⟫_ℝ
  let d := ⟪v₃,O (t 2)⟫_ℝ
  let e := ⟪v₃,O (t 3)⟫_ℝ
  change b = d at hSym
  change a + e = 0 at hTr
  change a * ⟪t 2,K 2 j⟫_ℝ + b * ⟪t 3,K 2 j⟫_ℝ +
    (d * ⟪t 2,K 3 j⟫_ℝ + e * ⟪t 3,K 3 j⟫_ℝ) = 0
  rcases hj with rfl | rfl <;>
    norm_num [angularPair,dconst] at h22 h23 h32 h33
  · linear_combination
      (a*h22 + b*h23 + d*h32 + e*h33 + d4 sphereFactor 2 p*hTr - d4 sphereFactor 3 p*hSym)/2
  · linear_combination
      (a*h22 + b*h23 + d*h32 + e*h33 + d4 sphereFactor 3 p*hTr + d4 sphereFactor 2 p*hSym)/2

/-- The stereographic covector components of the divergence of a symmetric
trace-free screen tensor, expressed by the Cartesian columns of the tensor. -/
theorem flatRicci_tensorDiv_of_stereo (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (v : Axis → Space3 → Space3) (j : Index) (hj : j = 2 ∨ j = 3)
    (hv : ∀ k, DifferentiableAt ℝ (v k) (O (stereo p)))
    (hn : ∀ k, ⟪O (stereo p),v k (O (stereo p))⟫_ℝ = 0)
    (hCartesianSymm : ∀ k l : Axis, v k (O (stereo p)) l = v l (O (stereo p)) k)
    (hSym : let n := O (stereo p)
      let t (i : Index) := O (stereoTangent i p)
      (∑ k : Axis, t 2 k * ⟪v k n,t 3⟫_ℝ) = ∑ k : Axis, t 3 k * ⟪v k n,t 2⟫_ℝ)
    (hTr : let n := O (stereo p)
      let t (i : Index) := O (stereoTangent i p)
      (∑ k : Axis, t 2 k * ⟪v k n,t 2⟫_ℝ) + (∑ k : Axis, t 3 k * ⟪v k n,t 3⟫_ℝ) = 0) :
    let N (q : Four) := O (stereo q)
    let t (i : Index) (q : Four) := O (stereoTangent i q)
    let C (a b : Index) (q : Four) := ∑ k : Axis, t b q k * ⟪v k (N q),t a q⟫_ℝ
    sphereFactor p * (∑ k : Axis, t j p k *
      flatFaceSphereDiv (fun i n => v k n i) (N p)) = d4 (C 2 j) 2 p + d4 (C 3 j) 3 p := by
  intro N t C
  let W (a : Index) (k : Axis) (q : Four) := ⟪v k (N q),t a q⟫_ℝ
  let K (a : Index) := O (fderiv ℝ (stereoTangent j) p (unit4 a))
  let V (a : Index) := ∑ k : Axis, t a p k • v k (N p)
  have hnormal (a : Index) : ⟪N p,V a⟫_ℝ = 0 := by
    simp [V,inner_sum,real_inner_smul_right,N,hn]
  have hPair (a : Index) (w : Space3) :
      ⟪V a,w⟫_ℝ = ∑ k : Axis, t a p k * ⟪v k (N p),w⟫_ℝ := by
    simp only [V,sum_inner,real_inner_smul_left]
  have hRead (a : Index) :
      d4 (C a j) a p = (∑ k : Axis, t j p k * d4 (W a k) a p) + ⟪V a,K a⟫_ℝ := by
    have hW (k : Axis) : DifferentiableAt ℝ (W a k) p := by
      have hN : DifferentiableAt ℝ N p :=
        O.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp p
          (stereo_smooth.differentiable (by norm_num) p)
      exact ((hv k).comp p hN).inner ℝ (flatRicci_rotatedTangent_differentiable O a p)
    have ht (k : Axis) : DifferentiableAt ℝ (fun q => t j q k) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p
        (flatRicci_rotatedTangent_differentiable O j p)
    have htD (k : Axis) : d4 (fun q => t j q k) a p = K a k := by
      have hx := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p
        (flatRicci_rotatedTangent_differentiable O j p).hasFDerivAt).fderiv
      change fderiv ℝ (fun q => t j q k) p = _ at hx
      rw [d4,hx,ContinuousLinearMap.comp_apply,flatRicci_rotatedTangent_derivative]
      rfl
    have hd (k : Axis) :
        d4 (fun q => t j q k * W a k q) a p =
          t j p k * d4 (W a k) a p + K a k * W a k p := by
      have h := ((ht k).hasFDerivAt.mul (hW k).hasFDerivAt).fderiv
      change fderiv ℝ ((fun q => t j q k) * W a k) p (unit4 a) = _
      rw [h,_root_.add_apply]
      simp only [_root_.smul_apply,smul_eq_mul,d4,← htD,mul_comm (W a k p)]
    change d4 (fun q => ∑ k : Axis, t j q k * W a k q) a p = _
    have hSum := (HasFDerivAt.fun_sum (u := Finset.univ) fun k hk =>
      ((ht k).hasFDerivAt.mul (hW k).hasFDerivAt)).fderiv
    have hD : d4 (fun q => ∑ k : Axis, t j q k * W a k q) a p =
        ∑ k : Axis, d4 (fun q => t j q k * W a k q) a p := by
      change fderiv ℝ (fun q => ∑ k : Axis, t j q k * W a k q) p = _ at hSum
      unfold d4
      rw [hSum,_root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ =>
        congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a))
          (((ht k).hasFDerivAt.mul (hW k).hasFDerivAt).fderiv.symm)
    rw [hD, show (∑ k : Axis, d4 (fun q => t j q k * W a k q) a p) =
      ∑ k : Axis, (t j p k * d4 (W a k) a p + K a k * W a k p) from
        Finset.sum_congr rfl fun k _ => hd k,Finset.sum_add_distrib,hPair]
    congr 1
    change (∑ k : Axis, K a k * ⟪v k (N p),t a p⟫_ℝ) =
      ∑ k : Axis, t a p k * ⟪v k (N p),K a⟫_ℝ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change K a l * (t a p k * v l (O (stereo p)) k) =
      t a p k * (K a l * v k (O (stereo p)) l)
    rw [hCartesianSymm k l]
    ring
  have h0 := flatRicci_tensor_connection_cancel p O (V 2) (V 3) j hj (hnormal 2) (hnormal 3)
    (by simpa only [hPair] using hSym) (by simpa only [hPair] using hTr)
  change ⟪V 2,K 2⟫_ℝ + ⟪V 3,K 3⟫_ℝ = 0 at h0
  have hg (k : Axis) :
      sphereFactor p * flatFaceSphereDiv (fun i n => v k n i) (N p) =
        d4 (W 2 k) 2 p + d4 (W 3 k) 3 p :=
    flatRicciSphereDiv_of_stereo p O (hv k) (hn k)
  rw [hRead,hRead]
  calc
    _ = ∑ k : Axis, t j p k * (sphereFactor p * flatFaceSphereDiv (fun i n => v k n i) (N p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [hg, mul_add, Finset.sum_add_distrib]; linarith

end QG.Scalar.Laboratory
