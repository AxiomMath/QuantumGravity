import QG.Scalar.Measurements.Area.Traces.TensorMoments

/-! Tangential differential identities for the optical screen map. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open scoped ContDiff Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory

open private coordinate_partial coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private flatFaceSphereDiv_mul flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint

private def opticalAffine (e x : Space3) : ℝ := 1 + ⟪e,x⟫_ℝ

private def opticalColumn (e : Space3) (a i : Axis) (x : Space3) : ℝ :=
  opticalAffine e x * (if i = a then 1 else 0) - x a * (e i+x i)

private theorem opticalAffine_smooth (e : Space3) (m : WithTop ℕ∞) :
    ContDiff ℝ m (opticalAffine e) :=
  contDiff_const.add (innerSL ℝ e).contDiff

private theorem opticalColumn_smooth (e : Space3) (a i : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (opticalColumn e a i) := by
  unfold opticalColumn
  exact ((opticalAffine_smooth e m).mul contDiff_const).sub
    ((coordinate_smooth a m).mul (contDiff_const.add (coordinate_smooth i m)))

private theorem opticalAffine_partial (e n : Space3) (k : Axis) :
    partialD (opticalAffine e) k n = e k := by
  have h : HasFDerivAt (opticalAffine e) (innerSL ℝ e) n :=
    ((innerSL ℝ e).hasFDerivAt (x := n)).const_add 1
  rw [partialD, h.fderiv]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem opticalColumn_partial (e n : Space3) (a i k : Axis) :
    partialD (opticalColumn e a i) k n =
      e k * (if i = a then 1 else 0) - (if a = k then 1 else 0)*(e i+n i) -
        n a*(if i = k then 1 else 0) := by
  have hD := (opticalAffine_smooth e 1).differentiable one_ne_zero n
  have hX (i : Axis) := (coordinate_smooth i 1).differentiable one_ne_zero n
  have h1 := (hD.hasFDerivAt.mul_const (if i = a then (1 : ℝ) else 0)).sub
    ((hX a).hasFDerivAt.mul ((hX i).hasFDerivAt.const_add (e i)))
  change HasFDerivAt (opticalColumn e a i) _ n at h1
  rw [partialD, h1.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, _root_.add_apply]
  change (if i = a then 1 else 0) * partialD (opticalAffine e) k n -
    (n a * partialD (fun x => x i) k n + (e i+n i)*partialD (fun x => x a) k n) = _
  rw [opticalAffine_partial, coordinate_partial, coordinate_partial]
  ring

private theorem opticalAffine_eq_sum (e n : Space3) :
    opticalAffine e n = 1 + ∑ i : Axis, e i*n i := by
  simp only [opticalAffine, PiLp.inner_apply, RCLike.inner_apply', conj_trivial]

private theorem opticalColumn_tangent (e n : Space3) (hn : ‖n‖ = 1) (a : Axis) :
    (∑ i : Axis, n i * opticalColumn e a i n) = 0 := by
  have hN : (∑ i : Axis, n i*n i) = 1 := by
    simpa only [pow_two, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq n).symm
  simp_rw [opticalColumn, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Axis, n i * (opticalAffine e n * (if i = a then 1 else 0))) =
      opticalAffine e n * n a := by
    simp_rw [mul_left_comm (n _), ← Finset.mul_sum]
    simp
  have h2 : (∑ i : Axis, n i * (n a * (e i+n i))) =
      n a * ((∑ i : Axis, e i*n i) + 1) := by
    simp_rw [show ∀ i, n i * (n a * (e i+n i)) = n a * (e i*n i+n i*n i) by intro i; ring]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hN]
  rw [h1, h2, opticalAffine_eq_sum]
  ring

private theorem opticalColumn_contract_affine (e n : Space3) (he : ‖e‖ = 1) (a : Axis) :
    (∑ i : Axis, e i * opticalColumn e a i n) = opticalAffine e n * (e a-n a) := by
  have hE : (∑ i : Axis, e i*e i) = 1 := by
    simpa only [pow_two, he, one_mul] using (EuclideanSpace.real_norm_sq_eq e).symm
  simp_rw [opticalColumn, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Axis, e i * (opticalAffine e n * (if i = a then 1 else 0))) =
      opticalAffine e n * e a := by
    simp_rw [mul_left_comm (e _), ← Finset.mul_sum]
    simp
  have h2 : (∑ i : Axis, e i * (n a * (e i+n i))) =
      n a * (1 + ∑ i : Axis, e i*n i) := by
    simp_rw [show ∀ i, e i * (n a * (e i+n i)) = n a * (e i*e i+e i*n i) by intro i; ring]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hE]
  rw [h1, h2, opticalAffine_eq_sum]
  ring

private theorem opticalColumn_div (e n : Space3) (hn : ‖n‖ = 1) (a : Axis) :
    flatFaceSphereDiv (opticalColumn e a) n = -2*n a := by
  have hN : (∑ i : Axis, n i*n i) = 1 := by
    simpa only [pow_two, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq n).symm
  have hPart (i : Axis) : (∑ k : Axis, n k * partialD (opticalColumn e a i) k n) =
      ((∑ k : Axis, e k*n k) * (if i = a then 1 else 0) - n a * (e i+n i)) - n a*n i := by
    simp only [opticalColumn_partial, mul_sub, Finset.sum_sub_distrib]
    have h₁ : (∑ k : Axis, n k * (e k * (if i = a then 1 else 0))) =
        (∑ k : Axis, e k*n k) * (if i = a then 1 else 0) := by
      simp_rw [show ∀ k, n k * (e k * (if i = a then 1 else 0)) =
        (e k*n k) * (if i = a then 1 else 0) by intro k; ring, Finset.sum_mul]
    have h₂ : (∑ k : Axis, n k * ((if a = k then 1 else 0) * (e i+n i))) = n a * (e i+n i) := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have h₃ : (∑ k : Axis, n k * (n a * (if i = k then 1 else 0))) = n a * n i := by
      simp_rw [show ∀ k, n k * (n a * (if i = k then 1 else 0)) =
        if i = k then n a*n k else 0 by intro k; split_ifs <;> simp [mul_comm]]
      simp
    rw [h₁, h₂, h₃]
  have hTrace : (∑ i : Axis, partialD (opticalColumn e a i) i n) = -4*n a := by
    simp only [opticalColumn_partial, ite_true, mul_one, Finset.sum_sub_distrib]
    rw [show (∑ i : Axis, e i * (if i = a then 1 else 0)) = e a by simp [mul_ite],
      show (∑ i : Axis, (if a = i then 1 else 0)*(e i+n i)) = e a+n a by simp [ite_mul],
      show (∑ _ : Axis, n a) = 3*n a by norm_num [Axis, Finset.sum_const]]
    ring
  have hRad : (∑ i : Axis, n i * ∑ k : Axis, n k * partialD (opticalColumn e a i) k n) = -2*n a := by
    simp_rw [hPart, mul_sub, Finset.sum_sub_distrib]
    let E := ∑ k : Axis, e k*n k
    have h₁ : (∑ i : Axis, n i * (E * (if i = a then 1 else 0))) = E*n a := by
      simp_rw [mul_left_comm (n _), ← Finset.mul_sum]
      simp
    have h₂ : (∑ i : Axis, n i * (n a*(e i+n i))) = n a*(E+1) := by
      simp_rw [show ∀ i, n i * (n a * (e i+n i)) = n a*(e i*n i+n i*n i) by intro i; ring]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hN]
    have h₃ : (∑ i : Axis, n i * (n a*n i)) = n a := by
      simp_rw [show ∀ i, n i * (n a*n i) = n a*(n i*n i) by intro i; ring]
      rw [← Finset.mul_sum, hN, mul_one]
    change (∑ i : Axis, n i * (E*(if i = a then 1 else 0))) -
      (∑ i : Axis, n i * (n a*(e i+n i))) - (∑ i : Axis, n i * (n a*n i)) = _
    rw [h₁, h₂, h₃]
    ring
  unfold flatFaceSphereDiv flatFaceSpherePartial
  rw [Finset.sum_sub_distrib, hTrace, hRad, opticalColumn_tangent e n hn]
  ring

private theorem opticalColumn_sphereDirectional (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (a b j : Axis) :
    (∑ i : Axis, opticalColumn e a i n *
      flatFaceSpherePartial (opticalColumn e b j) i n) =
      opticalAffine e n * (e a-n a) * (if j = b then 1 else 0) -
        opticalColumn e a b n * (e j+n j) - n b * opticalColumn e a j n := by
  have hN : (∑ i : Axis, opticalColumn e a i n * n i) = 0 := by
    simpa only [mul_comm] using opticalColumn_tangent e n hn a
  simp_rw [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hN, zero_mul, sub_zero]
  simp_rw [opticalColumn_partial, mul_sub, Finset.sum_sub_distrib]
  have h₁ : (∑ i : Axis, opticalColumn e a i n * (e i * if j = b then 1 else 0)) =
      opticalAffine e n * (e a-n a) * (if j = b then 1 else 0) := by
    simp_rw [← mul_assoc, mul_comm (opticalColumn e a _ n) (e _), ← Finset.sum_mul,
      opticalColumn_contract_affine e n he a]
  have h₂ : (∑ i : Axis, opticalColumn e a i n * ((if b = i then 1 else 0) * (e j+n j))) =
      opticalColumn e a b n * (e j+n j) := by
    simp only [← mul_assoc, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h₃ : (∑ i : Axis, opticalColumn e a i n * (n b * (if j = i then 1 else 0))) =
      n b * opticalColumn e a j n := by
    simp_rw [mul_left_comm (opticalColumn e a _ n), ← Finset.mul_sum]
    simp
  rw [h₁, h₂, h₃]
  ring

private theorem opticalColumn_eq_project_map (e n : Space3) (hn : ‖n‖ = 1) :
    (Matrix.of fun i a => opticalColumn e a i n) = Project n * opticalPlaneMap n e := by
  let s := opticalAffine e n
  have hA : opticalPlaneMap n e = s • (1 : Mat3) - vecMulVec e.ofLp n.ofLp := by
    unfold opticalPlaneMap s
    rw [opticalAffine_eq_sum]
    simp only [dotProduct, mul_comm (n _) (e _)]
  have hRow : n.ofLp ᵥ* opticalPlaneMap n e = n.ofLp := by
    rw [hA, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.vecMul_vecMulVec]
    have hs : (n.ofLp ⬝ᵥ e.ofLp) = s-1 := by
      change _ = opticalAffine e n - 1
      rw [opticalAffine_eq_sum]
      simp [dotProduct, mul_comm]
    rw [hs]
    funext i
    change s * n i - (s-1)*n i = n i
    ring
  rw [project_as_rank_one n hn, sub_mul, one_mul, vecMulVec_mul, hRow, hA]
  ext i a
  simp only [Matrix.of_apply, opticalColumn, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    vecMulVec_apply, s, smul_eq_mul]
  ring

private def opticalWeight (e : Space3) (m : ℕ) (x : Space3) : ℝ :=
  (opticalAffine e x/2)^m

private theorem opticalWeight_smooth (e : Space3) (m : ℕ) (q : WithTop ℕ∞) :
    ContDiff ℝ q (opticalWeight e m) :=
  ((opticalAffine_smooth e q).div_const 2).pow m

private theorem opticalWeight_partial (e n : Space3) (m : ℕ) (k : Axis) :
    partialD (opticalWeight e m) k n = (m : ℝ) * (opticalAffine e n/2)^(m-1) * (e k/2) := by
  have ha : HasFDerivAt (fun x => opticalAffine e x/2)
      ((2 : ℝ)⁻¹ • fderiv ℝ (opticalAffine e) n) n := by
    simpa only [div_eq_mul_inv] using
      (((opticalAffine_smooth e 1).differentiable one_ne_zero n).hasFDerivAt.mul_const (2 : ℝ)⁻¹)
  have hw := ha.pow m
  change HasFDerivAt (opticalWeight e m) _ n at hw
  rw [partialD, hw.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hk := opticalAffine_partial e n k
  unfold partialD at hk
  rw [hk]
  ring

private theorem opticalWeight_sphereDirectional (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (a : Axis) (m : ℕ) :
    (∑ i : Axis, opticalColumn e a i n * flatFaceSpherePartial (opticalWeight e m) i n) =
      (m : ℝ) * (e a-n a) * opticalWeight e m n := by
  have hN : (∑ i : Axis, opticalColumn e a i n * n i) = 0 := by
    simpa only [mul_comm] using opticalColumn_tangent e n hn a
  simp_rw [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hN, zero_mul, sub_zero]
  cases m with
  | zero => simp [opticalWeight, opticalWeight_partial]
  | succ m =>
    have hp (i : Axis) :
        opticalColumn e a i n * partialD (opticalWeight e (m+1)) i n =
          (((m : ℝ)+1)*(opticalAffine e n/2)^m/2) * (e i*opticalColumn e a i n) := by
      rw [opticalWeight_partial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hp, ← Finset.mul_sum, opticalColumn_contract_affine e n he a]
    simp only [opticalWeight, Nat.cast_succ, pow_succ]
    ring

private theorem opticalDivergence_columnPair (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (a b j : Axis) (m : ℕ) :
    flatFaceSphereDiv (fun i x => opticalWeight e m x * opticalColumn e b j x *
      opticalColumn e a i x) n =
      opticalWeight e m n * ((((m : ℝ)*(e a-n a)-2*n a) * opticalColumn e b j n) +
        opticalAffine e n * (e a-n a) * (if j = b then 1 else 0) -
        opticalColumn e a b n * (e j+n j) - n b*opticalColumn e a j n) := by
  have hW := (opticalWeight_smooth e m 1).differentiable one_ne_zero n
  have hV (a i : Axis) := (opticalColumn_smooth e a i 1).differentiable one_ne_zero n
  have hd := flatFaceSphereDiv_mul (hV a) (hW.mul (hV b j))
  change flatFaceSphereDiv (fun i x => opticalWeight e m x * opticalColumn e b j x *
    opticalColumn e a i x) n = opticalWeight e m n * opticalColumn e b j n *
      flatFaceSphereDiv (opticalColumn e a) n + ∑ i : Axis, opticalColumn e a i n *
      flatFaceSpherePartial (fun x => opticalWeight e m x * opticalColumn e b j x) i n at hd
  rw [hd, opticalColumn_div e n hn a]
  simp only [flatFaceSpherePartial_mul hW (hV b j), mul_add, Finset.sum_add_distrib]
  have hW₁ (i : Axis) :
      opticalColumn e a i n * (opticalWeight e m n * flatFaceSpherePartial (opticalColumn e b j) i n) =
        opticalWeight e m n * (opticalColumn e a i n * flatFaceSpherePartial (opticalColumn e b j) i n) := by ring
  have hW₂ (i : Axis) :
      opticalColumn e a i n * (opticalColumn e b j n * flatFaceSpherePartial (opticalWeight e m) i n) =
        opticalColumn e b j n * (opticalColumn e a i n * flatFaceSpherePartial (opticalWeight e m) i n) := by ring
  simp_rw [hW₁, hW₂, ← Finset.mul_sum,
    opticalColumn_sphereDirectional e n he hn a b j, opticalWeight_sphereDirectional e n he hn a m]
  ring

private theorem flatFaceSphereDiv_finsetSum {ι : Type*} (s : Finset ι)
    {v : ι → Vector3} {n : Space3} (hv : ∀ a ∈ s, ∀ i, DifferentiableAt ℝ (v a i) n) :
    flatFaceSphereDiv (fun i x => ∑ a ∈ s, v a i x) n =
      ∑ a ∈ s, flatFaceSphereDiv (v a) n := by
  have hD (i k : Axis) :
      partialD (fun x => ∑ a ∈ s, v a i x) k n = ∑ a ∈ s, partialD (v a i) k n := by
    exact partialD_sum s (fun a ha => hv a ha i) k
  simp only [flatFaceSphereDiv, flatFaceSpherePartial, hD]
  simp_rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
    · conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem flatFaceSphereDiv_const_mul {v : Vector3} {n : Space3}
    (z : ℝ) :
    flatFaceSphereDiv (fun i x => z * v i x) n = z * flatFaceSphereDiv v n := by
  have hD (i k : Axis) : partialD (fun x => z * v i x) k n = z * partialD (v i) k n :=
    congrFun (partialD_scale z (v i) k) n
  simp only [flatFaceSphereDiv, flatFaceSpherePartial, hD]
  simp only [show ∀ a b : ℝ, a*(z*b) = z*(a*b) by intro a b; ring, ← Finset.mul_sum, ← mul_sub]

private def opticalTensor (e : Space3) (Z : Mat3) (m : ℕ) (x : Space3) : Mat3 :=
  opticalWeight e m x • ((Matrix.of fun i a => opticalColumn e a i x) * Z *
    (Matrix.of fun i a => opticalColumn e a i x)ᵀ)

private def opticalQuadratic (Z : Mat3) (n : Space3) : ℝ :=
  ∑ a : Axis, ∑ b : Axis, Z a b * (n a * n b)

private def opticalFirst (e : Space3) (Z : Mat3) (m : ℕ) (j : Axis) (x : Space3) : ℝ :=
  ∑ a : Axis, ∑ b : Axis, (-(m+4 : ℝ)*Z a b) *
    ((opticalWeight e m x * x a) * opticalColumn e b j x)

private theorem opticalTensor_entry (e : Space3) (Z : Mat3) (m : ℕ) (i j : Axis) (x : Space3) :
    opticalTensor e Z m x i j = ∑ a : Axis, ∑ b : Axis, Z a b *
      (opticalWeight e m x * opticalColumn e b j x * opticalColumn e a i x) := by
  simp only [opticalTensor, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem opticalTensor_smooth (e : Space3) (Z : Mat3) (m : ℕ) (i j : Axis) :
    ContDiff ℝ 1 (fun x => opticalTensor e Z m x i j) := by
  simp_rw [opticalTensor_entry]
  exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    contDiff_const.mul (((opticalWeight_smooth e m 1).mul (opticalColumn_smooth e b j 1)).mul
      (opticalColumn_smooth e a i 1))

private theorem opticalFirst_smooth (e : Space3) (Z : Mat3) (m : ℕ) (j : Axis) :
    ContDiff ℝ 1 (opticalFirst e Z m j) :=
  ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    contDiff_const.mul (((opticalWeight_smooth e m 1).mul (coordinate_smooth a 1)).mul
      (opticalColumn_smooth e b j 1))

private theorem transverse_sum (e : Space3) (Z : Mat3) (hZ : e.ofLp ᵥ* Z = 0)
    (b : Axis) : (∑ a : Axis, Z a b * e a) = 0 := by
  simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply, mul_comm] using congrFun hZ b

private theorem symmetric_entry {Z : Mat3} (hZ : Zᵀ = Z) (a b : Axis) : Z b a = Z a b :=
  congrFun (congrFun hZ a) b

private theorem optical_symm_sum {Z : Mat3} (hZ : Zᵀ = Z) (f : Axis → Axis → ℝ) :
    (∑ a : Axis, ∑ b : Axis, Z a b * f b a) = ∑ a : Axis, ∑ b : Axis, Z a b * f a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [symmetric_entry hZ a b]

private theorem optical_sum_transverse {e : Space3} {Z : Mat3} (hZ : e.ofLp ᵥ* Z = 0)
    (f : Axis → ℝ) : (∑ a : Axis, ∑ b : Axis, Z a b * (e a * f b)) = 0 := by
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, transverse_sum e Z hZ, zero_mul, Finset.sum_const_zero]

private theorem optical_sum_diagonal {Z : Mat3} (f : Axis → ℝ) :
    (∑ a : Axis, ∑ b : Axis, Z a b * ((if a = b then 1 else 0) * f a)) =
      ∑ a : Axis, Z a a * f a := by
  simp [ite_mul, mul_ite]

private theorem optical_contract_column (e n : Space3) (Z : Mat3) (hS : Zᵀ = Z)
    (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) :
    (∑ a : Axis, ∑ b : Axis, Z a b * opticalColumn e b a n) = -opticalQuadratic Z n := by
  unfold opticalQuadratic
  simp only [opticalColumn, mul_sub, Finset.sum_sub_distrib]
  have hTrace : (∑ a : Axis, ∑ b : Axis, Z a b * (opticalAffine e n * if a = b then 1 else 0)) = 0 := by
    simp_rw [show ∀ z q : ℝ, z*(opticalAffine e n*q) = opticalAffine e n*(z*q) by
      intro z q; ring, ← Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change opticalAffine e n * Z.trace = 0
    rw [hTr, mul_zero]
  rw [hTrace]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [show (∑ a : Axis, ∑ b : Axis, Z a b * (n b * e a)) = 0 by
    simp_rw [mul_comm (n _) (e _)]
    exact optical_sum_transverse hZ (fun b => n b)]
  have hQ := optical_symm_sum hS (fun a b => n a * n b)
  rw [hQ]
  ring

private theorem opticalTensor_div (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (Z : Mat3) (hS : Zᵀ = Z)
    (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) (m : ℕ) (j : Axis) :
    flatFaceSphereDiv (fun i x => opticalTensor e Z m x i j) n =
      opticalFirst e Z m j n := by
  let w := opticalWeight e m n
  let u := opticalAffine e n
  let V (a i : Axis) := opticalColumn e a i n
  let K := ∑ a : Axis, ∑ b : Axis, Z a b * (n a * V b j)
  have hD (a b i : Axis) :
      DifferentiableAt ℝ (fun x => opticalWeight e m x * opticalColumn e b j x *
        opticalColumn e a i x) n :=
    (((opticalWeight_smooth e m 1).mul (opticalColumn_smooth e b j 1)).mul
      (opticalColumn_smooth e a i 1)).differentiable one_ne_zero n
  simp_rw [opticalTensor_entry]
  rw [flatFaceSphereDiv_finsetSum _ (fun a _ i => DifferentiableAt.fun_sum fun b _ =>
    (hD a b i).const_mul _)]
  simp_rw [flatFaceSphereDiv_finsetSum _ (fun b _ i => (hD _ b i).const_mul _),
    flatFaceSphereDiv_const_mul,
    opticalDivergence_columnPair e n he hn]
  suffices h : (∑ a : Axis, ∑ b : Axis, Z a b *
      ((((m : ℝ)*(e a-n a)-2*n a) * V b j) +
        u*(e a-n a)*(if j = b then 1 else 0) - V a b*(e j+n j) -
        n b*V a j)) = -(m+4 : ℝ)*K by
    change (∑ a : Axis, ∑ b : Axis, Z a b * (w *
      ((((m : ℝ)*(e a-n a)-2*n a) * V b j) +
        u*(e a-n a)*(if j = b then 1 else 0) - V a b*(e j+n j) -
        n b*V a j))) = _
    simp only [show ∀ z q : ℝ, z*(w*q) = w*(z*q) by intro z q; ring, ← Finset.mul_sum]
    rw [h]
    change w * (-(m+4 : ℝ)*K) = (∑ a : Axis, ∑ b : Axis,
      (-(m+4 : ℝ)*Z a b) * ((w*n a)*V b j))
    have hPull (a b : Axis) : (-(m+4 : ℝ)*Z a b) * ((w*n a)*V b j) =
        (w*-(m+4 : ℝ)) * (Z a b*(n a*V b j)) := by ring
    simp only [hPull, ← Finset.mul_sum]
    exact (mul_assoc _ _ _).symm
  have hBase (a b : Axis) :
      Z a b * (((m : ℝ)*(e a-n a)-2*n a) * V b j) =
        (m : ℝ)*(Z a b*(e a*V b j)) - ((m : ℝ)+2)*(Z a b*(n a*V b j)) := by ring
  have hDelta (a b : Axis) :
      Z a b * (u*(e a-n a)*(if j = b then 1 else 0)) =
        u*(Z a b*(e a*(if j = b then 1 else 0))) -
        u*(Z a b*(n a*(if j = b then 1 else 0))) := by ring
  have hTrace (a b : Axis) : Z a b * (V a b*(e j+n j)) =
      (e j+n j)*(Z a b*V a b) := by ring
  have hTerm : (∑ a : Axis, ∑ b : Axis, Z a b * (n a*(if j = b then 1 else 0))) =
      ∑ a : Axis, Z a j * n a := by
    simp [mul_ite]
  have hSplit (a b : Axis) :
      Z a b * ((((m : ℝ)*(e a-n a)-2*n a)*V b j) +
        u*(e a-n a)*(if j = b then 1 else 0) - V a b*(e j+n j)-n b*V a j) =
      (m : ℝ)*(Z a b*(e a*V b j)) - ((m : ℝ)+2)*(Z a b*(n a*V b j)) +
        (u*(Z a b*(e a*(if j = b then 1 else 0))) -
        u*(Z a b*(n a*(if j = b then 1 else 0)))) -
        (e j+n j)*(Z a b*V a b) - Z a b*(n b*V a j) := by
    rw [mul_sub, mul_sub, mul_add, hBase, hDelta, hTrace]
  simp only [hSplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    optical_sum_transverse hZ, hTerm]
  rw [optical_symm_sum hS (fun a b => V b a), optical_symm_sum hS (fun a b => n a*V b j)]
  change (m : ℝ)*0 - ((m : ℝ)+2)*K + (u*0 - u*(∑ a : Axis, Z a j*n a)) -
    (e j+n j)*(∑ a : Axis, ∑ b : Axis, Z a b*opticalColumn e b a n) - K = _
  rw [optical_contract_column e n Z hS hTr hZ]
  have hK : K = u*(∑ a : Axis, Z a j*n a) - (e j+n j)*opticalQuadratic Z n := by
    unfold K opticalQuadratic
    have hExpand (a b : Axis) :
        Z a b*(n a*V b j) = u*(Z a b*(n a*(if j = b then 1 else 0))) -
          (e j+n j)*(Z a b*(n a*n b)) := by
      simp only [V, u, opticalColumn]
      ring
    simp only [hExpand, Finset.sum_sub_distrib, ← Finset.mul_sum, hTerm]
  linear_combination hK

private theorem opticalDivergence_weightedCoordinate (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (m : ℕ) (a b : Axis) :
    flatFaceSphereDiv (fun i x => (opticalWeight e m x * x a) * opticalColumn e b i x) n =
      opticalWeight e m n * (n a * ((m : ℝ)*(e b-n b)-2*n b) + opticalColumn e b a n) := by
  have hD := flatFaceSphereDiv_mul
    (fun i => (opticalColumn_smooth e b i 1).differentiable one_ne_zero n)
    (((opticalWeight_smooth e m 1).mul (coordinate_smooth a 1)).differentiable one_ne_zero n)
  have hTan : (∑ i : Axis, opticalColumn e b i n * n i) = 0 := by
    simpa only [mul_comm] using opticalColumn_tangent e n hn b
  have hCoord : (∑ i : Axis, opticalColumn e b i n *
      flatFaceSpherePartial (fun x => x a) i n) = opticalColumn e b a n := by
    simp_rw [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [hTan, zero_mul, sub_zero]
    simp [coordinate_partial, mul_ite]
  rw [hD, opticalColumn_div e n hn b]
  simp only [flatFaceSpherePartial_mul
    ((opticalWeight_smooth e m 1).differentiable one_ne_zero n)
    ((coordinate_smooth a 1).differentiable one_ne_zero n), mul_add, Finset.sum_add_distrib]
  simp_rw [show ∀ z q : ℝ, z*(opticalWeight e m n*q) = opticalWeight e m n*(z*q) by
    intro z q; ring, show ∀ z q : ℝ, z*(n a*q) = n a*(z*q) by intro z q; ring,
    ← Finset.mul_sum, hCoord, opticalWeight_sphereDirectional e n he hn b m]
  ring

private theorem opticalFirst_div (e n : Space3) (he : ‖e‖ = 1)
    (hn : ‖n‖ = 1) (Z : Mat3) (hS : Zᵀ = Z)
    (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) (m : ℕ) :
    flatFaceSphereDiv (opticalFirst e Z m) n =
      ((m : ℝ)+4)*((m : ℝ)+3) * opticalWeight e m n * opticalQuadratic Z n := by
  have hD (a b i : Axis) :
      DifferentiableAt ℝ (fun x => (opticalWeight e m x * x a) * opticalColumn e b i x) n :=
    (((opticalWeight_smooth e m 1).mul (coordinate_smooth a 1)).mul
      (opticalColumn_smooth e b i 1)).differentiable one_ne_zero n
  unfold opticalFirst
  rw [flatFaceSphereDiv_finsetSum _ (fun a _ i => DifferentiableAt.fun_sum fun b _ =>
    (hD a b i).const_mul _)]
  simp_rw [flatFaceSphereDiv_finsetSum _ (fun b _ i => (hD _ b i).const_mul _),
    flatFaceSphereDiv_const_mul, opticalDivergence_weightedCoordinate e n he hn m]
  have hPull (a b : Axis) :
      (-(m+4 : ℝ)*Z a b)*(opticalWeight e m n *
        (n a*((m : ℝ)*(e b-n b)-2*n b)+opticalColumn e b a n)) =
      (-(m+4 : ℝ)*opticalWeight e m n) *
        ((m : ℝ)*(Z a b*(n a*e b))-((m : ℝ)+2)*(Z a b*(n a*n b))+
          Z a b*opticalColumn e b a n) := by ring
  simp_rw [hPull, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [optical_symm_sum hS (fun a b => n b*e a),
    show (∑ a : Axis, ∑ b : Axis, Z a b*(n b*e a)) = 0 by
      simp only [mul_comm (n _) (e _)]
      exact optical_sum_transverse hZ (fun b => n b),
    optical_contract_column e n Z hS hTr hZ]
  change (-(m+4 : ℝ)*opticalWeight e m n) *
    ((m : ℝ)*0-((m : ℝ)+2)*opticalQuadratic Z n + -opticalQuadratic Z n) = _
  ring

private theorem opticalFirst_tangent (e n : Space3) (hn : ‖n‖ = 1)
    (Z : Mat3) (m : ℕ) :
    (∑ j : Axis, n j * opticalFirst e Z m j n) = 0 := by
  unfold opticalFirst
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  have hFactor (j : Axis) : n j * ((-(m+4 : ℝ)*Z a b) *
      ((opticalWeight e m n*n a)*opticalColumn e b j n)) =
      ((-(m+4 : ℝ)*Z a b)*(opticalWeight e m n*n a)) * (n j*opticalColumn e b j n) := by ring
  simp_rw [hFactor, ← Finset.mul_sum, opticalColumn_tangent e n hn b, mul_zero]

private theorem opticalTensor_tangent (e n : Space3) (hn : ‖n‖ = 1)
    (Z : Mat3) (m : ℕ) :
    n.ofLp ᵥ* opticalTensor e Z m n = 0 := by
  let V : Mat3 := Matrix.of fun i a => opticalColumn e a i n
  have hV : n.ofLp ᵥ* V = 0 := by
    funext a
    exact opticalColumn_tangent e n hn a
  change n.ofLp ᵥ* (opticalWeight e m n • (V*Z*Vᵀ)) = 0
  rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hV]
  simp

private theorem opticalTensor_symm (e n : Space3) (Z : Mat3) (hS : Zᵀ = Z) (m : ℕ) :
    (opticalTensor e Z m n)ᵀ = opticalTensor e Z m n := by
  simp [opticalTensor, transpose_mul, hS, Matrix.mul_assoc]

private theorem opticalColumn_gram (e n : Space3) (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    let V : Mat3 := Matrix.of fun i a => opticalColumn e a i n
    let u := opticalAffine e n
    Vᵀ*V = u^2 • (1 : Mat3) - u • (vecMulVec n.ofLp e.ofLp + vecMulVec e.ofLp n.ofLp) := by
  intro V u
  have he' : (∑ i : Axis, e i*e i) = 1 := by
    simpa only [pow_two, he, one_mul] using (EuclideanSpace.real_norm_sq_eq e).symm
  have hn' : (∑ i : Axis, n i*n i) = 1 := by
    simpa only [pow_two, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq n).symm
  have hW : (∑ i : Axis, (e i+n i)*(e i+n i)) = 2*u := by
    simp_rw [show ∀ i : Axis, (e i+n i)*(e i+n i) = e i*e i+n i*n i+2*(e i*n i) by
      intro i; ring, Finset.sum_add_distrib, ← Finset.mul_sum, he', hn']
    dsimp only [u]
    rw [opticalAffine_eq_sum]
    ring
  ext a b
  change (∑ i : Axis, opticalColumn e a i n * opticalColumn e b i n) = _
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
  have hP (i : Axis) : opticalColumn e a i n * opticalColumn e b i n =
       u^2*((if i = a then 1 else 0)*(if i = b then 1 else 0)) -
       (u*n b)*((if i = a then 1 else 0)*(e i+n i)) -
       (u*n a)*((if i = b then 1 else 0)*(e i+n i)) +
       (n a*n b)*((e i+n i)*(e i+n i)) := by simp only [u, opticalColumn]; ring
  simp_rw [hP, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hW]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem opticalTensor_trace (e n : Space3) (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (Z : Mat3) (hS : Zᵀ = Z) (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) (m : ℕ) :
    (opticalTensor e Z m n).trace = 0 := by
  let V : Mat3 := Matrix.of fun i a => opticalColumn e a i n
  let u := opticalAffine e n
  have hZe : Z *ᵥ e.ofLp = 0 := by
    rw [← hS, ← Matrix.vecMul_transpose]
    exact hZ
  change (opticalWeight e m n • (V*Z*Vᵀ)).trace = 0
  rw [trace_smul, trace_mul_cycle, opticalColumn_gram e n he hn]
  simp only [sub_mul, Matrix.smul_mul, one_mul, add_mul, trace_sub, trace_smul,
    vecMulVec_mul, hZ, vecMulVec_zero, hTr, smul_zero, zero_add, zero_sub]
  rw [trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, hZe]
  simp

/-- Two angular divergences of the weighted optical tensor give the
zonal moment against the quadratic form of the momentum tensor. -/
theorem opticalHessian_solid_moment {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {e : Space3} (he : ‖e‖ = 1) {Z : Mat3} (hS : Zᵀ = Z)
    (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) (m : ℕ) :
    (∫ n : Angle, dot3 (opticalTensor e Z m n.val) (sphereHess Y n.val) ∂solid) =
      ((m : ℝ)+4)*((m : ℝ)+3) *
        (∫ n : Angle, opticalWeight e m n.val * opticalQuadratic Z n.val * Y n.val ∂solid) := by
  let hN (n : Angle) := mem_sphere_zero_iff_norm.mp n.property
  rw [tensorHessian_solid_adjoint hY (opticalTensor_smooth e Z m) (opticalFirst_smooth e Z m)
    (fun n => opticalTensor_symm e n.val Z hS m)
    (fun n => opticalTensor_trace e n.val he (hN n) Z hS hTr hZ m)
    (fun n => opticalTensor_tangent e n.val (hN n) Z m)
    (fun n => opticalFirst_tangent e n.val (hN n) Z m)
    (fun n j => opticalTensor_div e n.val he (hN n) Z hS hTr hZ m j),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun n => by
    dsimp only
    rw [opticalFirst_div e n.val he (hN n) Z hS hTr hZ m]
    ring)

end QG.Scalar.Measurements.Area.Cone
