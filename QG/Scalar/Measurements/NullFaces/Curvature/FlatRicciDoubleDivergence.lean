import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart

/-! The second angular divergence at the stereographic pole. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers Matrix
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereoTangent stereo_norm sphereFactor sphereFactor_pos
  sphere_diff sphere_d4 sphereLogSlope stereographicDenominator pole_coords dadd dconst df4
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private flatFaceSpherePartial_coordinate from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private project_transpose project_as_rank_one normal_dot_normal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The first divergence of a tangential trace-free tensor has zero
normal component. -/
theorem flatRicci_tensorDiv_normal (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3}
    (hTF : ∀ n : Space3, ‖n‖ = 1 → TTproject n (B n) = B n)
    (hDiff : ∀ i j, DifferentiableAt ℝ (fun n => B n i j) (O (stereo p))) :
    let n := O (stereo p)
    (∑ i : Axis, n i * flatFaceSphereTensorDiv B i n) = 0 := by
  intro n
  let N (q : Four) := O (stereo q)
  let V (y : Space3) : Space3 := WithLp.toLp 2 (B y *ᵥ fun k => y k)
  have hn (q : Four) : ‖N q‖ = 1 := by simpa only [N,LinearIsometryEquiv.norm_map] using stereo_norm q
  have hV₀ (q : Four) : V (N q) = 0 := by
    have h := ttproject_mul_normal (N q) (hn q) (B (N q))
    rw [hTF (N q) (hn q)] at h
    exact WithLp.ofLp_injective 2 h
  have hcoord (k : Axis) : DifferentiableAt ℝ (fun y : Space3 => y k) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hV : DifferentiableAt ℝ V n := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp n
    refine differentiableAt_pi.mpr fun i => ?_
    change DifferentiableAt ℝ (fun y : Space3 => ∑ k : Axis, B y i k * y k) n
    exact DifferentiableAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hDiff i k).fun_mul (hcoord k)
  have h0 : flatFaceSphereDiv (fun i y => V y i) n = 0 := by
    have hOrth : ⟪n,V n⟫_ℝ = 0 := by rw [hV₀ p,inner_zero_right]
    have h := flatRicciSphereDiv_of_stereo p O hV hOrth
    change sphereFactor p * flatFaceSphereDiv (fun i y => V y i) n =
      d4 (fun q => ⟪V (N q),O (stereoTangent 2 q)⟫_ℝ) 2 p +
      d4 (fun q => ⟪V (N q),O (stereoTangent 3 q)⟫_ℝ) 3 p at h
    simp only [hV₀,inner_zero_left,dconst,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (sphereFactor_pos p).ne'
  have hPartial (i : Axis) :
      flatFaceSpherePartial (fun y => V y i) i n =
        ∑ k : Axis, (B n i k * (kr k i - n i * n k) +
          n k * flatFaceSpherePartial (fun y => B y i k) i n) := by
    let F (k : Axis) (y : Space3) := B y i k * y k
    have hD := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hDiff i k).fun_mul (hcoord k)).hasFDerivAt).fderiv
    have hSum : flatFaceSpherePartial (fun y => V y i) i n =
        ∑ k : Axis, flatFaceSpherePartial (F k) i n := by
      simp_rw [flatFaceSpherePartial_apply_screen]
      change fderiv ℝ (fun y => ∑ k : Axis, F k y) n _ = _
      rw [hD,_root_.sum_apply]
    rw [hSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change flatFaceSpherePartial (fun y => B y i k * y k) i n = _
    rw [flatFaceSpherePartial_mul (hDiff i k) (hcoord k),flatFaceSpherePartial_coordinate]
  have hvn : V n = 0 := hV₀ p
  simp only [flatFaceSphereDiv,hvn,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,hPartial,
    Finset.sum_add_distrib] at h0
  have hTrace (i : Axis) :
      (∑ k : Axis, B n i k * (kr k i - n i * n k)) = B n i i := by
    have hVn := congrArg (fun z : Space3 => z i) hvn
    change (∑ k : Axis, B n i k * n k) = 0 at hVn
    simp only [mul_sub,Finset.sum_sub_distrib,kr,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [show (∑ k : Axis, B n i k * (n i * n k)) =
      n i * (∑ k : Axis, B n i k * n k) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring]
    rw [hVn,mul_zero,sub_zero]
  have hTr : (∑ i : Axis, B n i i) = 0 := by
    have h := ttproject_trace n (hn p) (B n)
    rw [hTF n (hn p)] at h
    exact h
  simp only [hTrace,hTr,zero_add] at h0
  rw [Finset.sum_comm] at h0
  have hNormal (k : Axis) : (∑ i : Axis, n i * B n i k) = 0 := by
    have hProject := project_mul_ttproject n (hn p) (B n)
    rw [hTF n (hn p)] at hProject
    have hN : (fun i : Axis => n i) ᵥ* Project n = 0 := by
      rw [← Matrix.mulVec_transpose,show (Project n)ᵀ = Project n from project_transpose n (hn p),
        project_as_rank_one n (hn p)]
      simp [Matrix.sub_mulVec,Matrix.one_mulVec,vecMulVec_mulVec,normal_dot_normal n (hn p)]
    have h := calc
      (fun i : Axis => n i) ᵥ* B n = (fun i : Axis => n i) ᵥ* (Project n * B n) := by rw [hProject]
      _ = 0 := by rw [← Matrix.vecMul_vecMul,hN,Matrix.zero_vecMul]
    exact congrFun h k

  change (∑ i : Axis, n i * ((∑ k : Axis, flatFaceSpherePartial (fun y => B y k i) k n) -
    2 * ∑ k : Axis, n k * B n k i)) = 0
  simpa only [hNormal,mul_zero,sub_zero,Finset.mul_sum] using h0

private theorem flatRicci_sphereFactor_atPole (u r : ℝ) :
    let p := facePastArealPole u r
    sphereFactor p = 4 ∧ ∀ i, d4 sphereFactor i p = 0 := by
  intro p
  obtain ⟨_,_,hx,hy⟩ := pole_coords u r
  have hSphere : sphereFactor p = 4 := by simp [p,sphereFactor,stereographicDenominator,hx,hy]
  have hLog₂ : sphereLogSlope 2 p = 0 := by simp [p,sphereLogSlope,hx]
  have hLog₃ : sphereLogSlope 3 p = 0 := by simp [p,sphereLogSlope,hy]
  refine ⟨hSphere,fun i => ?_⟩
  rw [sphere_d4,hLog₂,hLog₃]
  fin_cases i <;> simp

/-- Double divergence of a tangential symmetric trace-free angular block
as the two coordinate divergences at the stereographic pole. -/
theorem flatRicci_doubleDiv_atPole (u r : ℝ) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {B : Space3 → Mat3}
    (hTF : ∀ n : Space3, ‖n‖ = 1 → TTproject n (B n) = B n)
    (hSym : ∀ n : Space3, ‖n‖ = 1 → (B n)ᵀ = B n)
    (hDiff : ∀ n : Space3, ‖n‖ = 1 → ∀ i j, ContDiffAt ℝ 2 (fun y => B y i j) n)
    (hD : ∀ i, DifferentiableAt ℝ (flatFaceSphereTensorDiv B i) (O (stereo (facePastArealPole u r))))
    (hC : ∀ i j, ContDiffAt ℝ 2 (flatRicciTensorChart O B i j) (facePastArealPole u r)) :
    let p := facePastArealPole u r
    let C := flatRicciTensorChart O B
    16 * flatFaceSphereDiv (flatFaceSphereTensorDiv B) (O (stereo p)) =
      d4 (d4 (C 2 2) 2) 2 p + d4 (d4 (C 3 2) 3) 2 p +
      (d4 (d4 (C 2 3) 2) 3 p + d4 (d4 (C 3 3) 3) 3 p) := by
  intro p C
  let N (q : Four) := O (stereo q)
  let V (n : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => flatFaceSphereTensorDiv B i n)
  let W (i : Index) (q : Four) := ⟪V (N q),O (stereoTangent i q)⟫_ℝ
  let S (i : Index) (q : Four) := d4 (C 2 i) 2 q + d4 (C 3 i) 3 q
  have hn (q : Four) : ‖N q‖ = 1 := by simpa only [N,LinearIsometryEquiv.norm_map] using stereo_norm q
  have hV : DifferentiableAt ℝ V (N p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp (N p)
      (differentiableAt_pi.mpr hD)
  have hVN : ⟪N p,V (N p)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simpa only [star_trivial,V,mul_comm] using
      flatRicci_tensorDiv_normal p O hTF (fun i j => (hDiff _ (hn p) i j).differentiableAt two_ne_zero)
  have hdiv := flatRicciSphereDiv_of_stereo p O hV hVN
  change sphereFactor p * flatFaceSphereDiv (flatFaceSphereTensorDiv B) (N p) =
    d4 (W 2) 2 p + d4 (W 3) 3 p at hdiv
  have he (i : Index) (hi : i = 2 ∨ i = 3) : W i = fun q => S i q / sphereFactor q := by
    funext q
    apply (eq_div_iff (sphereFactor_pos q).ne').2
    rw [mul_comm]
    have h := flatRicci_cartesianTensorDiv_of_stereo q O (hTF _ (hn q)) (hSym _ (hn q))
      (fun a b => (hDiff _ (hn q) a b).differentiableAt two_ne_zero) i hi
    change sphereFactor q * ⟪V (N q),O (stereoTangent i q)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simpa only [star_trivial] using h
  obtain ⟨hF,hF'⟩ := flatRicci_sphereFactor_atPole u r
  have hS (i j : Index) : DifferentiableAt ℝ (d4 (C i j) i) p :=
    (((hC i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hDeriv (i : Index) (hi : i = 2 ∨ i = 3) :
      d4 (W i) i p = (d4 (d4 (C 2 i) 2) i p + d4 (d4 (C 3 i) 3) i p)/4 := by
    rw [he i hi]
    have hs : DifferentiableAt ℝ (S i) p := (hS 2 i).add (hS 3 i)
    have hsq : DifferentiableAt ℝ (fun q : Four => S i q / sphereFactor q) p :=
      by
        simp only [div_eq_mul_inv]
        change DifferentiableAt ℝ (fun q => S i q * (sphereFactor⁻¹) q) p
        exact hs.fun_mul ((sphere_diff p).inv (sphereFactor_pos p).ne')
    have hs₁ := df4 (i := i) hs
    have hf₁ := df4 (i := i) (sphere_diff p)
    have h₀ : sphereFactor (p + (0:ℝ) • unit4 i) ≠ 0 := (sphereFactor_pos _).ne'
    have hd := (df4 (i := i) hsq).unique (hs₁.div hf₁ h₀)
    simp only [zero_smul,add_zero] at hd
    rw [hd,show sphereFactor p = 4 from hF,show d4 sphereFactor i p = 0 from hF' i]
    simp only [mul_zero,sub_zero]
    rw [show d4 (S i) i p = _ from dadd (hS 2 i) (hS 3 i) i]
    ring
  rw [hF,hDeriv 2 (Or.inl rfl),hDeriv 3 (Or.inr rfl)] at hdiv
  linarith

end QG.Scalar.Laboratory
