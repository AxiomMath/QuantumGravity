import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereTensorDiv
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereVector

/-! Double angular divergence at the pole of the conformal chart. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex angular)
open QG.Scalar.Geometry.ADM (d4_comm_at d4_smooth_at)
open QG.Scalar.Geometry.Gauge (d4_mul)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private sphereFactor sphere_diff dconst dadd dneg from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private seedMasterSphere_evenTensor seedMasterSphere_evenBlock seedMasterSphere_oddTensor_pair
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation
open private seedMasterSphere_evenTensor_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereTensorDiv
open private seedMasterSphere_vector_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereVector
open private d4_sub' from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1150000

private theorem seedMasterSphere_tensor_smooth (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ContDiffAt ℝ 2 (seedMasterSphereTensor H j O 2 2) p ∧
      ContDiffAt ℝ 2 (seedMasterSphereTensor H j O 2 3) p := by
  have hC := seedMasterSphere_evenTensor_smooth H j O 2 2 p
  have hS := seedMasterSphere_evenTensor_smooth H j O 2 3 p
  by_cases h : j.type = .odd
  · obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddTensor_pair H h O
    rw [h₂,h₃]
    exact ⟨contDiffAt_const.mul hS,contDiffAt_const.mul hC⟩
  · have hB : seedMasterSphereTensor H j O = seedMasterSphere_evenTensor H j O := by
      unfold seedMasterSphereTensor seedMasterSphere_evenTensor seedMasterSphere_evenBlock
      congr 1
      funext n
      simp [seedMasterSphereBlock,h]
    rw [hB]
    exact ⟨hC,hS⟩

/-- The trace-free tensor has double divergence equal to the scalar
harmonic times the product of the two angular eigenvalues in even parity,
and zero in odd parity. -/
theorem seedMasterSphere_tensor_doubleDiv_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let C := seedMasterSphereTensor H j O 2 2
    let S := seedMasterSphereTensor H j O 2 3
    d4 (d4 C 2) 2 p - d4 (d4 C 3) 3 p + 2 * d4 (d4 S 3) 2 p =
      if j.type = .odd then 0 else 16 * angular j * (angular j - 2) * seedMasterSphereScalar H j O p := by
  intro p C S
  let F := seedMasterSphereVector H j O
  let A (q : Four) := -(sphereFactor q * (angular j - 2))
  have hDiv₂ : (fun q => d4 C 2 q + d4 S 3 q) = fun q => A q * F 2 q := by
    funext q
    exact (seedMasterSphere_tensor_div H j O q).1
  have hDiv₃ : (fun q => d4 S 2 q - d4 C 3 q) = fun q => A q * F 3 q := by
    funext q
    exact (seedMasterSphere_tensor_div H j O q).2
  obtain ⟨hC,hS⟩ := seedMasterSphere_tensor_smooth H j O p
  obtain ⟨hF₂,hF₃⟩ := seedMasterSphere_vector_smooth H j O p
  obtain ⟨hFactor,hdFactor⟩ := flatRicci_sphereFactor_atPole u r
  have hA : DifferentiableAt ℝ A p := ((sphere_diff p).mul_const _).neg
  have hA₁ (i : Index) : d4 A i p = 0 := by
    unfold A
    rw [dneg,d4_mul (sphere_diff p) (differentiableAt_const _) i,hdFactor i,dconst,
      zero_mul,mul_zero,add_zero,neg_zero]
  have hA₀ : A p = -(4 * (angular j - 2)) := by
    change -(sphereFactor p * (angular j - 2)) = _
    exact congrArg (fun t => -(t * (angular j - 2))) hFactor
  calc
    _ = d4 (fun q => d4 C 2 q + d4 S 3 q) 2 p + d4 (fun q => d4 S 2 q - d4 C 3 q) 3 p := by
      rw [dadd (d4_smooth_at hC 2).differentiableAt_one (d4_smooth_at hS 3).differentiableAt_one 2,
        d4_sub' (d4_smooth_at hS 2).differentiableAt_one (d4_smooth_at hC 3).differentiableAt_one 3,
        d4_comm_at hS 2 3]
      ring
    _ = -(4 * (angular j - 2)) * (d4 (F 2) 2 p + d4 (F 3) 3 p) := by
      rw [hDiv₂,hDiv₃,d4_mul hA (hF₂.differentiableAt two_ne_zero),
        d4_mul hA (hF₃.differentiableAt two_ne_zero),hA₁,hA₁,hA₀]
      ring
    _ = _ := by
      rw [seedMasterSphere_vector_div_atPole H j O u r]
      split_ifs <;> ring

end QG.Scalar.Laboratory
