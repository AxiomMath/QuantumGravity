import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation

/-! Angular divergence and curl of the physical shift in the conformal chart. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex angular)
open QG.Scalar.Geometry.ADM (d4_comm_at d4_smooth_at)
open QG.Scalar.Geometry.Gauge (d4_mul)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private sphereFactor sphere_diff dconst from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private seedMasterSphere_scalar_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
open private seedMasterSphere_oddVector_pair from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation
open private frameMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
open private d4_sub' from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem seedMasterSphere_scale_d4 (a : ℝ) {f : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (i : Index) :
    d4 (fun q => a * f q) i p = a * d4 f i p := by
  rw [d4_mul (differentiableAt_const a) hf, dconst, zero_mul, zero_add]

private theorem seedMasterSphere_evenVector (H : Harmonics) {j : ModeIndex}
    (hj : j.type ≠ .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) (i : Index) :
    seedMasterSphereVector H j O i = d4 (seedMasterSphereScalar H j O) i := by
  funext q
  rw [seedMasterSphereVector, ite_eq_right hj, seedMasterSphere_gradient]

private theorem seedMasterSphere_vector_smooth (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ContDiffAt ℝ 2 (seedMasterSphereVector H j O 2) p ∧
      ContDiffAt ℝ 2 (seedMasterSphereVector H j O 3) p := by
  have hS := (seedMasterSphere_scalar_smooth H j O).contDiffAt (x := p)
  have hD (i : Index) : ContDiffAt ℝ 2 (d4 (seedMasterSphereScalar H j O) i) p :=
    (hS.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  by_cases h : j.type = .odd
  · obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    rw [h₂,h₃]
    exact ⟨contDiffAt_const.mul (hD 3),contDiffAt_const.mul (hD 2)⟩
  · rw [seedMasterSphere_evenVector H h O, seedMasterSphere_evenVector H h O]
    exact ⟨hD 2,hD 3⟩

/-- The longitudinal shift has the scalar eigenvalue as its conformal
divergence, while the odd shift has zero divergence. -/
theorem seedMasterSphere_vector_div (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    let F := seedMasterSphereVector H j O
    d4 (F 2) 2 p + d4 (F 3) 3 p =
      if j.type = .odd then 0 else
        -(sphereFactor p * angular j) * seedMasterSphereScalar H j O p := by
  dsimp only
  by_cases h : j.type = .odd
  · obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    have hS : ContDiffAt ℝ 2 (seedMasterSphereScalar H j O) p :=
      (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
    rw [h₂,h₃,ite_eq_left h]
    simp only [seedMasterSphere_scale_d4 _ (d4_smooth_at hS _).differentiableAt_one]
    rw [d4_comm_at hS 2 3]
    ring
  · rw [seedMasterSphere_evenVector H h O, seedMasterSphere_evenVector H h O, ite_eq_right h]
    exact seedMasterSphere_laplacian H j O p

theorem seedMasterSphere_vector_div_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let F := seedMasterSphereVector H j O
    d4 (F 2) 2 p + d4 (F 3) 3 p =
      if j.type = .odd then 0 else -4 * angular j * seedMasterSphereScalar H j O p := by
  have h := seedMasterSphere_vector_div H j O (facePastArealPole u r)
  rw [(flatRicci_sphereFactor_atPole u r).1] at h
  simpa only [neg_mul] using h

private theorem seedMasterSphere_oddVector_curl (H : Harmonics) {j : ModeIndex}
    (hj : j.type = .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let F := seedMasterSphereVector H j O
    (fun p => d4 (F 3) 2 p - d4 (F 2) 3 p) =
      (fun p => (frameMatrix O).det * (sphereFactor p * angular j) * seedMasterSphereScalar H j O p) := by
  intro F
  funext p
  obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H hj O
  have hS : ContDiffAt ℝ 2 (seedMasterSphereScalar H j O) p :=
    (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
  dsimp only [F]
  rw [h₂,h₃]
  simp only [seedMasterSphere_scale_d4 _ (d4_smooth_at hS _).differentiableAt_one]
  linear_combination -(frameMatrix O).det * seedMasterSphere_laplacian H j O p

/-- The curl of the angular curl is zero for a gradient and the angular
eigenvalue times the odd covector for the coexact mode. -/
theorem seedMasterSphere_vector_curlCurl_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let F := seedMasterSphereVector H j O
    (d4 (d4 (F 3) 2) 3 p - d4 (d4 (F 2) 3) 3 p =
      if j.type = .odd then 4 * angular j * F 2 p else 0) ∧
    (d4 (d4 (F 2) 3) 2 p - d4 (d4 (F 3) 2) 2 p =
      if j.type = .odd then 4 * angular j * F 3 p else 0) := by
  intro p F
  obtain ⟨hF₂,hF₃⟩ := seedMasterSphere_vector_smooth H j O p
  have hF₁ := (d4_smooth_at hF₂ 3).differentiableAt_one
  have hF₂' := (d4_smooth_at hF₃ 2).differentiableAt_one
  have hCut (i : Index) : d4 (fun q => d4 (F 3) 2 q - d4 (F 2) 3 q) i p =
      d4 (d4 (F 3) 2) i p - d4 (d4 (F 2) 3) i p := d4_sub' hF₂' hF₁ i
  have hRev : d4 (d4 (F 2) 3) 2 p - d4 (d4 (F 3) 2) 2 p =
      -d4 (fun q => d4 (F 3) 2 q - d4 (F 2) 3 q) 2 p := by rw [hCut]; ring
  rw [← hCut 3,hRev]
  by_cases h : j.type = .odd
  · have hCurl := seedMasterSphere_oddVector_curl H h O
    change (fun q => d4 (F 3) 2 q - d4 (F 2) 3 q) = _ at hCurl
    have hSmooth := (seedMasterSphere_scalar_smooth H j O).differentiable (by norm_num) p
    have hCoeff : DifferentiableAt ℝ (fun q => (frameMatrix O).det * (sphereFactor q * angular j)) p :=
      ((sphere_diff p).mul_const _).const_mul _
    obtain ⟨hFactor,hdFactor⟩ := flatRicci_sphereFactor_atPole u r
    have hCoeffD (i : Index) : d4 (fun q => (frameMatrix O).det * (sphereFactor q * angular j)) i p = 0 := by
      rw [seedMasterSphere_scale_d4 _ ((sphere_diff p).mul_const _) i,
        d4_mul (sphere_diff p) (differentiableAt_const _) i, hdFactor i,dconst,zero_mul,mul_zero,add_zero,mul_zero]
    obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    change F 2 = _ at h₂
    change F 3 = _ at h₃
    rw [hCurl,h₂,h₃]
    have hpFactor : sphereFactor p = 4 := hFactor
    simp only [ite_eq_left h,d4_mul hCoeff hSmooth,hCoeffD,hpFactor,zero_mul,zero_add]
    constructor <;> ring
  · have hS (q : Four) : ContDiffAt ℝ 2 (seedMasterSphereScalar H j O) q :=
      (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
    have hZero : (fun q => d4 (F 3) 2 q - d4 (F 2) 3 q) = fun _ => 0 := by
      dsimp only [F]
      rw [seedMasterSphere_evenVector H h O,seedMasterSphere_evenVector H h O]
      funext q
      rw [d4_comm_at (hS q) 3 2,sub_self]
    simp only [hZero, dconst, neg_zero, ite_eq_right h, and_self]

end QG.Scalar.Laboratory
