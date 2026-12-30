import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets

/-! First divergence of the angular trace-free tensor in the conformal chart. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Harmonics ModeIndex angular sphereGradient sphereHess)
open QG.Scalar.Geometry.Gauge (d4_mul)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stereo stereoTangent sphereFactor dconst dneg
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private seedMasterSphere_norm seedMasterSphere_scalar_smooth
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
open private seedMasterSphere_evenBlock seedMasterSphere_evenTensor seedMasterSphere_evenBlock_properties
  seedMasterSphere_evenTensor_trace seedMasterSphere_evenTensor_symm seedMasterSphere_oddVector_pair
  seedMasterSphere_oddTensor_pair from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation
open private frameMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
open private flatFaceHessPoly flatFaceHessPoly_eq flatFaceHessPoly_entries_smooth flatFaceHessPoly_div
  flatFaceSpherePartial_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private metric_hess_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
open private flatRicci_chartCut_contDiffAt flatRicci_chartTangent_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem seedMasterSphere_d4_scale (a : ℝ) {f : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (i : Index) :
    d4 (fun q => a * f q) i p = a * d4 f i p := by
  rw [d4_mul (differentiableAt_const a) hf, dconst, zero_mul, zero_add]

private theorem seedMasterSphere_evenTensor_smooth (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (i b : Index) (p : Four) :
    ContDiffAt ℝ 2 (seedMasterSphere_evenTensor H j O i b) p := by
  have hT (i : Index) (k : Axis) :
      ContDiffAt ℝ 2 (fun q => O (stereoTangent i q) k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp p (flatRicci_chartTangent_contDiffAt O i p)
  have hn : O (stereo p) ≠ 0 := norm_ne_zero_iff.mp ((seedMasterSphere_norm O p).trans_ne one_ne_zero)
  have hY : ContDiff ℝ ∞ (H.atMode j) := contDiff_infty.mpr (H.smooth j.degree j.component)
  have hB (k l : Axis) :
      ContDiffAt ℝ 2 (fun q => seedMasterSphere_evenBlock H j (O (stereo q)) k l) p := by
    simp only [seedMasterSphere_evenBlock, Matrix.smul_apply, smul_eq_mul]
    have hN : ContDiffAt ℝ 2 (fun q => O (stereo q)) p := (flatRicci_chartCut_contDiffAt O p).snd
    have hH : ContDiffAt ℝ 2 (fun n => sphereHess (H.atMode j) n k l) (O (stereo p)) :=
      (metric_hess_contDiffAt hY hn k l).of_le (by simp)
    simpa only [Function.comp_def] using (contDiffAt_const (c := (2 : ℝ))).mul (hH.comp p hN)
  unfold seedMasterSphere_evenTensor flatRicciTensorChart
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ((hT i k).mul (hB k l)).mul (hT b l)

private theorem seedMasterSphere_evenTensor_div (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (i : Index) (hi : i = 2 ∨ i = 3) (p : Four) :
    let T := seedMasterSphere_evenTensor H j O
    d4 (T 2 i) 2 p + d4 (T 3 i) 3 p =
      -(sphereFactor p * (angular j - 2)) * d4 (seedMasterSphereScalar H j O) i p := by
  intro T
  by_cases hHigh : 2 ≤ j.degree
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hHigh
    have hd' : j.degree = d + 2 := by omega
    let l : ℝ := (d : ℝ) + 2
    let B (n : Space3) := (2 : ℝ) • flatFaceHessPoly (H.atMode j) l n
    have ha : angular j = l*(l+1) := by simp only [angular,hd',l,Nat.cast_add,Nat.cast_ofNat]
    have hf : ContDiff ℝ 3 (H.atMode j) := H.smooth j.degree j.component 3
    have hh (s : ℝ) (y : Space3) : H.atMode j (s • y) = s^(d+2)*H.atMode j y := by
      simpa only [Harmonics.atMode,hd'] using H.homogeneous j.degree j.component s y
    have hz : grad2 (H.atMode j) = 0 := H.harmonic j.degree j.component
    have hEq (q : Four) : B (O (stereo q)) = seedMasterSphere_evenBlock H j (O (stereo q)) := by
      exact congrArg ((2 : ℝ) • ·) (flatFaceHessPoly_eq hf hh hz (seedMasterSphere_norm O q))
    have hChart (a b : Index) : flatRicciTensorChart O B a b = T a b := by
      funext q
      simp only [flatRicciTensorChart, hEq, T, seedMasterSphere_evenTensor]
    have hB := seedMasterSphere_evenBlock_properties H j (seedMasterSphere_norm O p)
    have hLocal (a b : Axis) : DifferentiableAt ℝ (fun n => B n a b) (O (stereo p)) := by
      simp only [B, Matrix.smul_apply, smul_eq_mul]
      exact ((flatFaceHessPoly_entries_smooth hf l a b).differentiable one_ne_zero _).const_mul _
    have hDiv := flatRicci_cartesianTensorDiv_of_stereo p O (B := B)
      (by rw [hEq]; exact hB.2) (by rw [hEq]; exact hB.1) hLocal i hi
    have hD (a : Axis) : flatFaceSphereTensorDiv B a (O (stereo p)) =
        -(angular j - 2) * sphereGradient (H.atMode j) (O (stereo p)) a := by
      unfold flatFaceSphereTensorDiv
      simp only [B, Matrix.smul_apply, smul_eq_mul, flatFaceSphereDiv, flatFaceSpherePartial_scale]
      have h := flatFaceHessPoly_div hf hh hz (seedMasterSphere_norm O p) a
      change flatFaceSphereDiv (fun b n => flatFaceHessPoly (H.atMode j) l n b a) (O (stereo p)) =
        -((l*(l+1)-2)/2) * sphereGradient (H.atMode j) (O (stereo p)) a at h
      have hFactor (b : Axis) :
          O (stereo p) b * (2 * flatFaceHessPoly (H.atMode j) l (O (stereo p)) b a) =
            2 * (O (stereo p) b * flatFaceHessPoly (H.atMode j) l (O (stereo p)) b a) := by ring
      simp only [hFactor, ← Finset.mul_sum]
      rw [← mul_sub, ← flatFaceSphereDiv, h, ha]
      ring
    rw [hChart,hChart] at hDiv
    rw [← hDiv]
    simp_rw [hD]
    have hPair := seedMasterSphere_gradient H j O i p
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hPair
    simp only [star_trivial] at hPair
    have hAt (a : Axis) : O (stereoTangent i p) a *
        (-(angular j - 2) * sphereGradient (H.atMode j) (O (stereo p)) a) =
          -(angular j - 2) *
            (O (stereoTangent i p) a * sphereGradient (H.atMode j) (O (stereo p)) a) := by ring
    simp_rw [hAt, ← Finset.mul_sum, hPair]
    ring
  · have hT (b c : Index) : T b c = 0 := by
      funext q
      simp [T, seedMasterSphere_evenTensor, flatRicciTensorChart, seedMasterSphere_evenBlock,
        seedSphere_low_hess H j (Nat.lt_of_not_ge hHigh)]
    have hDegree : j.degree = 0 ∨ j.degree = 1 := by omega
    rw [hT,hT,show (0 : Function4) = fun _ => 0 from rfl,dconst,dconst,zero_add]
    rcases hDegree with h₀ | h₁
    · rw [← seedMasterSphere_gradient H j O i p, seedSphere_zero_gradient H j h₀, inner_zero_right,mul_zero]
    · norm_num [angular,h₁]

private theorem seedMasterSphere_evenTensor_div_pair (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    let C := seedMasterSphere_evenTensor H j O 2 2
    let S := seedMasterSphere_evenTensor H j O 2 3
    let Y := seedMasterSphereScalar H j O
    (d4 C 2 p + d4 S 3 p = -(sphereFactor p * (angular j - 2)) * d4 Y 2 p) ∧
      (d4 S 2 p - d4 C 3 p = -(sphereFactor p * (angular j - 2)) * d4 Y 3 p) := by
  refine ⟨?_,?_⟩
  · simpa only [seedMasterSphere_evenTensor_symm H j O] using
      seedMasterSphere_evenTensor_div H j O 2 (Or.inl rfl) p
  · simpa only [seedMasterSphere_evenTensor_trace H j O,dneg,sub_eq_add_neg] using
      seedMasterSphere_evenTensor_div H j O 3 (Or.inr rfl) p

/-- The two angular divergences of the physical trace-free screen. -/
theorem seedMasterSphere_tensor_div (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    let C := seedMasterSphereTensor H j O 2 2
    let S := seedMasterSphereTensor H j O 2 3
    let F := seedMasterSphereVector H j O
    (d4 C 2 p + d4 S 3 p = -(sphereFactor p * (angular j - 2)) * F 2 p) ∧
      (d4 S 2 p - d4 C 3 p = -(sphereFactor p * (angular j - 2)) * F 3 p) := by
  have hEven := seedMasterSphere_evenTensor_div_pair H j O p
  have hD (i b : Index) := (seedMasterSphere_evenTensor_smooth H j O i b p).differentiableAt two_ne_zero
  by_cases h : j.type = .odd
  · obtain ⟨hC,hS⟩ := seedMasterSphere_oddTensor_pair H h O
    obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    dsimp only at hEven ⊢ hC hS
    rw [hC,hS,h₂,h₃]
    simp only [seedMasterSphere_d4_scale _ (hD _ _)]
    constructor
    · linear_combination (frameMatrix O).det * hEven.2
    · linear_combination -(frameMatrix O).det * hEven.1
  · have hB : seedMasterSphereTensor H j O = seedMasterSphere_evenTensor H j O := by
      unfold seedMasterSphereTensor seedMasterSphere_evenTensor seedMasterSphere_evenBlock
      congr 1
      funext n
      simp [seedMasterSphereBlock,h]
    have hF (i : Index) : seedMasterSphereVector H j O i = d4 (seedMasterSphereScalar H j O) i := by
      funext q
      rw [seedMasterSphereVector, ite_eq_right h, seedMasterSphere_gradient]
    dsimp only
    rw [hB,hF,hF]
    exact hEven

theorem seedMasterSphere_tensor_div_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let C := seedMasterSphereTensor H j O 2 2
    let S := seedMasterSphereTensor H j O 2 3
    let F := seedMasterSphereVector H j O
    (d4 C 2 p + d4 S 3 p = -4 * (angular j - 2) * F 2 p) ∧
      (d4 S 2 p - d4 C 3 p = -4 * (angular j - 2) * F 3 p) := by
  have h := seedMasterSphere_tensor_div H j O (facePastArealPole u r)
  rw [(flatRicci_sphereFactor_atPole u r).1] at h
  simpa only [neg_mul] using h

end QG.Scalar.Laboratory
