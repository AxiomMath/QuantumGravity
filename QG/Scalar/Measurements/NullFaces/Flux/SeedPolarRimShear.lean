import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieAngular
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieCoefficients
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace

/-! The literal raw shear of a residual Bondi Lie field. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame lie
  Harmonics ModeIndex angular polarA sphereGradient sphereHess)
open QG.Canonical.Null (rawEven tangentBlock)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private screen_inner_sum screenAxis_entry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private project_transpose project_mul_self from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedPolarRim_screenGram (n : Space3) (hn : ‖n‖ = 1) (i j : Axis) :
    ⟪flatFaceScreen n (axis i),flatFaceScreen n (axis j)⟫_ℝ = Project n i j := by
  rw [← flatFaceRimScreenAxis_eq,← flatFaceRimScreenAxis_eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,
    screenAxis_entry n hn]
  calc
    _ = (Project n * Project n) i j := by
      change _ = ∑ k : Axis, Project n i k * Project n k j
      exact Finset.sum_congr rfl fun k _ => by
        rw [show Project n j k = Project n k j from
          congrArg (fun P : Mat3 => P k j) (project_transpose n hn),mul_comm]
    _ = _ := by rw [project_mul_self n hn]

theorem SeedDiamondRawInputs.polarLie_rawShear
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {r : ℝ}, (0,r) ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      ∀ (ξ : Four → Four) (v : Source),
      (∀ n : Angle, ContDiffAt ℝ 1 ξ (radialMap D.q (0,r) n.val) ∧
        v.1 (radialMap D.q (0,r) n.val) = lie D.g ξ (radialMap D.q (0,r) n.val) ∧
        (v.1 (radialMap D.q (0,r) n.val)).IsSymm) →
      rawEven D H v j r 0 = polarA c (angular j)*r *
        seedPolarLieY H j (P.polarLieCoordinate ξ) (0,r) := by
  intro D r hp H j ha ξ v hLie
  let X := P.polarLieCoordinate ξ
  let Z (n : Space3) := (X ((0,r),n)).2
  let C (n : Space3) : Mat3 := Matrix.of fun i k =>
    flatFaceSpherePartial (fun y => Z y k) i n + flatFaceSpherePartial (fun y => Z y i) k n
  let U : Set Space3 := {n | ContDiffAt ℝ 1 X ((0,r),n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 1 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 1 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz hp 1 (fun n => (hLie n).1) n
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  have hZ (i : Axis) : ContDiffOn ℝ 1 (fun n => Z n i) U := fun n hn => by
    have hs := (show ContDiffAt ℝ 1 X ((0,r),n) from hn).comp n
      (contDiffAt_const.prodMk contDiffAt_id)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n hs.snd).contDiffWithinAt
  have hdeg : 2 ≤ j.degree := by
    by_contra! h
    have he : j.degree = 0 ∨ j.degree = 1 := by omega
    rcases he with h | h <;> norm_num [angular,h] at ha
  have hr : 0 < r := hp.2.2
  have hpoint (n : Angle) : dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val) =
      r^2*dot3 (C n.val) (sphereHess (H.atMode j) n.val) := by
    let p : FlatFaceRayPoint := ((0,r),n.val)
    let T : Mat3 := sphereHess (H.atMode j) n.val
    let W (i : Axis) := flatFaceScreen n.val (axis i)
    let L (i : Axis) := (fderiv ℝ X p (0,W i)).2
    let β := (X p).1.2
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hW (i : Axis) : ⟪n.val,W i⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
    have hFrame (i : Axis) : polarFrame D.q (0,r) n.val 0 (W i) =
        polarFrame D.q (0,r) n.val 0 (axis i) := by
      simp only [polarFrame,hW i,zero_smul,sub_zero]
      rfl
    have hJet (i j : Axis) : (L i) j = flatFaceSpherePartial (fun y => Z y j) i n.val := by
      rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq]
      have hLine : HasFDerivAt (fun y : Space3 => ((0,r),y))
          (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp n.val
        ((hX n).differentiableAt_one.hasFDerivAt.snd.comp n.val hLine)
      rw [show fderiv ℝ (fun y => Z y j) n.val = _ from h.fderiv]
      rfl
    have hSym := (hLie n).2.2
    rw [(hLie n).2.1] at hSym
    have hEntry (i j : Axis) : tangentBlock D v.1 (0,r) n.val i j =
        2*r*β*⟪W i,W j⟫_ℝ + r^2*(⟪L i,W j⟫_ℝ + ⟪L j,W i⟫_ℝ) := by
      change metricPair (v.1 (radialMap D.q (0,r) n.val))
        (polarFrame D.q (0,r) n.val 0 (axis i)) (polarFrame D.q (0,r) n.val 0 (axis j)) = _
      rw [(hLie n).2.1,← hFrame i,← hFrame j]
      exact P.polarLieMetric_angular hχ hz (p := p) hp hn (hLie n).1 hSym (hW i) (hW j)
    have hTP : T * Project n.val = T := ttproject_mul_project _ hn _
    have hSymT : Tᵀ = T := ttproject_transpose _ hn _
      (cartesianHessian_symm (H.smooth j.degree j.component 2) n.val)
    have hZero : (∑ i : Axis, ∑ j : Axis, T i j * ⟪W i,W j⟫_ℝ) = 0 := by
      simp only [W,seedPolarRim_screenGram _ hn]
      change dot3 T (Project n.val) = 0
      rw [dot3_eq_trace,hSymT,hTP]
      exact ttproject_trace _ hn _
    have hSwap : (∑ i : Axis, ∑ j : Axis, T i j * ⟪L j,W i⟫_ℝ) =
        ∑ i : Axis, ∑ j : Axis, T i j * ⟪L i,W j⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show T j i = T i j from congrArg (fun M : Mat3 => M i j) hSymT]
    have hSwap' : (∑ i : Axis, ∑ j : Axis, T i j * flatFaceSpherePartial (fun y => Z y i) j n.val) =
        ∑ i : Axis, ∑ j : Axis, T i j * flatFaceSpherePartial (fun y => Z y j) i n.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show T j i = T i j from congrArg (fun M : Mat3 => M i j) hSymT]
    change dot3 _ T = r^2*dot3 (C n.val) T
    rw [dot3_comm _ T,dot3_comm (C _) T]
    have hMul (i j : Axis) : T i j * tangentBlock D v.1 (0,r) n.val i j =
        (2*r*β)*(T i j*⟪W i,W j⟫_ℝ) +
          r^2*(T i j*⟪L i,W j⟫_ℝ + T i j*⟪L j,W i⟫_ℝ) := by rw [hEntry]; ring
    simp only [dot3,hMul,← Finset.mul_sum,C,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
    rw [hZero,mul_zero,zero_add,hSwap,hSwap']
    simp_rw [show ∀ i, W i = screenAxis n.val i from fun i => (flatFaceRimScreenAxis_eq _ i).symm,
      screen_inner_sum T n.val hn hTP,hJet]
  have hIntegral := integral_congr_ae (μ := solid) (.of_forall hpoint)
  rw [integral_const_mul,flatFaceSphereHess_symmGradient_adjoint hU hSphere H j hdeg hZ] at hIntegral
  unfold rawEven seedPolarLieY seedPolarLieAngularRead
  simp only [Matrix.cons_val_zero,hIntegral]
  have hSign (n : Angle) : (∑ i : Axis, sphereGradient (H.atMode j) n.val i * Z n.val i) =
      ∑ i : Axis, Z n.val i * sphereGradient (H.atMode j) n.val i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [hSign]
  change _ = polarA c (angular j)*r*((∫ n : Angle,
    ∑ i : Axis, Z n.val i*sphereGradient (H.atMode j) n.val i ∂solid)/angular j)
  field_simp [hr.ne',show angular j ≠ 0 by linarith,show angular j - 2 ≠ 0 by linarith]

end QG.Scalar.Laboratory
