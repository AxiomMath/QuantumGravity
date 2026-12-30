import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimCollar
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

/-! The sphere adjoint for the tensor contribution to the marked Komar rim. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame movePoints lie)
open QG.Canonical.Null (Bondi completeIn polarGauge tangentBlock)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private screen_inner_sum from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private seedPolarRim_screenGram from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShear
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Columnwise angular integration by parts, including integrability of the divergence pairing. -/
theorem flatFaceSphereTensorDiv_vector_adjoint {B : Space3 → Mat3} {Z : Axis → Space3 → ℝ}
    (hB : ∀ n : Angle, ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) n.val)
    (hZ : ∀ n : Angle, ∀ j, ContDiffAt ℝ 1 (Z j) n.val) :
    Integrable (fun n : Angle => ∑ j : Axis, flatFaceSphereTensorDiv B j n.val * Z j n.val) solid ∧
      (∫ n : Angle, ∑ j : Axis, flatFaceSphereTensorDiv B j n.val * Z j n.val ∂solid) =
        -(∫ n : Angle, ∑ j : Axis, ∑ i : Axis, B n.val i j *
          flatFaceSpherePartial (Z j) i n.val ∂solid) := by
  let U := (⋂ i : Axis, ⋂ j : Axis, {y : Space3 | ContDiffAt ℝ 1 (fun y => B y i j) y}) ∩
    ⋂ j : Axis, {y : Space3 | ContDiffAt ℝ 1 (Z j) y}
  have hOpen (f : Space3 → ℝ) : IsOpen {y | ContDiffAt ℝ 1 f y} :=
    isOpen_iff_mem_nhds.mpr fun y hy => (show ContDiffAt ℝ 1 f y from hy).eventually (by simp)
  have hU : IsOpen U :=
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hOpen fun y => B y i j).inter
      (isOpen_iInter_of_finite fun j => hOpen (Z j))
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun y hy =>
    ⟨mem_iInter.mpr fun i => mem_iInter.mpr fun j => hB ⟨y,hy⟩ i j,
      mem_iInter.mpr fun j => hZ ⟨y,hy⟩ j⟩
  have hBc (i j : Axis) : ContDiffOn ℝ 1 (fun y => B y i j) U := fun y hy =>
    (show ContDiffAt ℝ 1 (fun y => B y i j) y from mem_iInter.mp (mem_iInter.mp hy.1 i) j).contDiffWithinAt
  have hZc (j : Axis) : ContDiffOn ℝ 1 (Z j) U := fun y hy =>
    (show ContDiffAt ℝ 1 (Z j) y from mem_iInter.mp hy.2 j).contDiffWithinAt
  have hLeft (j : Axis) :
      Integrable (fun n : Angle => flatFaceSphereTensorDiv B j n.val * Z j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => hBc i j)).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hZ n j).continuousAt
  have hRight (j : Axis) :
      Integrable (fun n : Angle => ∑ i : Axis, B n.val i j * flatFaceSpherePartial (Z j) i n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
        ((hBc i j).of_le (by decide : (0 : ℕ∞ω) ≤ 1)).mul
          (flatFaceSpherePartial_smoothOn hU (m := 0) (hZc j) i)).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt
  have hAdj (j : Axis) :
      (∫ n : Angle, flatFaceSphereTensorDiv B j n.val * Z j n.val ∂solid) =
        -(∫ n : Angle, ∑ i : Axis, B n.val i j * flatFaceSpherePartial (Z j) i n.val ∂solid) :=
    flatFaceSphereDiv_adjoint hU hSphere (fun i => hBc i j) (hZc j)
  refine ⟨integrable_finsetSum _ (fun j _ => hLeft j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hLeft j), integral_finsetSum _ (fun j _ => hRight j)]
  simp only [hAdj, Finset.sum_neg_distrib]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The TT sphere divergence acting on the rim displacement equals the negative
contraction with its induced angular metric, divided by twice the squared rim radius. -/
theorem SeedDiamondRawInputs.signedGreen_komarSphere_adjoint
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let u := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ u → Bondi D u.1 →
      let X := P.polarLieCoordinate ξ
      let a : QuotientPoint := (0,D.rim)
      ∀ (B : Space3 → Mat3),
        (∀ n : Angle, (B n.val).IsSymm ∧ TTproject n.val (B n.val) = B n.val) →
        (∀ n : Angle, ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) n.val) →
        (∫ n : Angle, ∑ i : Axis, flatFaceSphereTensorDiv B i n.val * (X (a,n.val)).2 i ∂solid) =
          -(∫ n : Angle, dot3 (B n.val) (tangentBlock D u.1 a n.val) ∂solid) / (2*D.rim^2) := by
  intro D J R A hJ hR hA ξ u hGauge _hBondi X a B hB hBc
  let Z (j : Axis) (n : Space3) := (X (a,n)).2 j
  let G (n : Angle) := ∑ j : Axis, ∑ i : Axis, B n.val i j * flatFaceSpherePartial (Z j) i n.val
  have hCollar := (P.signedGreen_rimLie hχ hz hJ hR hA ξ).self_of_nhds
  have ha : a ∈ D.patch := hCollar.1
  have hr : 0 < D.rim := ha.2.2
  have hξ (n : Angle) : ContDiffAt ℝ 1 ξ (radialMap D.q a n.val) :=
    hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1
  have hX (n : Angle) : ContDiffAt ℝ 1 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 1 hξ n
  have hZ (n : Angle) (j : Axis) : ContDiffAt ℝ 1 (Z j) n.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp n.val
      ((hX n).comp n.val (contDiffAt_const.prodMk contDiffAt_id)).snd
  obtain ⟨_,_,_,_,_,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hPoint (n : Angle) : dot3 (B n.val) (tangentBlock D u.1 a n.val) = (2*D.rim^2) * G n := by
    let p : FlatFaceRayPoint := (a,n.val)
    let T : Mat3 := B n.val
    let W (i : Axis) := flatFaceScreen n.val (axis i)
    let L (i : Axis) := (fderiv ℝ X p (0,W i)).2
    let β := (X p).1.2
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hW (i : Axis) : ⟪n.val,W i⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
    have hFrame (i : Axis) : polarFrame D.q a n.val 0 (W i) =
        polarFrame D.q a n.val 0 (axis i) := by
      simp only [polarFrame,hW i,zero_smul,sub_zero]
      rfl
    have hJet (i j : Axis) : (L i) j = flatFaceSpherePartial (Z j) i n.val := by
      rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq]
      have hLine : HasFDerivAt (fun y : Space3 => (a,y))
          (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp n.val
        ((hX n).differentiableAt_one.hasFDerivAt.snd.comp n.val hLine)
      rw [show fderiv ℝ (Z j) n.val = _ from h.fderiv]
      rfl
    have hLie : u.1 (radialMap D.q a n.val) = lie D.g ξ (radialMap D.q a n.val) :=
      (hCollar.2 n).1
    have hSymLie : (lie D.g ξ (radialMap D.q a n.val)).IsSymm := by
      rw [← hLie]
      exact hSym _ ((P.seedRicciPhysicalPatch_geometry hχ hz _).mpr ⟨a,ha,n.val,hn,rfl⟩)
    have hEntry (i j : Axis) : tangentBlock D u.1 a n.val i j =
        2*D.rim*β*⟪W i,W j⟫_ℝ + D.rim^2*(⟪L i,W j⟫_ℝ + ⟪L j,W i⟫_ℝ) := by
      change metricPair (u.1 (radialMap D.q a n.val))
        (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis j)) = _
      rw [hLie,← hFrame i,← hFrame j]
      exact P.polarLieMetric_angular hχ hz (p := p) ha hn (hξ n) hSymLie (hW i) (hW j)
    have hTF : TTproject n.val T = T := (hB n).2
    have hTP : T * Project n.val = T := by
      rw [← hTF]
      exact ttproject_mul_project _ hn _
    have hTrace : T.trace = 0 := by
      rw [← hTF]
      exact ttproject_trace _ hn _
    have hSymT : Tᵀ = T := (hB n).1
    have hZero : (∑ i : Axis, ∑ j : Axis, T i j * ⟪W i,W j⟫_ℝ) = 0 := by
      simp only [W,seedPolarRim_screenGram _ hn]
      change dot3 T (Project n.val) = 0
      rw [dot3_eq_trace,hSymT,hTP,hTrace]
    have hSwap : (∑ i : Axis, ∑ j : Axis, T i j * ⟪L j,W i⟫_ℝ) =
        ∑ i : Axis, ∑ j : Axis, T i j * ⟪L i,W j⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show T j i = T i j from congrArg (fun M : Mat3 => M i j) hSymT]
    have hMul (i j : Axis) : T i j * tangentBlock D u.1 a n.val i j =
        (2*D.rim*β)*(T i j*⟪W i,W j⟫_ℝ) +
          D.rim^2*(T i j*⟪L i,W j⟫_ℝ + T i j*⟪L j,W i⟫_ℝ) := by
      rw [hEntry]
      ring
    change dot3 T (tangentBlock D u.1 a n.val) = _
    calc
      _ = (2*D.rim^2) * (∑ i : Axis, ∑ j : Axis, T i j * ⟪L i,W j⟫_ℝ) := by
        simp only [dot3,hMul,← Finset.mul_sum,Finset.sum_add_distrib]
        rw [hZero,hSwap]
        ring
      _ = _ := by
        congr 1
        change (∑ i : Axis, ∑ j : Axis, T i j * ⟪L i,W j⟫_ℝ) =
          ∑ j : Axis, ∑ i : Axis, T i j * flatFaceSpherePartial (Z j) i n.val
        rw [Finset.sum_comm (f := fun j i : Axis => T i j * flatFaceSpherePartial (Z j) i n.val)]
        simp_rw [show ∀ j, W j = screenAxis n.val j from fun j => (flatFaceRimScreenAxis_eq _ j).symm,
          screen_inner_sum T n.val hn hTP,hJet]
  have hAdj := (flatFaceSphereTensorDiv_vector_adjoint hBc hZ).2
  have hIntegral := integral_congr_ae (μ := solid) (.of_forall hPoint)
  rw [integral_const_mul] at hIntegral
  rw [hAdj,hIntegral]
  change -(∫ n : Angle, G n ∂solid) = _
  field_simp [hr.ne']

end QG.Scalar.Laboratory
