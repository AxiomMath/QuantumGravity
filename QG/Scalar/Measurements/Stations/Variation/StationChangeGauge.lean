import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShear
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove

/-! The change in the normalized odd shear under the Bondi displacement. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular
  radialMap polarFrame lie movePoints oddHarmonic)
open QG.Canonical.Null (tangentBlock)
open QG.Scalar.Barriers QG.Scalar.Laboratory
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedPolarRim_screenGram from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShear
open private seedMaster_test from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private seedMasterOddRead_adjoint seedMasterOddRead_symmHarmonic
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead
open private seedFluxOdd_angle from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix
open private oddEnergy_tensorWeight_smooth
  from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private screen_inner_sum from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationChangeGauge_liePoint
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ {ξ : Four → Four} (H : Harmonics) (j : ModeIndex)
      (n : Angle), ContDiffAt ℝ 1 ξ (radialMap D.q a n.val) →
      (lie D.g ξ (radialMap D.q a n.val)).IsSymm →
      ContDiffAt ℝ 1 (P.polarLieCoordinate ξ) (a,n.val) →
      dot3 (tangentBlock D (lie D.g ξ) a n.val) (oddHarmonic (H.atMode j) n.val) =
        a.2^2 * seedMasterOddRead_symmHarmonic H j
          (fun i w => (P.polarLieCoordinate ξ (a,w)).2 i) n.val := by
  intro D a ha ξ H j n hξ hLie hX
  let X := P.polarLieCoordinate ξ
  let p : FlatFaceRayPoint := (a,n.val)
  let Z (w : Space3) := (X (a,w)).2
  let T : Mat3 := oddHarmonic (H.atMode j) n.val
  let W (i : Axis) := flatFaceScreen n.val (axis i)
  let L (i : Axis) := (fderiv ℝ X p (0,W i)).2
  let β := (X p).1.2
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hW (i : Axis) : ⟪n.val,W i⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
  have hFrame (i : Axis) : polarFrame D.q a n.val 0 (W i) =
      polarFrame D.q a n.val 0 (axis i) := by
    simp only [polarFrame,hW i,zero_smul,sub_zero]
    rfl
  have hJet (i k : Axis) : (L i) k = flatFaceSpherePartial (fun w => Z w k) i n.val := by
    rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq]
    have hLine : HasFDerivAt (fun w : Space3 => (a,w))
        (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp n.val
      (hX.differentiableAt_one.hasFDerivAt.snd.comp n.val hLine)
    rw [show fderiv ℝ (fun w => Z w k) n.val = _ from h.fderiv]
    rfl
  have hEntry (i k : Axis) : tangentBlock D (lie D.g ξ) a n.val i k =
      2*a.2*β*⟪W i,W k⟫_ℝ + a.2^2*(⟪L i,W k⟫_ℝ + ⟪L k,W i⟫_ℝ) := by
    change metricPair (lie D.g ξ (radialMap D.q a n.val))
      (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis k)) = _
    rw [← hFrame i,← hFrame k]
    exact P.polarLieMetric_angular hχ hz (p := p) ha hn hξ hLie (hW i) (hW k)
  obtain ⟨hSymT, hTT⟩ := (seedMaster_test H j hn).2
  change Tᵀ = T at hSymT
  change TTproject n.val T = T at hTT
  have hTP : T * Project n.val = T := by
    rw [← hTT, ttproject_mul_project]
    exact hn
  have hTrace : T.trace = 0 := hTT ▸ ttproject_trace n.val hn T
  have hZero : (∑ i : Axis, ∑ k : Axis, T i k * ⟪W i,W k⟫_ℝ) = 0 := by
    simp only [W,seedPolarRim_screenGram _ hn]
    change dot3 T (Project n.val) = 0
    rw [dot3_eq_trace,hSymT,hTP,hTrace]
  have hSwap (B : Axis → Axis → ℝ) :
      (∑ i : Axis, ∑ k : Axis, T i k * B k i) =
        ∑ i : Axis, ∑ k : Axis, T i k * B i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show T k i = T i k from congrArg (fun M : Mat3 => M i k) hSymT]
  change dot3 _ T = a.2^2 * dot3 (seedMasterSymmGradient (fun i w => Z w i) n.val) T
  rw [dot3_comm _ T,dot3_comm (seedMasterSymmGradient _ _) T]
  have hMul (i k : Axis) : T i k * tangentBlock D (lie D.g ξ) a n.val i k =
      (2*a.2*β)*(T i k*⟪W i,W k⟫_ℝ) +
        a.2^2*(T i k*⟪L i,W k⟫_ℝ + T i k*⟪L k,W i⟫_ℝ) := by
    rw [hEntry]
    ring
  simp only [dot3,hMul,← Finset.mul_sum,seedMasterSymmGradient,Matrix.of_apply,
    mul_add,Finset.sum_add_distrib]
  rw [hZero,mul_zero,zero_add,hSwap (fun i k => ⟪L i,W k⟫_ℝ),
    hSwap (fun i k => flatFaceSpherePartial (fun w => Z w k) i n.val)]
  simp_rw [show ∀ i, W i = screenAxis n.val i from fun i => (flatFaceRimScreenAxis_eq _ i).symm,
    screen_inner_sum T n.val hn hTP,hJet]

/-- The odd part of the normalized shear changes by the same angular
displacement whose differential occurs in the mixed coefficient. -/
theorem stationChange_gauge
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.type = .odd →
        let v := movePoints D.g D.field (A-R) V.ξ
        ∀ a ∈ D.patch, seedProjectedOddShear D H j v.1 a / a.2^2 =
          seedProjectedOddShear D H j (A-R).1 a / a.2^2 +
          seedFluxOdd_angle H j (P.polarLieCoordinate V.ξ) a / angular j := by
  intro D J R A hR hA V H j hj v a ha
  let X := P.polarLieCoordinate V.ξ
  let Y (i : Axis) (n : Space3) := (X (a,n)).2 i
  let m := (A-R).1
  have hpa : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < a.2 := (D.chart.2.2.2 a ha).2.1
  have hdeg : 2 ≤ j.degree := j.high (by simp [hj])
  have hangular := seedMasterEven_angular_ge hdeg
  have hangular₀ : angular j ≠ 0 := by linarith
  have hshifted : angular j - 2 ≠ 0 := by linarith
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hξ (n : Angle) := V.gauge.1 a ha n.val (hn n) 1
  have hX (n : Angle) : ContDiffAt ℝ 1 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 1 hξ n
  have hY (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (Y i) n.val := by
    have hs := (hX n).comp n.val (contDiffAt_const.prodMk contDiffAt_id)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n.val hs.snd
  obtain ⟨hLieInt, hAdj⟩ := seedMasterOddRead_adjoint H j hdeg hY
  have hOrigInt : Integrable (fun n : Angle =>
      dot3 (tangentBlock D m a n.val) (oddHarmonic (H.atMode j) n.val)) solid := by
    apply flatFace_integrableSphere_of_continuousAt
      (f := fun n => dot3 (tangentBlock D m a n) (oddHarmonic (H.atMode j) n))
    intro n
    unfold dot3
    exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      (((P.oddEnergy_smoothRows hχ hz hR hA (a,n.val) hpa 1).2 i k).comp n.val
        (contDiffAt_const.prodMk contDiffAt_id)).mul
          ((oddEnergy_tensorWeight_smooth H j n i k).of_le (by decide))).continuousAt
  have hPoint (n : Angle) :
      dot3 (tangentBlock D v.1 a n.val) (oddHarmonic (H.atMode j) n.val) =
        dot3 (tangentBlock D m a n.val) (oddHarmonic (H.atMode j) n.val) +
          a.2^2 * seedMasterOddRead_symmHarmonic H j Y n.val := by
    let p := radialMap D.q a n.val
    have hdate : p.1 ∈ D.slab := P.date _ hpa
    have hms : (m p).IsSymm := (hA.2 p hdate).1.sub (hR.2 p hdate).1
    have hvs : (v.1 p).IsSymm := (P.seedSphere_signed_regular hχ hz hR hA V.gauge
      a ha n.val (hn n) 0).2.2
    have hLie : (lie D.g V.ξ p).IsSymm := by
      simpa only [v, m, movePoints, Pi.add_apply, add_sub_cancel_left] using hvs.sub hms
    have he : tangentBlock D v.1 a n.val = tangentBlock D m a n.val +
        tangentBlock D (lie D.g V.ξ) a n.val := by
      ext i k
      simp only [v,m,movePoints,tangentBlock,metricPair,Pi.add_apply,Matrix.of_apply,
        Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    rw [he,QG.Geometry.dot3_add_left]
    exact congrArg (_ + ·) (stationChangeGauge_liePoint P hχ hz ha H j n (hξ n) hLie (hX n))
  have hIntegral := integral_congr_ae (μ := solid) (.of_forall hPoint)
  rw [integral_add hOrigInt (hLieInt.const_mul (a.2^2)), integral_const_mul, hAdj] at hIntegral
  change _ = _ + a.2^2 * (2 * (angular j - 2) *
      seedFluxOdd_angle H j (P.polarLieCoordinate V.ξ) a) at hIntegral
  simp only [seedProjectedOddShear]
  rw [hIntegral]
  field_simp [hr.ne', hangular₀, hshifted]
  rfl

end QG.Scalar.Measurements.Stations
