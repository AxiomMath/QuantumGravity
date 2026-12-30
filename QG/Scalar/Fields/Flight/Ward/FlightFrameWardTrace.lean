import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRows

/-! The normalized trace of a Lie variation on a seed sphere. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (tangentBlock)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory

open private flatFaceScreen_normal flatFaceScreen_trace from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private seedPolarLie_divergence from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge
open private flatFaceSpherePartial_smoothOn from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows

set_option autoImplicit false
set_option maxHeartbeats 2900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem flight_frame_ward_trace
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} {ξ : Four → Four}
    (ha : a ∈ (P.realize hχ hz).patch)
    (hξ : ∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap (P.realize hχ hz).q a n.val))
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    let β := seedPolarLieBeta H j X
    let y := seedPolarLieY H j X
    flightFrameWardTrace D H j (ScalarModel.Null.lie D.g ξ) a =
      β a - angular j * a.2 * y a / 2 := by
  intro D X β y
  let r := a.2
  let F (n : Space3) := (X (a,n)).1.2
  let Z (i : Axis) (n : Space3) := (X (a,n)).2 i
  let G (n : Space3) := -r * flatFaceSphereDiv Z n / 2
  have hr : 0 < r := ha.2.2
  have hSmooth (n : Angle) : ContDiffAt ℝ 1 ξ (radialMap D.q a n.val) :=
    (hξ n).of_le (by decide)
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1 hSmooth n
  have hPoint (n : Angle) :
      (tangentBlock D (lie D.g ξ) a n.val).trace = 4*r*F n.val - 4*r*G n.val := by
    let p : FlatFaceRayPoint := (a,n.val)
    let S (i : Axis) := flatFaceScreen n.val (axis i)
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hT (i : Axis) := flatFaceScreen_normal n.val hn (axis i)
    have hFrame (i : Axis) :
        polarFrame D.q a n.val 0 (S i) = polarFrame D.q a n.val 0 (axis i) := by
      have hSi : ⟪n.val,S i⟫_ℝ = 0 := hT i
      simp only [polarFrame,hSi,zero_smul,sub_zero]
      rfl
    have hDiag (i : Axis) : tangentBlock D (lie D.g ξ) a n.val i i =
        2*r*(X p).1.2*⟪S i,S i⟫_ℝ +
        2*r^2*⟪S i,(flatFaceAngularD X p i).2⟫_ℝ := by
      change metricPair (lie D.g ξ (radialMap D.q a n.val))
        (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis i)) = _
      rw [← hFrame i, ← real_inner_comm (S i) (flatFaceAngularD X p i).2]
      exact P.polarLieMetric_angularDiagonal hχ hz (p := p) ha hn (hSmooth n) (hT i)
    have hDiv (i : Axis) : flatFaceAngularD (fun q => (X q).2) p i =
        (flatFaceAngularD X p i).2 := by
      unfold flatFaceAngularD
      rw [(hX n).differentiableAt_one.hasFDerivAt.snd.fderiv]
      rfl
    have hTangent : ⟪n.val,(X p).2⟫_ℝ = 0 := by
      have ht := P.polarLieCoordinate_tangent ⟨ha.1,ha.2.1⟩ hr
        (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) ξ
      rw [show seedBondiUnit n.val = n.val by simp [seedBondiUnit,hn]] at ht
      exact ht
    have hDivSphere : flatFaceRayDivergence (fun q => (X q).2) p = flatFaceSphereDiv Z n.val :=
      seedPolarLie_divergence hn (hX n).differentiableAt_one hTangent
    change (∑ i : Axis, tangentBlock D (lie D.g ξ) a n.val i i) = _
    simp only [hDiag,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [flatFaceScreen_trace n.val hn]
    simp only [F,G,← hDivSphere,flatFaceRayDivergence,hDiv]
    ring
  let U : Set Space3 := {n | ContDiffAt ℝ 1 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 1 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 1 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  have hCoord (n : Space3) (hn : n ∈ U) : ContDiffAt ℝ 1 (fun y => X (a,y)) n :=
    (show ContDiffAt ℝ 1 X (a,n) from hn).comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hZ (i : Axis) : ContDiffOn ℝ 1 (Z i) U := fun n hn =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n
      (hCoord n hn).snd).contDiffWithinAt
  have hF (n : Angle) : ContinuousAt F n.val :=
    (hCoord n.val (hSphere n.property)).fst.snd.continuousAt
  have hDivCont (n : Angle) : ContinuousAt (flatFaceSphereDiv Z) n.val := by
    unfold flatFaceSphereDiv
    have hSum :
        ContDiffAt ℝ 0 (fun v => ∑ i : Axis, flatFaceSpherePartial (Z i) i v) n.val :=
      ContDiffAt.sum fun i _ => (flatFaceSpherePartial_smoothOn hU (m := 0) (hZ i) i).contDiffAt
        (hU.mem_nhds (hSphere n.property))
    have hRadial : ContDiffAt ℝ 1 (fun v : Space3 => ∑ i : Axis, v i * Z i v) n.val :=
      ContDiffAt.sum fun i _ =>
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.contDiffAt.mul
          ((hZ i).contDiffAt (hU.mem_nhds (hSphere n.property)))
    exact hSum.continuousAt.sub (continuousAt_const.mul hRadial.continuousAt)
  have hG (n : Angle) : ContinuousAt G n.val :=
    (continuousAt_const.mul (hDivCont n)).div_const _
  have hRead : flightFrameWardTrace D H j (lie D.g ξ) a = β a - readScalar H j G := by
    have hLinear := flatRicci_readScalar_linear H j hF hG (4*r) (-(4*r))
    have hTrace :
        readScalar H j (fun n => (tangentBlock D (lie D.g ξ) a n).trace) =
          readScalar H j (fun n => (4*r)*F n + (-(4*r))*G n) := by
      unfold readScalar
      apply integral_congr_ae
      exact .of_forall fun n => congrArg (· * H.atMode j n.val) (by
        simpa only [sub_eq_add_neg, neg_mul] using hPoint n)
    unfold flightFrameWardTrace
    rw [hTrace, hLinear]
    change ((4*r)*readScalar H j F + -(4*r)*readScalar H j G) / (4*r) =
      readScalar H j F - readScalar H j G
    field_simp [hr.ne']
    ring
  rw [hRead]
  have hIntegral := flatFaceSphereDiv_radius_read hU hSphere H j hZ (r := r)
    (β := G) (fun n => by dsimp only [G]; ring)
  have hI (n : Angle) : (∑ i : Axis, sphereGradient (H.atMode j) n.val i * Z i n.val) =
      seedPolarLieAngularRead H j (fun p => (X p).2) (a,n.val) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hReadG : readScalar H j G = angular j * r * y a / 2 := by
    by_cases hj₀ : angular j = 0
    · have hd : j.degree = 0 := by
        unfold angular at hj₀
        rcases mul_eq_zero.mp hj₀ with h | h
        · exact_mod_cast h
        · have : 0 < (j.degree : ℝ) + 1 := by positivity
          exact (this.ne' h).elim
      have hZero : readScalar H j G = 0 := by
        simpa [seedSphere_zero_gradient H j hd] using hIntegral
      simp [hj₀,hZero]
    simp only [hI] at hIntegral
    change readScalar H j G = angular j*r *
      ((∫ n : Angle, seedPolarLieAngularRead H j (fun p => (X p).2) (a,n.val) ∂solid) /
        angular j) / 2
    field_simp [hj₀]
    linarith only [hIntegral]
  rw [hReadG]

end QG.Scalar.Fields
