import QG.Scalar.Measurements.NullFaces.Flux.StationProbeClock
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurrent
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarPole
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral

/-! The geometric rim charge for a compact source against a general signed probe. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (completeIn φr)
open QG.Scalar.Measurements.Stations (stationGraphCharge stationGraphCharge_rim)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private seedFluxKomarShift_partial from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShiftCore
open private seedFluxKomarCorrection seedFluxKomarCorrection_integral
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Only the angular divergence integrates to zero. The radial displacement
and lapse at the rim stay in the mixed current. -/
theorem SeedDiamondRawInputs.stationProbeRim
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let R := D.rim
        let X := P.polarLieCoordinate U.ξ
        let f (n : Space3) := (X ((0,R),n)).1.1 * seedFluxKomarReadA D v n -
          (X ((0,R),n)).1.2 * (c.gamma * R^2 * φr D R * V.E ((0,R),n))
        (-stationGraphCharge D 0 v U.ξ b) =
          ((∫ n : Angle, f n.val ∂solid) + stationProbeCurrent D v X R) / c.gamma := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V v R X f
  let a : QuotientPoint := (0,R)
  let α (n : Space3) := (X (a,n)).1.1
  let β (n : Space3) := (X (a,n)).1.2
  let m (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  let Q (i : Axis) (n : Space3) :=
    flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n) - 2*m i n/R
  let B (n : Space3) := R^2 / D.k a * (∑ i : Axis, Q i n * (X (a,n)).2 i) +
    2/R * β n * (R^2 * seedRicciLapse D v.1 (a,n))
  have hR : 0 < R := P.rim_pos
  have ha : a ∈ D.patch := D.chart.2.1 ⟨hR,le_rfl⟩
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hX (n : Angle) :=
    (P.polarLieCoordinate_smooth_cut hχ hz ha 1
      (fun n => U.gauge.1 a ha n.val (hn n) 1) n).comp n.val (hLine n.val)
  have hα (n : Angle) : ContDiffAt ℝ 1 α n.val := (hX n).fst.fst
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha
    (P.seedSphere_signed_regular hχ hz hRv hAv V.gauge a ha n.val (hn n) 2).1
    (P.seedSphere_V_contDiffAt hχ hz a ha 2)
  have hm (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (m i) n.val :=
    (((hFields n).2.2 i).of_le (by norm_num)).comp n.val (hLine n.val)
  have hQ (i : Axis) (n : Angle) : ContinuousAt (Q i) n.val := by
    have hD : ContDiffAt ℝ 1 (flatRicciCutDerivative (seedSphereShift D v.1 i)) (a,n.val) :=
      seedFluxKomarShift_partial ((hFields n).2.2 i) ((0,1),0)
    exact (hD.comp n.val (hLine n.val)).continuousAt.sub
      (((hm i n).continuousAt.const_mul 2).div_const R)
  have hB : Integrable (fun n : Angle => B n.val) solid := by
    apply flatFace_integrableSphere_of_continuousAt
    intro n
    have hL := (hFields n).1.continuousAt.comp (hLine n.val).continuousAt
    refine (continuousAt_const.mul (continuousAt_finsetSum _ fun i _ => ?_)).add
      ((continuousAt_const.mul (hX n).fst.snd.continuousAt).mul (continuousAt_const.mul hL))
    exact (hQ i n).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      (hX n).snd.continuousAt)
  obtain ⟨_,hCorr,hZero⟩ := seedFluxKomarCorrection_integral hm hα
  have hf : Integrable (fun n : Angle => f n.val) solid :=
    (P.stationProbeClock hχ hz hJu hRu hAu hRv hAv U V).1
  have hPoint (n : Angle) : seedFluxKomarRim D v X n.val =
      f n.val - seedFluxKomarCorrection m α n.val + B n.val := by
    have hScalar : V.E (a,n.val) = v.2 (radialMap D.q a n.val) := V.scalar a ha n.val (hn n)
    have hL : 2/R * β n.val * (R^2 * seedRicciLapse D v.1 (a,n.val)) =
        β n.val * (2*R * seedRicciLapse D v.1 (a,n.val)) := by
      field_simp [hR.ne']
    unfold B
    rw [hL]
    simp only [seedFluxKomarRim, f, seedFluxKomarReadA, seedFluxKomarCorrection, Q,
      m, α, β, a, R] at hScalar ⊢
    rw [hScalar]
    ring
  have hCharge : -stationGraphCharge D 0 v U.ξ b =
      (∫ n : Angle, seedFluxKomarRim D v X n.val ∂solid) / c.gamma :=
    stationGraphCharge_rim P hχ hz hJu hRu hAu hRv hAv U.gauge V.gauge U.bondi V.bondi
  rw [hCharge,integral_congr_ae (.of_forall hPoint)]
  have hSub : (∫ n : Angle, f n.val - seedFluxKomarCorrection m α n.val ∂solid) =
      (∫ n : Angle, f n.val ∂solid) - (∫ n : Angle, seedFluxKomarCorrection m α n.val ∂solid) :=
    integral_sub hf hCorr
  have hFC : Integrable (fun n : Angle => f n.val - seedFluxKomarCorrection m α n.val) solid :=
    hf.sub hCorr
  rw [integral_add hFC hB, hSub, hZero, sub_zero]
  rfl

end QG.Scalar.Laboratory
