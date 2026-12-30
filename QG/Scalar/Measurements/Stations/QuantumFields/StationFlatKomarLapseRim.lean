import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarLapse
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarScalar
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral

/-! The vector expression for the mixed vacuum Komar rim integral. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed QuotientPoint movePoints)
open QG.Canonical.Null (completeIn φr φu)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private seedFluxKomarShift_partial from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShiftCore
open private seedFluxKomarCorrection seedFluxKomarCorrection_integral
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegral

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- For a complete first Green source and an arbitrary second signed
move, the vacuum Komar rim integral equals the weighted angular shift
paired with the first displacement. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarRim
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let X := P.polarLieCoordinate U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let r := D.rim
        let a : QuotientPoint := (0,r)
        let Q (i : Axis) (n : Space3) := r^2 *
          (flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n) -
            2 * seedSphereShift D v.1 i (a,n) / r)
        (∫ n : Angle, seedFluxKomarRim D v X n.val ∂solid) =
          ∫ n : Angle, ∑ i : Axis, Q i n.val * (X (a,n.val)).2 i ∂solid := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V X v r a Q
  let α (n : Space3) := (X (a,n)).1.1
  let m (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  let A (n : Space3) := α n * seedFluxKomarReadA D v n
  let B (n : Space3) := ∑ i : Axis, Q i n * (X (a,n)).2 i
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have ha : a ∈ D.patch := D.chart.2.1 hr
  have hVac := P.vacuum_face hχ hz
  have hk : D.k a = 1 := (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2.1
  obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
  change φr D r = 0 at hφr
  change φu D r = 0 at hφu
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hX (n : Angle) :=
    (P.polarLieCoordinate_smooth_cut hχ hz ha 1
      (fun n => U.gauge.1 a ha n.val (hn n) 1) n).comp n.val (hLine n.val)
  have hα (n : Angle) : ContDiffAt ℝ 1 α n.val := (hX n).fst.fst
  have hShift (i : Axis) (n : Angle) : ContDiffAt ℝ 2 (seedSphereShift D v.1 i) (a,n.val) :=
    (seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha
      (P.seedSphere_signed_regular hχ hz hRv hAv V.gauge a ha n.val (hn n) 2).1
      (P.seedSphere_V_contDiffAt hχ hz a ha 2)).2.2 i
  have hm (i : Axis) (n : Angle) : ContDiffAt ℝ 1 (m i) n.val :=
    ((hShift i n).of_le (by norm_num)).comp n.val (hLine n.val)
  have hQ (i : Axis) (n : Angle) : ContinuousAt (Q i) n.val := by
    have hD : ContDiffAt ℝ 1 (flatRicciCutDerivative (seedSphereShift D v.1 i)) (a,n.val) :=
      seedFluxKomarShift_partial (hShift i n) ((0,1),0)
    exact (((hD.comp n.val (hLine n.val)).continuousAt.sub
      (((hm i n).continuousAt.const_mul 2).div_const r)).const_mul (r^2))
  have hB : Integrable (fun n : Angle => B n.val) solid := by
    apply flatFace_integrableSphere_of_continuousAt
    intro n
    exact continuousAt_finsetSum _ fun i _ =>
      (hQ i n).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (hX n).snd.continuousAt)
  obtain ⟨_,hCorrInt,hCorrZero⟩ := seedFluxKomarCorrection_integral hm hα
  obtain ⟨hA,hAZero⟩ :
      Integrable (fun n : Angle => A n.val) solid ∧ (∫ n : Angle, A n.val ∂solid) = 0 :=
    P.signedGreen_flatKomarScalar_zero hχ hz hJu hRu hAu hRv hAv U V
  have hPoint (n : Angle) : seedFluxKomarRim D v X n.val =
      A n.val - seedFluxKomarCorrection m α n.val + B n.val := by
    have hL : seedRicciLapse D v.1 (a,n.val) = 0 :=
      (P.signedGreen_flatKomarLapse_zero hχ hz hRv hAv V r hr n.val (hn n)).2
    change α n.val * (2*D.V a*seedRicciLapse D v.1 (a,n.val) -
        2*seedRicciClock D v.1 (a,n.val) +
        c.gamma*r^2*(φu D r-D.V a/r*φr D r)*v.2 (QG.ScalarModel.Null.radialMap D.q a n.val) +
        flatFaceSphereDiv m n.val) +
      (X (a,n.val)).1.2 * (2*r*seedRicciLapse D v.1 (a,n.val) -
        c.gamma*r^2*φr D r*v.2 (QG.ScalarModel.Null.radialMap D.q a n.val)) -
      (∑ i : Axis, m i n.val * flatFaceSpherePartial α i n.val) +
      (r^2 / D.k a) * (∑ i : Axis,
        (flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n.val) - 2*m i n.val/r) *
          (X (a,n.val)).2 i) = _
    unfold A B seedFluxKomarCorrection seedFluxKomarReadA
    change _ = α n.val * (2*D.V a*seedRicciLapse D v.1 (a,n.val) -
        2*seedRicciClock D v.1 (a,n.val) +
        c.gamma*r^2*(φu D r-D.V a/r*φr D r)*v.2 (QG.ScalarModel.Null.radialMap D.q a n.val) +
        2*flatFaceSphereDiv m n.val) -
      (flatFaceSphereDiv m n.val * α n.val + ∑ i : Axis, m i n.val * flatFaceSpherePartial α i n.val) +
      ∑ i : Axis, (r^2 *
        (flatRicciCutDerivative (seedSphereShift D v.1 i) (a,n.val) - 2*m i n.val/r)) *
        (X (a,n.val)).2 i
    rw [hk,div_one,Finset.mul_sum]
    simp only [hL,hφr,hφu,mul_zero,sub_zero,zero_sub,zero_mul,add_zero,mul_assoc]
    ring
  change _ = ∫ n : Angle, B n.val ∂solid
  rw [integral_congr_ae (.of_forall hPoint)]
  calc
    _ = (∫ n : Angle, A n.val - seedFluxKomarCorrection m α n.val ∂solid) +
        (∫ n : Angle, B n.val ∂solid) := integral_add (hA.sub hCorrInt) hB
    _ = _ := by
      have hSub : (∫ n : Angle, A n.val - seedFluxKomarCorrection m α n.val ∂solid) =
          (∫ n : Angle, A n.val ∂solid) - (∫ n : Angle, seedFluxKomarCorrection m α n.val ∂solid) :=
        integral_sub hA hCorrInt
      rw [hSub,hAZero,hCorrZero,sub_self,zero_add]

end QG.Scalar.Laboratory
