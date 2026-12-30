import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular

/-! Linearity of the projections on one regular positive sphere. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null
open private flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private seedTrace_hessian_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private seedMaster_shift_smooth from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular
open private seedBondi_pair_add from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiMove

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

/-- Joint regularity needed for the longitudinal and curl projections. -/
def seedMasterRegularSphere (D : Diamond e b z) (v : Source) (a : QuotientPoint) : Prop :=
  ∀ n : Angle, ContDiffAt ℝ 3 v.1 (radialMap D.q a n.val) ∧
    ContDiffAt ℝ 3 v.2 (radialMap D.q a n.val)

/-- Cartesian germs around a whole sphere persist on nearby quotient spheres. -/
theorem seedMaster_sphere_eventually (ha : a ∈ D.patch) {Q : Four → Prop}
    (h : ∀ n : Angle, ∀ᶠ p in 𝓝 (radialMap D.q a n.val), Q p) :
    ∀ᶠ q in 𝓝 a, ∀ n : Angle, Q (radialMap D.q q n.val) := by
  have hq := ((D.chart.2.2.1 0).1.contDiffAt (D.chart.1.mem_nhds ha)).continuousAt
  have hNear := (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
    (x₀ := a) (P := fun q n => Q (radialMap D.q q n)) (fun n hn => by
      have hc := hq.comp (x := (a,n)) continuous_fst.continuousAt
      have hMap : ContinuousAt (fun p : FlatFaceRayPoint => radialMap D.q p.1 p.2) (a,n) :=
        hc.fst.prodMk (hc.snd.smul continuous_snd.continuousAt)
      exact hMap (h ⟨n,hn⟩))
  exact hNear.mono fun _ h n => h n.val n.property

theorem seedMasterRegularSphere.eventually (hv : seedMasterRegularSphere D v a)
    (ha : a ∈ D.patch) : ∀ᶠ q in 𝓝 a, seedMasterRegularSphere D v q :=
  seedMaster_sphere_eventually ha (Q := fun p =>
    ContDiffAt ℝ 3 v.1 p ∧ ContDiffAt ℝ 3 v.2 p) fun n =>
    ((hv n).1.eventually (by simp)).and ((hv n).2.eventually (by simp))

private theorem projection_integrable {f : FlatFaceRayPoint → ℝ}
    (h : ∀ n : Angle, ContDiffAt ℝ 3 f (a,n.val)) :
    Integrable (fun n : Angle => f (a,n.val)) solid :=
  flatFace_integrableSphere_of_continuousAt (f := fun n => f (a,n)) fun n =>
    ((h n).comp n.val (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

private theorem projected_regular (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex) :
    let d := P.realize hχ hz
    a ∈ d.patch → seedMasterRegularSphere d v a →
    Integrable (fun n : Angle => dot3 (seedSphereBlock d v.1 (a,n.val))
      (sphereHess (H.atMode j) n.val)) solid ∧
    Integrable (fun n : Angle => seedSphereScalar d v.2 (a,n.val) * H.atMode j n.val) solid ∧
    Integrable (fun n : Angle => seedSphereShiftRead d H j v.1 (a,n.val)) solid ∧
    Integrable (fun n : Angle => seedRicciLapse d v.1 (a,n.val) * H.atMode j n.val) solid ∧
    Integrable (fun n : Angle => seedRicciClock d v.1 (a,n.val) * H.atMode j n.val) solid ∧
    Integrable (fun n : Angle => seedSphereOddShiftRead d H j v.1 (a,n.val)) solid ∧
    DifferentiableAt ℝ (seedMasterReadShift d H j v.1) a ∧
    DifferentiableAt ℝ (seedMasterReadOddShift d H j v.1) a := by
  intro d ha hv
  have hr := (d.chart.2.2.2 a ha).2.1
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hY (n : Angle) : ContDiffAt ℝ 3 (fun p : FlatFaceRayPoint => H.atMode j p.2) (a,n.val) :=
    (H.smooth j.degree j.component 3).contDiffAt.comp (a,n.val) contDiffAt_snd
  have hFields (n : Angle) := seedSphere_fields_contDiffAt d v.1 (p := (a,n.val)) ha
    (k := 3) (hv n).1 (P.seedSphere_V_contDiffAt hχ hz a ha 3)
  have hB (n : Angle) := seedSphere_block_contDiffAt d v.1 (p := (a,n.val)) ha (k := 3) (hv n).1
  have hU (n : Angle) := seedSphere_shiftRead_contDiffAt d H j v.1
    (p := (a,n.val)) (k := 3) (hn n) le_rfl (hFields n).2.2
  have hO (n : Angle) : ContDiffAt ℝ 3 (seedSphereOddShiftRead d H j v.1) (a,n.val) :=
    ContDiffAt.sum fun i _ => ((hFields n).2.2 i).mul
      ((seedOddCurl_contDiffAt H j i n.val).comp (a,n.val) contDiffAt_snd)
  refine ⟨projection_integrable (f := fun p => dot3 (seedSphereBlock d v.1 p)
    (sphereHess (H.atMode j) p.2)) ?_,
    projection_integrable (fun n => (seedSphere_scalar_contDiffAt d v.2
      (p := (a,n.val)) ha (k := 3) (hv n).2).mul (hY n)),
    projection_integrable hU, projection_integrable (fun n => (hFields n).1.mul (hY n)),
    projection_integrable (fun n => (hFields n).2.1.mul (hY n)),
    projection_integrable hO, (seedMaster_shift_smooth hr j hU).differentiableAt (by norm_num),
    (seedMaster_shift_smooth hr j hO).differentiableAt (by norm_num)⟩
  intro n
  have hn₀ := norm_ne_zero_iff.mp ((hn n).trans_ne one_ne_zero)
  unfold dot3
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hB n i k).mul
    ((seedTrace_hessian_smoothAt H j 3 hn₀ i k).comp (a,n.val) contDiffAt_snd)

private theorem seedMaster_project_add (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex) :
    let d := P.realize hχ hz
    let u := SeedMasterAmplitude.project d H j
    let o (m : Source) := seedMasterReadOddShift d H j m.1
    a ∈ d.patch → seedMasterRegularSphere d v a → seedMasterRegularSphere d w a →
    (u (v+w)).shear a = (u v).shear a + (u w).shear a ∧
    (u (v+w)).scalar a = (u v).scalar a + (u w).scalar a ∧
    (u (v+w)).shift a = (u v).shift a + (u w).shift a ∧
    (u (v+w)).lapse a = (u v).lapse a + (u w).lapse a ∧
    (u (v+w)).clock a = (u v).clock a + (u w).clock a ∧
    o (v+w) a = o v a + o w a := by
  intro d u o ha hv hw
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := projected_regular P hχ hz H j ha hv
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆,_⟩ := projected_regular P hχ hz H j ha hw
  simp only [u,o,SeedMasterAmplitude.project,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold seedMasterReadShear
    rw [← add_div,← integral_add h₁ k₁]
    congr 1
    refine integral_congr_ae (.of_forall fun n => ?_)
    simp only [d,dot3,seedSphereBlock,Canonical.Null.tangentBlock,Matrix.smul_apply,
      Matrix.of_apply,Pi.add_apply,
      seedBondi_pair_add,smul_eq_mul,mul_add,add_mul,Finset.sum_add_distrib]
  · unfold seedMasterReadScalar readScalar
    rw [← integral_add h₂ k₂]
    exact integral_congr_ae (.of_forall fun n => add_mul _ _ _)
  · unfold seedMasterReadShift
    rw [← add_div,← integral_add h₃ k₃]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun n => by simp only [d,seedSphereShiftRead,seedSphereShift,
      Canonical.Null.tangentMix,
      Pi.add_apply,seedBondi_pair_add,neg_add,add_mul,Finset.sum_add_distrib]
  · unfold seedMasterReadLapse readScalar
    rw [← integral_add h₄ k₄]
    exact integral_congr_ae (.of_forall fun n => by
      simp only [d,seedRicciLapse,Pi.add_apply,seedBondi_pair_add,neg_add,add_div,add_mul])
  · unfold seedMasterReadClock readScalar
    rw [← integral_add h₅ k₅]
    exact integral_congr_ae (.of_forall fun n => by
      simp only [seedRicciClock,seedRicciLapse,Pi.add_apply,seedBondi_pair_add]
      ring)
  · unfold seedMasterReadOddShift
    rw [← add_div,← integral_add h₆ k₆]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun n => by simp only [d,seedSphereOddShiftRead,seedSphereShift,
      Canonical.Null.tangentMix,
      Pi.add_apply,seedBondi_pair_add,neg_add,add_mul,Finset.sum_add_distrib]

end QG.Scalar.Measurements.Stations
