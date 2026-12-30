import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead

/-! Interior regularity of the scalar, even and odd harmonic coefficients on the signed chart. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex movePoints angular
  readScalar oddHarmonic)
open QG.Canonical.Null (polarGauge)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private seedTrace_integral_smoothAt seedTrace_project_shear_smoothAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private seedMasterOddShear_read from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead
open private oddEnergy_tensorWeight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_read_smooth {F : FlatFaceRayPoint → ℝ} {p : QuotientPoint}
    (H : Harmonics) (j : ModeIndex) (hF : ∀ n : Angle, ContDiffAt ℝ 3 F (p,n.val)) :
    ContDiffAt ℝ 3 (fun q => readScalar H j (fun n => F (q,n))) p :=
  seedTrace_integral_smoothAt (E := fun s => F s * H.atMode j s.2) 3
    (fun n => (hF n).mul ((H.smooth j.degree j.component 3).contDiffAt.comp (p,n.val) contDiffAt_snd))

private theorem seedMaster_shift_smooth {F : FlatFaceRayPoint → ℝ} {p : QuotientPoint}
    (hp : 0 < p.2) (j : ModeIndex) (hF : ∀ n : Angle, ContDiffAt ℝ 3 F (p,n.val)) :
    ContDiffAt ℝ 3 (fun q => (∫ n : Angle, F (q,n.val) ∂solid) / (q.2^2 * angular j)) p := by
  by_cases h : angular j = 0
  · simp only [h,mul_zero,div_zero]
    exact contDiffAt_const
  exact (seedTrace_integral_smoothAt 3 hF).div ((contDiffAt_snd.pow 2).mul contDiffAt_const)
    (mul_ne_zero (pow_ne_zero 2 hp.ne') h)

/-- The two radial constraints and the wave operators can be differentiated
on the open chart, including the zero angular eigenvalue. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterRegular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        ContDiffAt ℝ 3 (seedMasterReadShear D H j v.1) p ∧
        ContDiffAt ℝ 3 (seedMasterReadScalar D H j v.2) p ∧
        ContDiffAt ℝ 3 (seedMasterReadShift D H j v.1) p ∧
        ContDiffAt ℝ 3 (seedMasterReadLapse D H j v.1) p ∧
        ContDiffAt ℝ 3 (seedMasterReadClock D H j v.1) p ∧
        ContDiffAt ℝ 2 (fun q => seedProjectedOddShear D H j v.1 q / q.2^2) p ∧
        ContDiffAt ℝ 3 (seedMasterReadOddShift D H j v.1) p := by
  intro D J R A hR hA ξ v hGauge p hp H j
  have hr := (D.chart.2.2.2 p hp).2.1
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (n : Angle) (m : ℕ) := P.seedSphere_signed_regular hχ hz hR hA hGauge p hp n.val (hn n) m
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (p,n.val)) hp
    (hReg n 3).1 (P.seedSphere_V_contDiffAt hχ hz p hp 3)
  have hB (n : Angle) (m : ℕ) := seedSphere_block_contDiffAt D v.1 (p := (p,n.val)) hp (hReg n m).1
  refine ⟨(seedTrace_project_shear_smoothAt (W := seedSphereBlock D v.1)
      H j 3 (fun n => hB n 3)).div_const _,
    seedMaster_read_smooth H j (fun n => seedSphere_scalar_contDiffAt D v.2
      (p := (p,n.val)) hp (hReg n 3).2.1),
    seedMaster_shift_smooth hr j (fun n => seedSphere_shiftRead_contDiffAt D H j v.1
      (p := (p,n.val)) (k := 3) (hn n) le_rfl (hFields n).2.2),
    seedMaster_read_smooth H j (fun n => (hFields n).1),
    seedMaster_read_smooth H j (fun n => (hFields n).2.1),?_,?_⟩
  · let Y (s : FlatFaceRayPoint) :=
      dot3 (seedSphereBlock D v.1 s) (oddHarmonic (H.atMode j) s.2)
    have hY (n : Angle) : ContDiffAt ℝ 2 Y (p,n.val) := by
      unfold Y dot3
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
        (hB n 2 i l).mul ((oddEnergy_tensorWeight_smooth H j n i l).comp (p,n.val) contDiffAt_snd)
    rw [funext (seedMasterOddShear_read D H j v.1)]
    exact (seedTrace_integral_smoothAt 2 hY).div_const _
  · refine seedMaster_shift_smooth (F := seedSphereOddShiftRead D H j v.1) hr j ?_
    intro n
    exact ContDiffAt.sum fun i _ => ((hFields n).2.2 i).mul
      ((seedOddCurl_contDiffAt H j i n.val).comp (p,n.val) contDiffAt_snd)

end QG.Scalar.Laboratory
