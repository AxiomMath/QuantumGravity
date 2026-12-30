import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClock
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

/-! The radial clock and lapse constraints on the signed Green chart. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterRead_project seedMasterRead_project_radial seedMasterRead_ray_hasDerivAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRead
open private seedMasterEven_shear_integral from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private seedSphere_project_trace from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClock
open private SeedDiamondRawInputs.seedRicci_lapse_row
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedRadial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterClock_read_radial (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {p : QuotientPoint}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (p,n.val)) :
    radialSliceDeriv (seedMasterRead_project H j F) p =
      readScalar H j (fun n => radialSliceDeriv (fun q => F (q,n)) p) := by
  rw [seedMasterRead_project_radial H j hF]
  refine integral_congr_ae (.of_forall fun n => ?_)
  exact congrArg (· * H.atMode j n.val)
    (seedMasterRead_ray_hasDerivAt (hF n).differentiableAt_one
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm

/-- The angular trace gives the clock constraint in every mode at every
point of the signed chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterClock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        let w := seedMasterReadClock D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let X := seedMasterReadShear D H j v.1
        let U := seedMasterReadShift D H j v.1
        2 * radialSliceDeriv w p =
          (2 + angular j) * D.k p * ℓ p +
          D.k p * (angular j * (angular j - 2)) * X p -
          angular j * radialSliceDeriv (fun q => q.2^4 * U q) p / p.2^2 := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j w ℓ X U
  let L (n : Space3) := seedRicciLapse D v.1 (p,n)
  let B (n : Space3) := seedSphereBlock D v.1 (p,n)
  let T := seedSphereClockFluxAt D v.1 p
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hr : p.2 ≠ 0 := (D.chart.2.2.2 p hp).2.1.ne'
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hFields (n : Space3) (hn : ‖n‖ = 1) (k : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := (p,n)) hp (hReg p hp n hn k).1
      (P.seedSphere_V_contDiffAt hχ hz p hp k)
  have hLine (n : Space3) {k : ℕ} : ContDiffAt ℝ k (fun y : Space3 => (p,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hDiffL (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 2 L n :=
    (hFields n hn 2).1.comp n (hLine n)
  have hDiffB (n : Space3) (hn : ‖n‖ = 1) (i l : Axis) :
      ContDiffAt ℝ 2 (fun n => B n i l) n :=
    (seedSphere_block_contDiffAt D v.1 (p := (p,n)) hp (hReg p hp n hn 2).1 i l).comp n
      (hLine n)
  have hDiffT (n : Space3) (hn : ‖n‖ = 1) (i : Axis) : ContDiffAt ℝ 1 (T i) n := by
    have hm := (hFields n hn 2).2.2 i
    have hd := ((hm.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n (hLine n)
    have hh := (hm.of_le (show (1:ℕ∞ω) ≤ 2 by decide)).comp n (hLine n)
    exact hd.add ((contDiffAt_const.mul hh).div_const p.2)
  let V : Set Space3 := {n | ContDiffAt ℝ 2 L n ∧
    (∀ i l : Axis, ContDiffAt ℝ 2 (fun y => B y i l) n) ∧ ∀ i : Axis, ContDiffAt ℝ 1 (T i) n}
  have hOpen : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hn =>
    (hn.1.eventually (by decide)).and
      ((eventually_all.mpr fun i => eventually_all.mpr fun l => (hn.2.1 i l).eventually (by decide)).and
        (eventually_all.mpr fun i => (hn.2.2 i).eventually (by decide)))
  have hSphere : sphere (0 : Space3) 1 ⊆ V := fun n hn => by
    have h := mem_sphere_zero_iff_norm.mp hn
    exact ⟨hDiffL n h,hDiffB n h,hDiffT n h⟩
  have hTrace := seedSphere_project_trace (k := D.k p)
    (v := fun n => radialSliceDeriv (fun q => seedRicciClock D v.1 (q,n)) p) hOpen hSphere H j
    (fun _ hn => hn.1.contDiffWithinAt)
    (fun i _ hn => (hn.2.2 i).contDiffWithinAt) (fun i l _ hn => (hn.2.1 i l).contDiffWithinAt)
    (fun n => (seedSphere_block_screen D v.1 hp (hUnit n)
      (hReg p hp n.val (hUnit n) 2).2.2 hBondi).2)
    (fun n => P.signedGreen_seedSphere_clock_at hχ hz hR hA hGauge hBondi
      (u := p.1) (r := p.2) hp n.val (hUnit n))
  have hClock : radialSliceDeriv w p =
      readScalar H j (fun n => radialSliceDeriv (fun q => seedRicciClock D v.1 (q,n)) p) :=
    seedMasterClock_read_radial H j (fun n => (hFields n.val (hUnit n) 1).2.1)
  have hFlux : (∫ n : Angle, ∑ i : Axis, T i n.val * sphereGradient (H.atMode j) n.val i ∂solid) =
      angular j * radialSliceDeriv (fun q => q.2^4 * U q) p / p.2^2 :=
    seedSphere_clockFlux_read_at D H j v.1 (u := p.1) hr
      (fun n => (hFields n.val (hUnit n) 1).2.2)
  rw [← hClock, hFlux, seedMasterEven_shear_integral D H j v.1 p] at hTrace
  rw [← mul_assoc (D.k p) (angular j * (angular j - 2))] at hTrace
  exact hTrace

/-- The radial lapse constraint is the projected signed (rr) equation. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterLapse
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        let ℓ := seedMasterReadLapse D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        radialSliceDeriv ℓ p =
          (c.gamma / 2) * p.2 * radialSliceDeriv D.φ p * radialSliceDeriv ψ p := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j ℓ ψ
  let L := seedRicciLapse D v.1
  let F := seedSphereScalar D v.2
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (n : Angle) := P.seedSphere_signed_regular hχ hz hR hA hGauge p hp n.val (hUnit n) 1
  have hL (n : Angle) : ContDiffAt ℝ 1 L (p,n.val) :=
    (seedSphere_fields_contDiffAt D v.1 (p := (p,n.val)) hp (hReg n).1
      (P.seedSphere_V_contDiffAt hχ hz p hp 1)).1
  have hF (n : Angle) : ContDiffAt ℝ 1 F (p,n.val) :=
    seedSphere_scalar_contDiffAt D v.2 (p := (p,n.val)) hp (hReg n).2.1
  change radialSliceDeriv (seedMasterRead_project H j L) p =
    (c.gamma / 2) * p.2 * radialSliceDeriv D.φ p *
      radialSliceDeriv (seedMasterRead_project H j F) p
  rw [seedMasterClock_read_radial H j hL, seedMasterClock_read_radial H j hF]
  unfold readScalar
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun n => ?_)
  have hRow := (SeedDiamondRawInputs.seedRicci_lapse_row P hχ hz hR hA hGauge hBondi (u := p.1) (r := p.2)
    hp (hUnit n)).deriv
  change radialSliceDeriv (fun q => L (q,n.val)) p =
    (c.gamma / 2) * p.2 * radialSliceDeriv D.φ p * radialSliceDeriv (fun q => F (q,n.val)) p at hRow
  let C := (c.gamma / 2) * p.2 * radialSliceDeriv D.φ p
  change radialSliceDeriv (fun q => L (q,n.val)) p * H.atMode j n.val =
    C * (radialSliceDeriv (fun q => F (q,n.val)) p * H.atMode j n.val)
  rw [hRow, mul_assoc C]

end QG.Scalar.Laboratory
