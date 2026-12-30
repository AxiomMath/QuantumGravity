import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddVertex
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisMetric
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddProfile

/-! The odd action-normalized master equation and its exact affine face value. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Harmonics ModeIndex QuotientPoint angular radialMap movePoints)
open QG.Canonical.Null (Diamond polarGauge Bondi oddProfile)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterOddVertex_eq_jets from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddVertex

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The odd invariant in the units of the canonical profile. -/
def seedMasterOddField (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (p : QuotientPoint) : ℝ :=
  -(Real.sqrt (angular j / (angular j - 2)) / Real.sqrt (c.gamma*c.hbar)) *
    seedMasterOddQ D (seedMasterReadOddShift D H j v) p / p.2

/-- The regular signed move gives a solution on all leaves. Its restriction
to the marked ray equals the curl read of the original metric variation. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterOddField
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {K : FlatFaceRayPoint → Tensor},
      (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) →
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd →
        let Z := seedMasterOddField D H j v.1
        let d (p : QuotientPoint) := D.V p / p.2
        let Y (q : QuotientPoint) := seedProjectedOddShear D H j v.1 q / q.2^2
        let U := seedMasterReadOddShift D H j v.1
        ContDiffOn ℝ 2 Z D.patch ∧
        (∀ p ∈ D.patch, seedMasterOddDefect D (angular j) Y U p = 0 ∧
          2 * radialSliceDeriv (angularSliceDeriv Z) p =
            radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) p -
            (angular j * D.k p - 3 * (D.k p - d p)) * Z p / p.2^2) ∧
        (∃ F : QuotientPoint → ℝ, (∀ u ∈ P.U, ContDiffAt ℝ 1 F (u,0)) ∧
          ∀ p ∈ D.patch, Z p = p.2^3 * F p) ∧
        ∀ r ∈ Ioc 0 D.rim, Z (0,r) = oddProfile D H (A-R).1 j r := by
  intro D J R A hR hA ξ v hGauge hBondi K hK hMetric H j hj Z d Y U
  let a := angular j
  let scale := -(Real.sqrt (a / (a-2)) / Real.sqrt (c.gamma*c.hbar))
  have hReg (p : QuotientPoint) (hp : p ∈ D.patch) :=
    (P.signedGreen_seedMasterRegular hχ hz hR hA hGauge hp H j).2.2.2.2.2
  have hY : ContDiffOn ℝ 2 Y D.patch := fun p hp => (hReg p hp).1.contDiffWithinAt
  have hU : ContDiffOn ℝ 3 U D.patch := fun p hp => (hReg p hp).2.contDiffWithinAt
  obtain ⟨_,_,_,_,Y₀,U₀,h₀,he⟩ := P.seedMaster_axisMetric hχ hz hK hMetric H j
  let X₀ (q : QuotientPoint) := q.2^2 * Y₀ q
  let W₀ (q : QuotientPoint) := q.2 * U₀ q
  have hX₀ (u : ℝ) (hu : u ∈ P.U) : ContDiffAt ℝ 2 X₀ (u,0) :=
    (contDiffAt_snd.pow 2).mul (h₀ u hu).2.2.2.2.1
  have hW₀ (u : ℝ) (hu : u ∈ P.U) : ContDiffAt ℝ 2 W₀ (u,0) :=
    contDiffAt_snd.mul (h₀ u hu).2.2.2.2.2
  have hXe : EqOn Y X₀ D.patch := fun q hq => (he q hq).2.2.2.2.1
  have hWe : EqOn U W₀ D.patch := fun q hq => (he q hq).2.2.2.2.2
  have hQ (p : QuotientPoint) (hp : p ∈ D.patch) :=
    P.signedGreen_seedMasterOddMixed hχ hz hR hA hGauge hBondi hp H j hj
  have hShape (p : QuotientPoint) (hp : p ∈ D.patch) :=
    (P.signedGreen_seedMasterShape hχ hz hR hA hGauge hBondi hp H j).2.2 hj
  have hZero := P.seedMasterOddDefect_zero hχ hz a hY hU hQ hShape X₀ W₀ hX₀ hW₀ hXe hWe
  refine ⟨?_,fun p hp => ⟨hZero p hp,
    P.seedMasterOddWave hχ hz a hY hU hQ hShape hp (hZero p hp) scale⟩,?_,?_⟩
  · intro p hp
    have hC : ContDiffAt ℝ 2 (seedMasterOddQ D U) p :=
      seedMasterOddQ_contDiffAt D hp (hReg p hp).2
    exact ((contDiffAt_const.mul hC).div contDiffAt_snd (D.chart.2.2.2 p hp).2.1.ne').contDiffWithinAt
  · refine ⟨fun q => scale * radialSliceDeriv W₀ q / D.k q,?_,?_⟩
    · intro u hu
      have hp : (u,0) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
      have hk : ContDiffAt ℝ 1 D.k (u,0) :=
        (contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp)
      exact (contDiffAt_const.mul (radialSliceDeriv_contDiffAt (m := 1) (hW₀ u hu))).div hk
        (P.fields.k_pos _ hp).ne'
    · intro p hp
      change scale * (p.2^4 * radialSliceDeriv U p / D.k p) / p.2 = _
      rw [(seedMasterOddVertex_eq_jets D.chart.1 hWe hp).1]
      field_simp [(D.chart.2.2.2 p hp).2.1.ne',(D.chart.2.2.2 p hp).1.ne']
  · intro r hr
    have hShift : radialSliceDeriv U (0,r) = deriv (seedProjectedOddShift D H j v.1) r := by
      change deriv (fun s => seedMasterReadOddShift D H j v.1 (0,s)) r = _
      simp_rw [seedMasterReadOddShift_zero]
    rw [P.signedGreen_oddProfile_shift hχ hz hR hA hGauge hBondi H j hj r hr]
    change scale * (r^4 * radialSliceDeriv U (0,r) / D.k (0,r)) / r = _
    rw [hShift]
    dsimp only [scale,a]
    field_simp [hr.1.ne']
    ring

end QG.Scalar.Laboratory
