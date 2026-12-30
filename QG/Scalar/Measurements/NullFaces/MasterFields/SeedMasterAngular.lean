import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularRadial
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularSource

/-! The actual trace-free angular field equation on all leaves of the signed chart. -/

noncomputable section

open Filter Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Geometry.Gauge (pullMetric)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def seedMasterCross (O : Space3 ≃ₗᵢ[ℝ] Space3) : Mat3 :=
  Matrix.of fun i j => O (axis 1) i * O (axis 2) j

private theorem seedMasterCross_pair (O : Space3 ≃ₗᵢ[ℝ] Space3) (B : Mat3) :
    dot3 B (seedMasterCross O) =
      ∑ i : Axis, ∑ j : Axis, O (axis 1) i * B i j * O (axis 2) j := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [seedMasterCross,Matrix.of_apply]
    ring

private theorem SeedDiamondRawInputs.seedMasterAngular_cross
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ O : Space3 ≃ₗᵢ[ℝ] Space3,
        let n := O (axis 0)
        let grad (i : Axis) := flatFaceSpherePartial (fun y => seedRicciLapse D v.1 (a,y)) i
        let m₁ (i : Axis) (y : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (a,y)
        let y (q : QuotientPoint) := dot3 (seedSphereBlock D v.1 (q,n)) (seedMasterCross O)
        seedMasterWave D.V y a = ∑ i : Axis, ∑ j : Axis, O (axis 1) i *
          (D.k a * seedMasterSymmGradient grad n i j - seedMasterSymmGradient m₁ n i j) *
          O (axis 2) j := by
  intro D J R A hR hA ξ v hGauge hBondi a ha O n grad m₁ y
  let p := facePastArealPole a.1 a.2
  let K := pullMetric (flatRicci_chart D.q O) v.1
  let S (q : Four) := K q 2 3
  have hn : ‖n‖ = 1 := by simp [n,axis]
  have hry := (D.chart.2.2.2 a ha).2
  have hV : HasDerivAt (fun r => D.V (a.1,r)) (D.k a) a.2 :=
    P.fields.radialEinstein a ⟨ha.1,ha.2.1⟩ hry.1
  have hM := (P.seedSphere_signed_regular hχ hz hR hA hGauge a ha n hn 2).1
  have hy : ContDiffAt ℝ 2 y a := by
    unfold y dot3
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((seedSphere_block_contDiffAt D v.1 (p := (a,n)) ha hM i j).comp a
        (contDiffAt_id.prodMk contDiffAt_const)).mul contDiffAt_const
  have hS : ContDiffAt ℝ 2 S p := contDiffAt_metric_iff.mp
    (P.signedGreen_seedFluxPole_direction hχ hz hR hA hGauge hBondi O ha).2.1 2 3
  have hEq : ∀ᶠ q in 𝓝 a, S (facePastArealPole q.1 q.2) = 4*q.2^2*y q := by
    filter_upwards [D.chart.1.mem_nhds ha] with q hq
    have h := (P.signedGreen_seedFluxPole_direction hχ hz hR hA hGauge hBondi O hq)
    dsimp only [y]
    rw [seedMasterCross_pair]
    exact (h.2.2.2.2.2.2.2 0 1).1
  have hWave := seedMasterWave_chart hry.1 hV hy hS hEq
  have hRicci := P.signedGreen_seedMasterAngularChart hχ hz hR hA hGauge hBondi O ha
  have hSource := P.signedGreen_seedMasterAngularSource hχ hz hR hA hGauge hBondi O ha
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [hWave,hRicci,← hSource]
  ring

/-- At each direction the angular equation holds against every symmetric
trace-free screen test, in particular both physical parities. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterAngular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ {n : Space3}, ‖n‖ = 1 →
        ∀ (T : Mat3), Tᵀ = T → TTproject n T = T →
        let y (q : QuotientPoint) := dot3 (seedSphereBlock D v.1 (q,n)) T
        let grad (i : Axis) := flatFaceSpherePartial (fun w => seedRicciLapse D v.1 (a,w)) i
        let m₁ (i : Axis) (w : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (a,w)
        2*a.2*radialSliceDeriv (angularSliceDeriv (fun q => q.2*y q)) a =
          radialSliceDeriv (fun q => q.2*D.V q*radialSliceDeriv y q) a +
            D.k a * dot3 (seedMasterSymmGradient grad n) T -
            dot3 (seedMasterSymmGradient m₁ n) T := by
  intro D J R A hR hA ξ v hGauge hBondi a ha n hn T hT htt y grad m₁
  let B (q : QuotientPoint) := seedSphereBlock D v.1 (q,n)
  let C := Matrix.of (seedMasterWave D.V (fun q i j => B q i j) a)
  let F := D.k a • seedMasterSymmGradient grad n - seedMasterSymmGradient m₁ n
  have hV : ContDiffAt ℝ 1 D.V a := P.seedSphere_V_contDiffAt hχ hz a ha 1
  have hM := (P.seedSphere_signed_regular hχ hz hR hA hGauge a ha n hn 2).1
  have hB (i j : Axis) : ContDiffAt ℝ 2 (fun q => B q i j) a :=
    (seedSphere_block_contDiffAt D v.1 (p := (a,n)) ha hM i j).comp a
      (contDiffAt_id.prodMk contDiffAt_const)
  have hCross (O : Space3 ≃ₗᵢ[ℝ] Space3) (hO : O (axis 0) = n) :
      dot3 C (seedMasterCross O) = dot3 F (seedMasterCross O) := by
    have h := P.seedMasterAngular_cross hχ hz hR hA hGauge hBondi ha O
    rw [hO] at h
    rw [show dot3 C (seedMasterCross O) = seedMasterWave D.V
      (fun q => dot3 (B q) (seedMasterCross O)) a from (seedMasterWave_dot hV hB _).symm,
      seedMasterCross_pair]
    exact h
  have hZero : dot3 (C-F) T = 0 := by
    apply seedMaster_screen_zero hn _ T hT htt
    intro O hO
    rw [← seedMasterCross_pair]
    simp only [dot3,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hCross O hO)
  have hY : seedMasterWave D.V y a = dot3 C T := seedMasterWave_dot hV hB T
  simp only [seedMasterWave,smul_eq_mul] at hY
  have hCF : dot3 C T = D.k a * dot3 (seedMasterSymmGradient grad n) T -
      dot3 (seedMasterSymmGradient m₁ n) T := by
    simp only [F,dot3,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      sub_mul,mul_assoc,Finset.sum_sub_distrib] at hZero
    simp only [dot3,Finset.mul_sum]
    exact sub_eq_zero.mp hZero
  linarith only [hY,hCF]

end QG.Scalar.Laboratory
