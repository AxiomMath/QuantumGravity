import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddAdjoint
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddRead
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

/-! The higher odd angular equation projected onto its literal tensor harmonic. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterEven_angular_ge seedMaster_integrate_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private oddEnergy_tensorWeight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private seedSphere_oddShiftRead_contDiffAt seedSphere_oddShiftRead_cut
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddRead

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Normalized odd shift read at an arbitrary point of the quotient chart. -/
def seedMasterReadOddShift (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, seedSphereOddShiftRead D H j v (a,n.val) ∂solid) / (a.2^2 * angular j)

theorem seedMasterReadOddShift_zero (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) :
    seedMasterReadOddShift D H j v (0,r) = seedProjectedOddShift D H j v r :=
  (seedProjectedOddShift_eq D H j v r).symm

private theorem seedMasterOddShear_read (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (q : QuotientPoint) :
    seedProjectedOddShear D H j v q / q.2^2 = (∫ n : Angle,
      dot3 (seedSphereBlock D v (q,n.val)) (oddHarmonic (H.atMode j) n.val) ∂solid) /
        (2 * angular j * (angular j - 2)) := by
  let Y (s : QuotientPoint × Space3) :=
    dot3 (seedSphereBlock D v s) (oddHarmonic (H.atMode j) s.2)
  have hPoint (n : Angle) : Y (q,n.val) =
      (q.2^2)⁻¹ * dot3 (QG.Canonical.Null.tangentBlock D v q n.val)
        (oddHarmonic (H.atMode j) n.val) := by
    change dot3 ((q.2^2)⁻¹ • _) _ = _
    simpa only [one_smul,mul_one] using dot3_scale ((q.2^2)⁻¹) 1
      (QG.Canonical.Null.tangentBlock D v q n.val) (oddHarmonic (H.atMode j) n.val)
  rw [integral_congr_ae (.of_forall hPoint),integral_const_mul]
  unfold seedProjectedOddShear
  simp only [div_eq_mul_inv]
  ring

private def seedMasterOddRead_symmHarmonic (H : Harmonics) (j : ModeIndex) (v : Vector3)
    (n : Space3) : ℝ :=
  dot3 (seedMasterSymmGradient v n) (oddHarmonic (H.atMode j) n)

private theorem seedMasterOddRead_adjoint (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {v : Vector3} (hv : ∀ n : Angle, ∀ i : Axis, ContDiffAt ℝ 1 (v i) n.val) :
    Integrable (fun n : Angle => seedMasterOddRead_symmHarmonic H j v n.val) solid ∧
      (∫ n : Angle, seedMasterOddRead_symmHarmonic H j v n.val ∂solid) =
        2 * (angular j - 2) * ∫ n : Angle, ∑ i : Axis, v i n.val * oddCurl (H.atMode j) n.val i ∂solid := by
  let U := ⋂ i : Axis, {n : Space3 | ContDiffAt ℝ 1 (v i) n}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_iff_mem_nhds.mpr fun n hn => (show ContDiffAt ℝ 1 (v i) n from hn).eventually (by simp)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => mem_iInter.mpr (hv ⟨n,hn⟩)
  have hVec (i : Axis) : ContDiffOn ℝ 1 (v i) U := fun _ hn =>
    (show ContDiffAt ℝ 1 (v i) _ from mem_iInter.mp hn i).contDiffWithinAt
  refine ⟨flatFace_integrableSphere_of_continuousAt fun n => ?_, ?_⟩
  · have hPart (i k : Axis) : ContDiffAt ℝ 0 (flatFaceSpherePartial (v k) i) n.val :=
      (flatFaceSpherePartial_smoothOn hU (m := 0) (hVec k) i).contDiffAt
        (hU.mem_nhds (hSphere n.property))
    unfold seedMasterOddRead_symmHarmonic seedMasterSymmGradient dot3
    simp only [Matrix.of_apply]
    exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
      ((hPart i k).add (hPart k i)).mul ((oddEnergy_tensorWeight_smooth H j n i k).of_le (by decide))).continuousAt
  · exact seedMasterSymmGradient_odd_adjoint hU hSphere H j hj hVec

/-- Project the pointwise angular equation on the original signed Green pair
against the odd tensor harmonic. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterOdd
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        j.type = .odd →
        (∀ {n : Space3}, ‖n‖ = 1 →
          let T := oddHarmonic (H.atMode j) n
          let y (q : QuotientPoint) := dot3 (seedSphereBlock D v.1 (q,n)) T
          let grad (i : Axis) := flatFaceSpherePartial (fun w => seedRicciLapse D v.1 (p,w)) i
          let m' (i : Axis) (w : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (p,w)
          2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * y q)) p =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv y q) p +
            D.k p * dot3 (Matrix.of fun i k =>
              flatFaceSpherePartial (grad k) i n + flatFaceSpherePartial (grad i) k n) T -
            dot3 (Matrix.of fun i k =>
              flatFaceSpherePartial (m' k) i n + flatFaceSpherePartial (m' i) k n) T) →
        let X (q : QuotientPoint) := seedProjectedOddShear D H j v.1 q / q.2^2
        let U := seedMasterReadOddShift D H j v.1
        2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * X q)) p =
          radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv X q) p -
          radialSliceDeriv (fun q => q.2^2 * U q) p := by
  intro D J R A hR hA ξ v hGauge _hBondi p hp H j hj hEquation X U
  let a := angular j
  let N := 2 * a * (a - 2)
  have hDegree : 2 ≤ j.degree := j.high (by simp [hj])
  have ha := seedMasterEven_angular_ge hDegree
  have ha0 : a ≠ 0 := by dsimp [a]; linarith
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha0) (by dsimp [a]; linarith)
  have hPatch := D.chart.1.mem_nhds hp
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :=
    (P.seedSphere_signed_regular hχ hz hR hA hGauge q hq n.val (hUnit n) k).1
  have hFields (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) (k : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := (q,n.val)) hq (hReg q hq n k)
      (P.seedSphere_V_contDiffAt hχ hz q hq k)
  let Y (s : QuotientPoint × Space3) :=
    dot3 (seedSphereBlock D v.1 s) (oddHarmonic (H.atMode j) s.2)
  have hY (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) : ContDiffAt ℝ 2 Y (q,n.val) := by
    unfold Y dot3
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
      (seedSphere_block_contDiffAt D v.1 (p := (q,n.val)) hq (hReg q hq n 2) i l).mul
        ((oddEnergy_tensorWeight_smooth H j n i l).comp (q,n.val) contDiffAt_snd)
  have hX (q : QuotientPoint) : X q = (∫ n : Angle, Y (q,n.val) ∂solid) / N :=
    seedMasterOddShear_read D H j v.1 q
  let lapse (n : Space3) := seedRicciLapse D v.1 (p,n)
  let grad := flatFaceSpherePartial lapse
  let m' (i : Axis) (n : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (p,n)
  have hLine (n : Space3) {k : ℕ} : ContDiffAt ℝ k (fun w : Space3 => (p,w)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  let Vℓ := {n : Space3 | ContDiffAt ℝ 2 lapse n}
  have hOpenℓ : IsOpen Vℓ := isOpen_iff_mem_nhds.mpr fun _ hs =>
    (show ContDiffAt ℝ 2 lapse _ from hs).eventually (by simp)
  have hSphereℓ : sphere (0 : Space3) 1 ⊆ Vℓ := fun n hn =>
    ((hFields p hp ⟨n,hn⟩ 2).1.comp n (hLine n))
  have hL : ContDiffOn ℝ 2 lapse Vℓ := fun _ hn =>
    (show ContDiffAt ℝ 2 lapse _ from hn).contDiffWithinAt
  have hGrad (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (grad i) n.val :=
    (flatFaceSpherePartial_smoothOn hOpenℓ (m := 1) hL i).contDiffAt
      (hOpenℓ.mem_nhds (hSphereℓ n.property))
  have hm' (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (m' i) n.val :=
    ((((hFields p hp n 2).2.2 i).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n.val (hLine n.val)
  obtain ⟨hGradInt,_⟩ := seedMasterOddRead_adjoint H j hDegree hGrad
  obtain ⟨hm'Int,hm'Adj⟩ := seedMasterOddRead_adjoint H j hDegree hm'
  have hGradRead : (∫ n : Angle, seedMasterOddRead_symmHarmonic H j grad n.val ∂solid) = 0 :=
    seedMasterSymmGradient_gradient_odd_zero hOpenℓ hSphereℓ H j hDegree hL
  have hShift (n : Angle) : ContDiffAt ℝ 1 (seedSphereOddShiftRead D H j v.1) (p,n.val) :=
    (seedSphere_oddShiftRead_contDiffAt D H j v.1 (p := (p,n.val))
      (hFields p hp n 2).2.2).of_le (by decide)
  have hShiftEq : (fun s => (p.1,s).2^2 * U (p.1,s)) =ᶠ[𝓝 p.2]
      fun s => (∫ n : Angle, seedSphereOddShiftRead D H j v.1 ((p.1,s),n.val) ∂solid) / a := by
    have hNear : ∀ᶠ s in 𝓝 p.2, (p.1,s) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hPatch
    filter_upwards [hNear] with s hs
    have hr : s ≠ 0 := (D.chart.2.2.2 (p.1,s) hs).2.1.ne'
    change s^2 * ((∫ n : Angle, seedSphereOddShiftRead D H j v.1 ((p.1,s),n.val) ∂solid) /
      (s^2 * a)) = _
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  have hShiftRead : (∫ n : Angle, seedMasterOddRead_symmHarmonic H j m' n.val ∂solid) =
      radialSliceDeriv (fun q => q.2^2 * U q) p * N := by
    unfold radialSliceDeriv
    rw [hShiftEq.deriv_eq, deriv_div_const, (flatRicciCut_integral_hasDerivAt hShift).deriv, hm'Adj]
    have hEq : (∫ n : Angle, flatRicciCutDerivative (seedSphereOddShiftRead D H j v.1) (p,n.val) ∂solid) =
        ∫ n : Angle, ∑ i : Axis, m' i n.val * oddCurl (H.atMode j) n.val i ∂solid :=
      integral_congr_ae (.of_forall fun n => seedSphere_oddShiftRead_cut D H j v.1 (p := (p,n.val))
        (fun i => ((hFields p hp n 1).2.2 i).differentiableAt_one))
    rw [hEq]
    change 2 * (a - 2) * _ = (_ / a) * (2 * a * (a - 2))
    field_simp [ha0]
  have h0 := seedMaster_integrate_wave D hp (P.seedSphere_V_contDiffAt hχ hz p hp 1)
    (Y := Y) (X := X) (L := 0) hN hX hY
    hGradInt hm'Int (by rw [zero_mul]; exact hGradRead) hShiftRead (fun n => hEquation (hUnit n))
  simpa only [mul_zero, add_zero] using h0

end QG.Scalar.Laboratory
