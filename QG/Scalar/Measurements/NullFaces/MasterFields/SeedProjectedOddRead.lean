import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! Radial derivatives of the physical odd shift and shear projections. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null hiding tangentBlock tangentMix
open QG.Canonical.Null (Diamond tangentBlock tangentMix)
open QG.Scalar.Barriers (dot3_scale)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

/-- The actual shift contracted with the odd curl and normalized by the angular eigenvalue. -/
def seedProjectedOddShift (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (r : ℝ) : ℝ :=
  -(∫ n : Angle, ∑ i : Axis, tangentMix D v (0,r) n.val (1,0) i *
      oddCurl (H.atMode j) n.val i ∂solid) / (r^2 * angular j)

def seedSphereOddShiftRead (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Metric4)
    (p : QuotientPoint × Space3) : ℝ :=
  ∑ i : Axis, seedSphereShift D v i p * oddCurl (H.atMode j) p.2 i

/-- The unweighted read is the physical shift divided by no angular factor. -/
theorem seedProjectedOddShift_eq (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Metric4)
    (r : ℝ) : seedProjectedOddShift D H j v r =
      (∫ n : Angle, seedSphereOddShiftRead D H j v ((0,r),n.val) ∂solid) / (r^2*angular j) := by
  simp only [seedProjectedOddShift, seedSphereOddShiftRead, seedSphereShift, neg_mul, Finset.sum_neg_distrib,
    integral_neg]

private theorem seedSphere_oddShiftRead_contDiffAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {p : QuotientPoint × Space3}
    (hm : ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) p) :
    ContDiffAt ℝ 2 (seedSphereOddShiftRead D H j v) p := by
  exact ContDiffAt.sum fun i _ => (hm i).mul
    (((seedOddCurl_contDiffAt H j i p.2).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).comp p contDiffAt_snd)

private theorem seedSphere_oddShiftRead_cut (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {p : QuotientPoint × Space3}
    (hm : ∀ i, DifferentiableAt ℝ (seedSphereShift D v i) p) :
    flatRicciCutDerivative (seedSphereOddShiftRead D H j v) p =
      ∑ i : Axis, flatRicciCutDerivative (seedSphereShift D v i) p * oddCurl (H.atMode j) p.2 i := by
  have hG (i : Axis) := (seedOddCurl_contDiffAt H j i p.2).differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (seedSphereOddShiftRead D H j v) p := by
    unfold seedSphereOddShiftRead
    exact DifferentiableAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hm i).fun_mul ((hG i).comp p differentiableAt_snd)
  exact (flatRicci_cutDerivative_hasDerivAt hd).unique
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (flatRicci_cutDerivative_hasDerivAt (hm i)).mul_const (oddCurl (H.atMode j) p.2 i))

/-- The true shift momentum has its ordinary derivative given by the
mixed flux of the same field. This identity retains the derivative of k. -/
theorem seedSphere_oddMixedFlux_hasDerivAt_at (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (hk : D.k (u,r) ≠ 0)
    (hK : DifferentiableAt ℝ (fun s => D.k (u,s)) r)
    (hm : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((u,s),n.val)) :
    let shift (s : ℝ) := (∫ n : Angle, seedSphereOddShiftRead D H j v ((u,s),n.val) ∂solid) /
      (s^2 * angular j)
    HasDerivAt (fun s => s^4*deriv shift s / D.k (u,s))
      (r^2/angular j * ∫ n : Angle, ∑ i : Axis, seedSphereMixedFluxAt D v (u,r) i n.val *
        oddCurl (H.atMode j) n.val i ∂solid) r := by
  exact seedSphere_mixedFluxRead_hasDerivAt D j v (fun i n => oddCurl (H.atMode j) n i)
    hr ha hk hK (fun n i =>
      (seedOddCurl_contDiffAt H j i n.val).of_le (by decide)) hm

/-- The odd shift momentum derivative on the marked cut. -/
theorem seedSphere_oddMixedFlux_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (hk : D.k (0,r) ≠ 0)
    (hK : DifferentiableAt ℝ (fun s => D.k (0,s)) r)
    (hm : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((0,s),n.val)) :
    HasDerivAt (fun s => s^4*deriv (seedProjectedOddShift D H j v) s / D.k (0,s))
      (r^2/angular j * ∫ n : Angle, ∑ i : Axis, seedSphereMixedFlux D v r i n.val *
        oddCurl (H.atMode j) n.val i ∂solid) r := by
  rw [show seedProjectedOddShift D H j v = _ from funext (seedProjectedOddShift_eq D H j v)]
  exact seedSphere_oddMixedFlux_hasDerivAt_at D H j v hr ha hk hK hm

def seedProjectedOddShear (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, dot3 (tangentBlock D v a n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) /
    (2 * angular j * (angular j - 2))

private theorem seedOddHarmonic_contDiffAt (H : Harmonics) (j : ModeIndex) {n : Space3}
    (hn : n ≠ 0) (i l : Axis) :
    ContDiffAt ℝ 1 (fun w => oddHarmonic (H.atMode j) w i l) n := by
  simp only [oddHarmonic, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.neg_apply]
  exact (ContDiffAt.sum fun k _ =>
    (((crossMatrix_smooth i k).contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ 3)).neg.mul
      (facePolar_sphereHessContDiffAt H j hn k l))).add
    (ContDiffAt.sum fun k _ =>
      (((crossMatrix_smooth l k).contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ 3)).neg.mul
        (facePolar_sphereHessContDiffAt H j hn k i)))

private theorem seedSphere_oddBlock_read (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (ha₂ : angular j - 2 ≠ 0) :
    (∫ n : Angle, dot3 (seedSphereBlock D v ((u,r),n.val)) (oddHarmonic (H.atMode j) n.val) ∂solid) =
      (2 * angular j * (angular j - 2)) * (seedProjectedOddShear D H j v (u,r) / r^2) := by
  have he (n : Angle) :
      dot3 (seedSphereBlock D v ((u,r),n.val)) (oddHarmonic (H.atMode j) n.val) =
        (r^2)⁻¹ * dot3 (tangentBlock D v (u,r) n.val) (oddHarmonic (H.atMode j) n.val) := by
    change dot3 ((r^2)⁻¹ • _) _ = _
    simpa only [one_smul,mul_one] using dot3_scale ((r^2)⁻¹) 1
      (tangentBlock D v (u,r) n.val) (oddHarmonic (H.atMode j) n.val)
  rw [integral_congr_ae (.of_forall he), integral_const_mul, seedProjectedOddShear]
  field_simp [hr,ha,ha₂]

theorem seedSphere_oddBlockJet_hasDerivAt_at (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (ha₂ : angular j - 2 ≠ 0)
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v p i l) ((u,r),n.val)) :
    HasDerivAt (fun s => (2 * angular j * (angular j - 2)) *
      (seedProjectedOddShear D H j v (u,s) / s^2))
      (∫ n : Angle, dot3 (seedSphereBlockJet D v ((u,r),n.val))
        (oddHarmonic (H.atMode j) n.val) ∂solid) r := by
  have hH (n : Angle) (i l : Axis) : ContDiffAt ℝ 1 (fun w => oddHarmonic (H.atMode j) w i l) n.val :=
    seedOddHarmonic_contDiffAt H j
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)) i l
  refine (seedSphere_blockRead_hasDerivAt D v (oddHarmonic (H.atMode j)) hH hB).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact (seedSphere_oddBlock_read D H j v hs ha ha₂).symm

theorem seedSphere_oddBlockJet_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (ha₂ : angular j - 2 ≠ 0)
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v p i l) ((0,r),n.val)) :
    HasDerivAt (fun s => (2 * angular j * (angular j - 2)) *
      (seedProjectedOddShear D H j v (0,s) / s^2))
      (∫ n : Angle, dot3 (seedSphereBlockJet D v ((0,r),n.val))
        (oddHarmonic (H.atMode j) n.val) ∂solid) r :=
  seedSphere_oddBlockJet_hasDerivAt_at D H j v hr ha ha₂ hB

end QG.Scalar.Laboratory
