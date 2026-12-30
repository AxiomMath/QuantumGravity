import QG.Scalar.Fields.Peierls.WaitBoundaryVariation
import QG.Scalar.Fields.Peierls.WaitCausalCanonicalSlots
import QG.Scalar.Fields.Peierls.WaitLegendreCarrier

/-! Smooth compact spatial multiplier variations of the causal difference. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry.ADM
open private wait_regularADM from QG.Scalar.Fields.Peierls.WaitCausalCanonicalSlots

set_option maxHeartbeats 1200000

/-- The two causal Green fields give smooth lapse and shift variations
with a common compact spatial carrier at each interior date. -/
theorem wait_causalDifference_compact_multipliers {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (hrCarry : WaitSpatialCarrier d i ret) (haCarry : WaitSpatialCarrier d i adv)
    {t : ℝ} (ht : t ∈ interior d i) :
    let H := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun j p => waitShift e d i p j
    let M := (ret - adv).1
    let A := fun r : Space3 => boundaryLapseVariation N V M (t,r)
    let B := fun (j : Axis) (r : Space3) => boundaryShiftVariation H V M j (t,r)
    (ContDiff ℝ ∞ A ∧ HasCompactSupport A) ∧
      ∀ j, ContDiff ℝ ∞ (B j) ∧ HasCompactSupport (B j) := by
  intro H N V M A B
  let I := interior d i
  let S : Set Four := I ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  obtain ⟨U,hU⟩ := wait_openADM e hd hi
  have hSub : S ⊆ U ×ˢ univ := prod_mono hU.interior_subset subset_rfl
  have hMS : ContDiffOn ℝ ∞ M S := by
    apply (contDiffOn_infty.mpr fun n => (hr.1 n).1.sub (ha.1 n).1).mono
    exact fun p hp => hp.1
  have hAt (r : Space3) := hS.mem_nhds (show (t,r) ∈ S from ⟨ht,mem_univ _⟩)
  have hHS (r : Space3) : ContDiffAt ℝ ∞ H (t,r) :=
    contDiffAt_mat3_iff.mpr fun j k => ((hU.spatial_smooth j k).mono hSub).contDiffAt (hAt r)
  have hNS (r : Space3) : ContDiffAt ℝ ∞ N (t,r) :=
    (hU.lapse_smooth.mono hSub).contDiffAt (hAt r)
  have hQ (r : Space3) : ContDiffAt ℝ ∞ (admFrame V) (t,r) :=
    admFrame_smooth_at fun j => ((hU.shift_smooth j).mono hSub).contDiffAt (hAt r)
  have hFrame (r : Space3) (j k : Index) :
      ContDiffAt ℝ ∞ (fun p => frameMetric M (admFrame V) p j k) (t,r) := by
    have hQt : ContDiffAt ℝ ∞ (fun p => (admFrame V p)ᵀ) (t,r) :=
      contDiffAt_metric_iff.mpr fun j k => contDiffAt_metric_iff.mp (hQ r) k j
    exact contDiffAt_metric_iff.mp ((hQt.mul (hMS.contDiffAt (hAt r))).mul (hQ r)) j k
  have hSlice {f : Four → ℝ} (hf : ∀ r : Space3, ContDiffAt ℝ ∞ f (t,r)) :
      ContDiff ℝ ∞ (fun r : Space3 => f (t,r)) :=
    contDiff_iff_contDiffAt.mpr fun r => (hf r).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hA : ContDiff ℝ ∞ A := by
    apply hSlice
    intro r
    have hPos := (wait_regularADM e hd hi ht (p := (t,r))).positive.self_of_nhds.2
    have hDen : ContDiffAt ℝ ∞ (fun p => (2 : ℝ) * N p) (t,r) :=
      contDiffAt_const.mul (hNS r)
    exact (hFrame r 0 0).neg.div hDen (mul_ne_zero two_ne_zero hPos.ne')
  have hB (j : Axis) : ContDiff ℝ ∞ (B j) := by
    apply hSlice
    intro r
    have hDet := (wait_regularADM e hd hi ht (p := (t,r))).positive.self_of_nhds.1.det_pos
    have hInv := contDiffAt_mat3_iff.mp
      (mat3_inv_smooth_at (hHS r) (isUnit_iff_ne_zero.mpr hDet.ne'))
    unfold boundaryShiftVariation mulVec dotProduct
    exact ContDiffAt.sum fun k _ => (hInv j k).mul (hFrame r k.succ 0)
  have hspan : Icc t t ⊆ interior d i := by simpa using ht
  obtain ⟨R,hR⟩ := hrCarry hspan
  obtain ⟨L,hL⟩ := haCarry hspan
  let K := Metric.closedBall (0 : Space3) (max R L)
  have hz (r : Space3) (h : r ∉ K) : M (t,r) = 0 := by
    have hfar : max R L < ‖r‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using h
    have hret := (hR (t,r) (by simp) ((le_max_left ..).trans_lt hfar)).1.self_of_nhds
    have hadv := (hL (t,r) (by simp) ((le_max_right ..).trans_lt hfar)).1.self_of_nhds
    change ret.1 (t,r) - adv.1 (t,r) = 0
    rw [hret, hadv, sub_self]
  have hF (r : Space3) (h : r ∉ K) : frameMetric M (admFrame V) (t,r) = 0 := by
    simp only [frameMetric, hz r h, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨⟨hA, HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (max R L)) ?_⟩, fun j =>
    ⟨hB j, HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (max R L)) ?_⟩⟩
  · intro r hr
    change boundaryLapseVariation N V M (t,r) = 0
    simp [boundaryLapseVariation, hF r hr]
  · intro r hr
    change boundaryShiftVariation H V M j (t,r) = 0
    simp [boundaryShiftVariation, hF r hr, mulVec, dotProduct]

end QG.Scalar.Fields
