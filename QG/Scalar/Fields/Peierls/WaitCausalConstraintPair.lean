import QG.Scalar.Fields.Peierls.WaitCompactAffineSlice
import QG.Scalar.Fields.Peierls.WaitCompactGaugePair
import QG.Scalar.Fields.Peierls.WaitPeierlsLateSlice

/-! The compact causal difference annihilates the restoring gauge generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry.Hamiltonian QG.Canonical.ProperChange QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry (sobolevCutoff)

/-- At any interior date the homogeneous compact causal difference pairs
to zero with the uncut Hamiltonian gauge generator on the same wait.
Compact spatial support supplies both integrability and exact cutoff
stabilization on spatial Lebesgue measure. -/
theorem wait_causalDifference_constraintGaugePair {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J r a : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    {t : ℝ} (ht : t ∈ interior d i) {m : Function3} {Y : Vector3}
    (hm : ContDiff ℝ 3 m) (hY : ∀ i, ContDiff ℝ 2 (Y i)) :
    let z := sliceFields c (sliceData c (waitDevelopment e d i) t)
    let U (y : Space3) := boundaryLegendreDirection c (Canonical.waitMetric e d i)
      (Canonical.waitScalar e d i) (r - a) (t,y)
    Integrable (fun y => pairing (generator c z slicePotentials m Y y) (U y)) ∧
      fullCanonicalForm (generator c z slicePotentials m Y) U = 0 := by
  let I := interior d i
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let U := r - a
  let S := I ×ˢ (univ : Set Space3)
  let z := sliceFields c (sliceData c (waitDevelopment e d i) t)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hReg := wait_development_regular e hd hi
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => g q i j) S :=
    contDiffOn_infty.mpr fun n => hReg.metric i j n
  have hφ : ContDiffOn ℝ ∞ φ S := contDiffOn_infty.mpr hReg.scalar
  have hUM : ContDiffOn ℝ ∞ U.1 S := contDiffOn_infty.mpr fun n =>
    ((hr.1 n).1.sub (ha.1 n).1).mono fun _ h => h.1
  have hU₁ (i j : Index) : ContDiffOn ℝ ∞ (fun q => U.1 q i j) S := fun q hq =>
    ((contDiffAt_metric_iff.mp (hUM.contDiffAt (hS.mem_nhds hq))) i j).contDiffWithinAt
  have hU₂ : ContDiffOn ℝ ∞ U.2 S := contDiffOn_infty.mpr fun n =>
    ((hr.1 n).2.sub (ha.1 n).2).mono fun _ h => h.1
  have hSpan : Icc t t ⊆ I := by simpa using ht
  obtain ⟨R,hR⟩ := hrCarry hSpan
  obtain ⟨A,hA⟩ := haCarry hSpan
  let K := Metric.closedBall (0 : Space3) (max R A)
  have hCompact (y : Space3) (hy : y ∉ K) : U.1 (t,y) = 0 := by
    have hFar : max R A < ‖y‖ := by
      simpa only [K,Metric.mem_closedBall,dist_zero_right,not_le] using hy
    change r.1 (t,y) - a.1 (t,y) = 0
    rw [(hR (t,y) (by simp) ((le_max_left ..).trans_lt hFar)).1.self_of_nhds,
      (hA (t,y) (by simp) ((le_max_right ..).trans_lt hFar)).1.self_of_nhds]
    simp only [Pi.zero_apply,sub_self]
  have hEuler (y : Space3) : HasDerivAt (fun s : ℝ => fieldEq c (g + s • U.1) (φ + s • U.2) (t,y)) 0 0 := by
    have h := wait_causalDifference_movePoints_homogeneous e hd hi hr ha
      (X := (0 : Four → Four)) contDiffOn_const (t,y) ht
    change HasDerivAt (fun s : ℝ => fieldEq c (g + s • (Null.movePoints g φ U 0).1)
      (φ + s • (Null.movePoints g φ U 0).2) (t,y)) 0 0 at h
    rwa [movePoints_zero] at h
  have hBase : affineLegendreSlice c g φ U t 0 = sliceData c (waitDevelopment e d i) t := by
    unfold affineLegendreSlice
    rw [affineMetric_zero,affineScalar_zero]
    refine Prod.ext rfl (Prod.ext (funext fun y => ?_) rfl)
    have h := hReg.signature (t,y) ⟨ht,mem_univ y⟩
    exact boundaryGeometricMomentum_eq_densitized c g (t,y) h.1 h.2.1 h.2.2
  have hC : SliceConstrained c (affineLegendreSlice c g φ U t 0) := by
    rw [hBase]
    exact wait_development_sliceConstrained e hd hi ht
  apply wait_causalDifferenceLegendre_gaugePair e hd hi hr ha hrCarry haCarry ht
  intro n
  have hPair := fullCanonicalForm_of_compact_homogeneous_slice isOpen_Ioo hg hφ hU₁ hU₂
    (fun q hq => ⟨(hReg.signature q ⟨hq,mem_univ _⟩).1,(hr.2 q hq).1.sub (ha.2 q hq).1⟩)
    (fun _ hq => actualWait_positive_blocks hd hi hq) ht (isCompact_closedBall _ _) hCompact
    (fun _ => wait_fieldEq_interior e hd hi ht) hEuler hC
    ((sobolevCutoff n).contDiff.mul hm) (sobolevCutoff n).hasCompactSupport.mul_right
    (fun j => (sobolevCutoff n).contDiff.mul (hY j))
    (fun _ => (sobolevCutoff n).hasCompactSupport.mul_right)
  simpa only [hBase,compactGaugeDirection] using hPair

end QG.Scalar.Fields
