import QG.Scalar.Fields.Peierls.WaitBoundarySlice

/-! The geometric Legendre boundary form for the actual causal difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Geometry.Hamiltonian (pairing)
open QG.Canonical.Energy (spatialBlock_assemble)

/-- The actual reconstructed wait has positive spatial block and strictly
positive squared lapse on all interior slices. -/
theorem actualWait_positive_blocks {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) {p : Four}
    (hp : p.1 ∈ interior d i) :
    (spatialBlock (Canonical.waitMetric e d i p)).PosDef ∧
      0 < blockLapseSq (Canonical.waitMetric e d i p) := by
  have hy := segment_branch e hd hi hp
  have hz := (e.constrained _ hy.ball hy.smooth).1
  have hr := Canonical.Energy.regularPoint_of_stationary hz hy.smooth
  let y := Canonical.segment e d i p.1
  let h := spatialMetric c y (e.lift y) p.2
  let N := 1 + (e.lift y).2.1 p.2
  let V := fun k => (e.lift y).2.2 k p.2
  have hh : h.PosDef := hr.positive p.2
  have hN : 0 < N := hr.lapse p.2
  change (spatialBlock (assemble h N V)).PosDef ∧ 0 < blockLapseSq (assemble h N V)
  rw [spatialBlock_assemble, blockLapseSq_assemble h N V hh]
  exact ⟨hh, sq_pos_of_pos hN⟩

/-- The complete-source pairing against a smooth homogeneous perturbation
equals the negative canonical Legendre pairing against the actual causal
difference, at the final date of a slab enclosing the source. The
integrals use the metric density in spacetime and Lebesgue density on
the spatial slice. -/
theorem wait_causalDifferenceLegendre_after {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J u r a : Source} {s t : ℝ} (hst : s ≤ t) (hspan : Icc s t ⊆ interior d i)
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (Ioo s t) J)
    (hu : ∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
      ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i))
    (huEq : ∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
      HasDerivAt (fun z : ℝ => fieldEq c
        (Canonical.waitMetric e d i + z • u.1) (Canonical.waitScalar e d i + z • u.2) p) 0 0)
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : ∀ {v w : ℝ}, Icc v w ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc v w → R < ‖p.2‖ → ZeroPerturbationGerm r p)
    (haCarry : ∀ {v w : ℝ}, Icc v w ⊆ interior d i → ∃ R : ℝ,
      ∀ p : Four, p.1 ∈ Icc v w → R < ‖p.2‖ → ZeroPerturbationGerm a p) :
    sourcePair (Canonical.waitMetric e d i) J u =
      -(∫ y, pairing
        (boundaryLegendreDirection c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) u (t,y))
        (boundaryLegendreDirection c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (r - a) (t,y))) := by
  rw [wait_causalDifferenceFlux_after e hd hi hst hspan hJ hu huEq hr ha hrCarry]
  let I := interior d i
  let S : Set Four := Prod.fst ⁻¹' I
  let g := Canonical.waitMetric e d i
  let φ := Canonical.waitScalar e d i
  let v : Source := r - a
  have hI : IsOpen I := isOpen_Ioo
  have hS : IsOpen S := hI.preimage continuous_fst
  have ht : t ∈ I := hspan ⟨hst, le_rfl⟩
  have hg (j k : Index) : ContDiffOn ℝ ∞ (fun p => g p j k) S :=
    (waitWaveCoefficient_smooth e hd hi (.metric j k)).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hgs : ContDiffOn ℝ ∞ g S := by
    intro p hp
    exact (contDiffAt_metric_iff.mpr fun j k => (hg j k).contDiffAt (hS.mem_nhds hp)).contDiffWithinAt
  have hφ : ContDiffOn ℝ ∞ φ S :=
    (waitWaveCoefficient_smooth e hd hi .scalar).mono fun _ hp => ⟨hp, mem_univ _⟩
  have hum : ContDiffOn ℝ ∞ u.1 S := contDiffOn_infty.mpr fun n => (hu n).1
  have hus : ContDiffOn ℝ ∞ u.2 S := contDiffOn_infty.mpr fun n => (hu n).2
  have hvm : ContDiffOn ℝ ∞ v.1 S := contDiffOn_infty.mpr fun n => (hr.1 n).1.sub (ha.1 n).1
  have hvs : ContDiffOn ℝ ∞ v.2 S := contDiffOn_infty.mpr fun n => (hr.1 n).2.sub (ha.1 n).2
  have hreg := (actualWait_metric_regularity (e := e) hd hi).2.2
  have hsym (p : Four) (hp : p ∈ S) : (g p).IsSymm ∧ (u.1 p).IsSymm ∧ (v.1 p).IsSymm :=
    ⟨(hreg p hp).1, (huEq p hp).1, (hr.2 p hp).1.sub (ha.2 p hp).1⟩
  have hADM : ∀ p ∈ S, (spatialBlock (g p)).PosDef ∧ 0 < blockLapseSq (g p) :=
    fun _ hp => actualWait_positive_blocks hd hi hp
  obtain ⟨hpoint,hshift⟩ :=
    einsteinScalarLagrangeCurrent_time_legendre (c := c) hS hgs hφ hum hus hvm hvs hsym hADM
  have htI : Icc t t ⊆ I := by simpa using ht
  obtain ⟨Rr,hRr⟩ := hrCarry htI
  obtain ⟨Ra,hRa⟩ := haCarry htI
  let K : Set Space3 := Metric.closedBall 0 (max Rr Ra)
  have hzero (y : Space3) (hy : y ∉ K) : ZeroPerturbationGerm v (t,y) := by
    have hlt : max Rr Ra < ‖y‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hy
    have hzr := hRr (t,y) (by simp) ((le_max_left ..).trans_lt hlt)
    have hza := hRa (t,y) (by simp) ((le_max_right ..).trans_lt hlt)
    exact ⟨(hzr.1.and hza.1).mono fun _ h => by simp [v,h.1,h.2],
      (hzr.2.and hza.2).mono fun _ h => by simp [v,h.1,h.2]⟩
  have hentries {m : Metric4} (hm : ContDiffOn ℝ ∞ m S) (j k : Index) :
      ContDiffOn ℝ ∞ (fun p => m p j k) S :=
    fun p hp => ((contDiffAt_metric_iff.mp (hm.contDiffAt (hS.mem_nhds hp))) j k).contDiffWithinAt
  have hcur : Continuous (fun y => einsteinScalarLagrangeCurrent c g φ u v 0 (t,y)) := by
    have H := einsteinScalarLagrangeCurrent_smooth (c := c) hS hg (fun p hp => (hreg p hp).2)
      hφ (hentries hum) hus (hentries hvm) hvs 0
    exact continuousOn_univ.mp (H.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => show (t,y) ∈ S from ht))
  exact integral_einsteinScalarLagrangeCurrent_time_legendre hI ht
    (isCompact_closedBall _ _) hzero (fun y => hpoint (t,y) ht)
    (fun i => (hshift i).of_le (by simp)) hcur

end QG.Scalar.Fields
