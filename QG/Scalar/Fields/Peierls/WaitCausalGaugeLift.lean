import QG.Scalar.Fields.Peierls.WaitCausalMomentumTrace

/-! The exact Legendre trace of the causal Green difference supplies
the forcing for the strong flat-gauge inverse on the matched wait. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1000000

/-- The covariant metric direction of the causal difference has a smooth
Legendre trace on the same open signed wait. -/
theorem wait_causalDifference_trace_smooth {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false) :
    ContDiffOn ℝ ∞
      (gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
        (fun k p => waitShift e d i p k) (ret.1 - adv.1)) (interior d i ×ˢ univ) := by
  let I := interior d i
  let S := I ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  obtain ⟨U,hU⟩ := wait_openADM e hd hi
  have hsub : S ⊆ U ×ˢ (univ : Set Space3) := prod_mono hU.interior_subset subset_rfl
  have hret : ContDiffOn ℝ ∞ ret.1 S := contDiffOn_infty.mpr fun n =>
    (hr.1 n).1.mono fun _ hp => hp.1
  have hadv : ContDiffOn ℝ ∞ adv.1 S := contDiffOn_infty.mpr fun n =>
    (ha.1 n).1.mono fun _ hp => hp.1
  apply contDiffOn_gaugeLegendreTraceRate hS c (fun i j => (hU.spatial_smooth i j).mono hsub)
    (hU.lapse_smooth.mono hsub) (fun k => (hU.shift_smooth k).mono hsub)
  · intro j k p hp
    exact (ADM.contDiffAt_metric_iff.mp ((hret.sub hadv).contDiffAt (hS.mem_nhds hp)) j k).contDiffWithinAt
  · intro p hp
    have h := wait_ADM_positive e hd hi hp.1
    exact ⟨h.1.det_pos,h.2.1⟩

/-- On one source-independent near-vacuum radius and size cap, solve the
exact weak potential-test equation for the actual causal difference. -/
theorem EinsteinFlow.wait_causalDifference_legendreCorrection {c : Constants}
    (F : EinsteinFlow c) :
    ∃ r > 0, r ≤ F.base.radius ∧ ∃ ρ > 0, ρ ≤ F.size ∧
      ∀ {x : Realized c} (e : Canonical.Background x),
        e.radius ≤ r → e.flow = F.flow → e.lift = F.base.lift →
        e.small ≤ ρ → e.time ≤ F.time →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        let I := interior d i
        let g := Canonical.waitMetric e d i
        let φ := Canonical.waitScalar e d i
        let y := Canonical.segment e d i
        ∀ J, CompleteSource g φ I J →
          ∃ ret adv, Green c g φ I J ret true ∧ Green c g φ I J adv false ∧
            WaitSpatialCarrier d i ret ∧ WaitSpatialCarrier d i adv ∧
            ∃ u : ℝ → Potential 2, ContDiffOn ℝ ∞ u I ∧
              ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
                (I ×ˢ univ) ∧
              let trP := gaugeLegendreTraceRate c (waitSpatialMetric e d i) (waitLapse e d i)
                (fun k p => waitShift e d i p k) (ret.1 - adv.1)
              ∀ t ∈ I, ∀ b : TestAux, b.2 = 0 →
                HasDerivAt (fun s : ℝ => weakVariation c (y t)
                  (realizeAux (F.base.w (coordinates 2 (y t)) + s • ((0,u t) : Auxiliary 2)))
                  (testAux (ellipticAux b)))
                  (∑ k : AuxiliarySlot, ∫ z, flatGaugeDefectCoefficient
                    (causalDifferenceSpatialMetric ret adv) trP k (t,z) *
                    testSlot k (ellipticAux b) z) 0 := by
  obtain ⟨r,hr,hrB,ρ,hρ,hρF,hSolve⟩ := EinsteinFlow.wait_causalDifference_potentialCorrection F
  refine ⟨r,hr,hrB,ρ,hρ,hρF,?_⟩
  intro x e he hf hl hs ht d i hd hi I g φ y J hJ
  obtain ⟨ret,adv,hr,ha,hrCarry,haCarry,hU⟩ := hSolve e he hf hl hs ht hd hi J hJ
  refine ⟨ret,adv,hr,ha,hrCarry,haCarry,hU _ (wait_causalDifference_trace_smooth e hd hi hr ha) ?_⟩
  intro p hp
  apply gaugeLegendreTraceRate_zero_of_germ
  exact hp.mono fun q hq => by
    change ret.1 q - adv.1 q = 0
    rw [hq,sub_self]

end QG.Scalar.Fields
