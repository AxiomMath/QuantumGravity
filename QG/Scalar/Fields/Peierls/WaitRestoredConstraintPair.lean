import QG.Scalar.Fields.Peierls.WaitCausalConstraintPair
import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection
import QG.Scalar.Fields.Peierls.WaitBoundaryLinear

/-! Orthogonality for the actual restoring gauge direction on the causal slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry.Hamiltonian QG.Canonical.ProperChange QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

private theorem generator_eq_of_canonical_fields {c : Constants} {z w : QG.Geometry.Fields}
    {p q : Potentials} (h : z.metric c p = w.metric c q) (hP : z.momentum c p = w.momentum c q)
    (hφ : z.phi = w.phi) (hπ : z.pi = w.pi) (m : Function3) (Y : Vector3) (y : Space3) :
    generator c z p m Y y = generator c w q m Y y := by
  have hFlow : scalarFlow (z.metric c p) z m Y = scalarFlow (w.metric c q) w m Y := by
    funext i x
    simp only [scalarFlow,h,hφ,hπ]
  apply direction_ext
  · simp only [generator,h,hP]
  · simp only [generator,QG.Geometry.Hamiltonian.stress,h,hP,hφ,hπ]
  · simp only [generator,h,hφ,hπ]
  · simp only [generator,hFlow]

/-- The actual flat-gauge restoring field has zero canonical pairing
with either compact causal Green difference at every interior date. -/
theorem wait_restoringGauge_paired_with_causalDifference {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {J r a : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J r true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J a false)
    (hrCarry : WaitSpatialCarrier d i r) (haCarry : WaitSpatialCarrier d i a)
    {t : ℝ} (ht : t ∈ interior d i) {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let X := wait_flatGaugeCorrectionVector e d i u
    let V : Source := (Null.lie g X, fun q => fderiv ℝ φ q (X q))
    let A := fun y => boundaryLegendreDirection c g φ V (t,y)
    let U := fun y => boundaryLegendreDirection c g φ (r - a) (t,y)
    Integrable (fun y => pairing (A y) (U y)) ∧ fullCanonicalForm A U = 0 := by
  intro g φ X V A U
  let b := realizeAux ((0,u t) : Auxiliary 2)
  let D := sliceData c (waitDevelopment e d i) t
  let z := sliceFields c D
  let f := Canonical.segment e d i t
  let p := e.lift f
  have hD : D = (spatialMetric c f p, spatialMomentum c f p, position f sc, velocity f sc) :=
    wait_development_sliceData e hd hi ht
  have hMetric : z.metric c slicePotentials = (Canonical.Energy.data f).metric c (Canonical.Energy.potentials p) := by
    change (sliceFields c D).metric c slicePotentials = _
    rw [sliceFields_metric,hD]
    exact (Canonical.Energy.metric_data c f p).symm
  have hMomentum : z.momentum c slicePotentials =
      (Canonical.Energy.data f).momentum c (Canonical.Energy.potentials p) := by
    change (sliceFields c D).momentum c slicePotentials = _
    rw [sliceFields_momentum,hD]
    exact (Canonical.Energy.momentum_data c f p).symm
  have hScalar : z.phi = (Canonical.Energy.data f).phi := by
    change (sliceFields c D).phi = _
    rw [hD]
    rfl
  have hPi : z.pi = (Canonical.Energy.data f).pi := by
    change (sliceFields c D).pi = _
    rw [hD]
    rfl
  have hA (y : Space3) : A y = generator c z slicePotentials b.2.1 b.2.2 y := by
    exact (wait_correction_boundaryLegendreDirection_eq_generator e hd hi hu (p := (t,y)) ht).trans
      (generator_eq_of_canonical_fields hMetric hMomentum hScalar hPi _ _ _).symm
  have hSmooth (i : Option Axis) : ContDiff ℝ ∞ (auxiliarySlot b (true,i)) := by
    change ContDiff ℝ ∞ (fun y : Space3 => auxiliarySlot b (true,i) y)
    apply contDiffOn_univ.mp
    exact (contDiffOn_flatGaugeMultiplier hu i).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨ht,mem_univ y⟩)
  rw [show A = generator c z slicePotentials b.2.1 b.2.2 from funext hA]
  exact wait_causalDifference_constraintGaugePair e hd hi hr ha hrCarry haCarry ht
    ((hSmooth none).of_le (by simp)) (fun i => (hSmooth (some i)).of_le (by simp))

end QG.Scalar.Fields
