import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalData
import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
import QG.Scalar.Fields.Peierls.WaitGaugeScalarEvolution
import QG.Scalar.Fields.Peierls.WaitGaugeOffsetEvolution
import QG.Scalar.Fields.Peierls.WaitBoundaryCurrent

/-! The restoring Lie variation in all four geometric canonical slots. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Integration
open QG.Scalar.Geometry.Dirichlet
open QG.Geometry.Hamiltonian

open private wait_coordinateValues from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalData

private theorem direction_ext {A B : Direction} (hh : A.metric = B.metric)
    (hP : A.momentum = B.momentum) (hφ : A.phi = B.phi) (hπ : A.pi = B.pi) :
    A = B := by
  cases A
  cases B
  simp_all

/-- The correcting coordinate variation is exactly the canonical generator
with the realized normal and tangential multipliers on the same wait. -/
theorem wait_correction_boundaryLegendreDirection_eq_generator {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {p : Four} (hp : p.1 ∈ interior d i) :
    let y := Canonical.segment e d i p.1
    let a := e.lift y
    let b := realizeAux ((0,u p.1) : Auxiliary 2)
    let X := wait_flatGaugeCorrectionVector e d i u
    boundaryLegendreDirection c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (Null.lie (Canonical.waitMetric e d i) X, fun q => fderiv ℝ (Canonical.waitScalar e d i) q (X q)) p =
      generator c (Canonical.Energy.data y) (Canonical.Energy.potentials a) b.2.1 b.2.2 p.2 := by
  rcases p with ⟨t,r⟩
  intro y a b X
  let S : Set Four := interior d i ×ˢ univ
  let B := waitDevelopment e d i
  let D := sliceData c B t
  let z := Canonical.Energy.data y
  let v := Canonical.Energy.potentials a
  let m : Potentials := ⟨b.2.1,b.2.2⟩
  have hOpen : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hReg := wait_development_regular e hd hi
  have hX := wait_flatGaugeCorrectionVector_smooth e hd hi hu
  have hpt : (t,r) ∈ S := ⟨hp,mem_univ _⟩
  have hEin (q : Four) (hq : q ∈ S) : fieldEq c B.1 B.2 q = 0 :=
    wait_fieldEq_interior e hd hi hq.1
  have hC := wait_development_constraint e hd hi hp r
  have hm : gaugeSmearingAt B X t = m := by
    have hVal (q : Space3) := wait_coordinateValues e hd hi (q := (t,q)) hp
    have hN (q : Space3) := (wait_ADM_positive e hd hi (p := (t,q)) hp).2.1.ne'
    have hX₁ (q : Space3) : (X (t,q)).1 = b.2.1 q / waitLapse e d i (t,q) := rfl
    have hX₂ (q : Space3) (k : Axis) : (X (t,q)).2 k =
        b.2.2 k q - b.2.1 q / waitLapse e d i (t,q) * waitShift e d i (t,q) k := rfl
    change ⟨fun q => (X (t,q)).1 * lapseOf (B.1 (t,q)),
      fun k q => (X (t,q)).2 k + (X (t,q)).1 * shiftOf (B.1 (t,q)) k⟩ = m
    congr 1
    · funext q
      rw [hX₁,(hVal q).2.1,div_mul_cancel₀ _ (hN q)]
    · funext k q
      rw [hX₂,hX₁,(hVal q).2.2,sub_add_cancel]
  have hD : D = (spatialMetric c y a, spatialMomentum c y a, position y sc, velocity y sc) :=
    wait_development_sliceData e hd hi hp
  have hh : (sliceFields c D).metric c slicePotentials = z.metric c v := by
    rw [sliceFields_metric,hD]
    exact (Canonical.Energy.metric_data c y a).symm
  have hP : (sliceFields c D).momentum c slicePotentials = z.momentum c v := by
    rw [sliceFields_momentum,hD]
    exact (Canonical.Energy.momentum_data c y a).symm
  have hφ : (sliceFields c D).phi = z.phi := by rw [hD]; rfl
  have hπ : (sliceFields c D).pi = z.pi := by rw [hD]; rfl
  have hGP (j k : Axis) :
      (sliceGenerator c D m).2.1 r j k = (generator c z v m.u m.Y r).momentum j k := by
    simp only [sliceGenerator, ofDirections, generator, QG.Geometry.Hamiltonian.stress, hh, hP, hφ, hπ]
  have hGπ : (sliceGenerator c D m).2.2.2 r = (generator c z v m.u m.Y r).pi := by
    have hFlow : scalarFlow ((sliceFields c D).metric c slicePotentials) (sliceFields c D) m.u m.Y =
        scalarFlow (z.metric c v) z m.u m.Y := by
      funext k q
      simp only [scalarFlow, hh, hφ, hπ]
    simp only [sliceGenerator, ofDirections, generator, hFlow]
  have hJets := affineLie_momentum_parameter_rates c hOpen hReg hX hpt
  have hConfig := wait_correction_configuration_eq_generator e hd hi hu (p := (t,r)) hp
  have hMom (j k : Axis) := (hasDerivAt_affineGauge_densitized hOpen hReg hX hpt c hEin hC j k).deriv
  have hScalar := (hasDerivAt_affineGauge_scalarPi hOpen hReg hX hpt c (hEin _ hpt)).deriv
  apply direction_ext
  · exact Matrix.ext hConfig.1
  · apply Matrix.ext
    intro j k
    change deriv (fun a => boundaryGeometricMomentum c (affineMetric B.1 (Null.lie B.1 X) a)
      (t,r) j k) 0 = (generator c z v m.u m.Y r).momentum j k
    exact (hJets.1 j k).trans ((hMom j k).trans (hm.symm ▸ hGP j k))
  · exact hConfig.2
  · change deriv (fun a => scalarPi (affineMetric B.1 (Null.lie B.1 X) a,
      affineScalar B.2 (fun q => fderiv ℝ B.2 q (X q)) a) (t,r)) 0 =
        (generator c z v m.u m.Y r).pi
    exact hJets.2.trans (hScalar.trans (hm.symm ▸ hGπ))

end QG.Scalar.Fields
