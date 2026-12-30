import QG.Scalar.Fields.Peierls.WaitAuxiliaryDefectDensity
import QG.Scalar.Fields.Peierls.WaitAuxiliaryCanonicalPair
import QG.Scalar.Fields.Peierls.WaitAuxiliaryEulerBridge
import QG.Scalar.Fields.Peierls.WaitAuxiliaryKinetic

/-! Compact spatial integration in the first-order ADM comparison. -/

noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

/-- Remove the kinetic pairing of the chart rate using the flat gauge.
The canonical action tests the momentum-rate defect, the constraints,
and the remaining velocity defect on the longitudinal slot. -/
theorem compactAuxiliaryActionDerivative_eq_defectDensities {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hr : Energy.RegularPoint c y a)
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f)
    (hfinite : Energy.finite c y 0 a) {b : TestAux} (hb : compactAux b)
    (R : Space3 → Direction)
    (hm : MatSmooth 1 (fun x => (R x).metric))
    (hs : ∀ x, (R x).metric.IsSymm) (hg : TangentToGauge R)
    (hInt : Integrable (fun r => pairing (R r)
      ⟨(testAux b).1.1 r • (1 : Mat3), longitudinalAt (testAux b).1.2 r, 0, 0⟩))
    (hCI : Integrable (fun r => (testAux b).2.1 r *
      scalarResidual c (Energy.data y) (Energy.potentials a) r +
      shiftDensity c (Energy.data y) (Energy.potentials a) (testAux b).2.2 r))
    (hD : Integrable (compactAuxiliaryDefectDensity c (Energy.data y) (Energy.potentials a)
      (1+a.2.1) a.2.2 R b))
    (hK : Integrable (compactAuxiliaryVelocityDensity c (Energy.data y) (Energy.potentials a)
      (1+a.2.1) a.2.2 R b)) :
    let z := Energy.data y
    let p := Energy.potentials a
    compactAuxiliaryActionDerivative c y a b =
      (∫ r, compactAuxiliaryDefectDensity c z p (1+a.2.1) a.2.2 R b r) +
      ∫ r, compactAuxiliaryVelocityDensity c z p (1+a.2.1) a.2.2 R b r := by
  intro z p
  let e := testAux b
  let X := generator c z p (1+a.2.1) a.2.2
  let Y := fun r => (⟨e.1.1 r • (1 : Mat3), longitudinalAt e.1.2 r, 0, 0⟩ : Direction)
  let C := fun r => e.2.1 r * scalarResidual c z p r + shiftDensity c z p e.2.2 r
  let D := compactAuxiliaryDefectDensity c z p (1+a.2.1) a.2.2 R b
  let K := compactAuxiliaryVelocityDensity c z p (1+a.2.1) a.2.2 R b
  have hv : CompactPotential (⟨e.1.1,e.1.2⟩ : Potentials) :=
    ⟨hb _ (auxiliarySlot_mem e (false,none)), fun i => hb _ (auxiliarySlot_mem e (false,some i))⟩
  have hR := compactAuxiliary_kinetic_pairing_zero (X := R)
    (v := ⟨e.1.1,e.1.2⟩) hm hs hg hv
  change (∫ r, pairing (R r) (Y r)) = 0 at hR
  have hC : Integrable C := hCI
  have he (r : Space3) : pairing (X r) (Y r) =
      (D r + K r) + pairing (R r) (Y r) - C r := by
    have hd : D r = dot3 ((R r).momentum - (X r).momentum) (Y r).metric + C r := by
      simp only [D, compactAuxiliaryDefectDensity, Y, X, C, add_assoc, e]
    have hk : K r = dot3 ((X r).metric - (R r).metric) (Y r).momentum := rfl
    rw [hd,hk]
    simp only [Hamiltonian.pairing, Y, mul_zero, add_zero, sub_zero, dot3_sub_left]
    ring
  rw [compactAuxiliaryActionDerivative_eq_residualPair hy hr ha hfinite hb]
  change (∫ r, pairing (X r) (Y r)) + ∫ r, C r = _
  simp_rw [he]
  have hD' : Integrable D := hD
  have hK' : Integrable K := hK
  have hR' : Integrable (fun r => Hamiltonian.pairing (R r) (Y r)) := hInt
  have hSum : Integrable (fun r => D r + K r + Hamiltonian.pairing (R r) (Y r)) :=
    (hD'.add hK').add hR'
  change (∫ r, (D r + K r + Hamiltonian.pairing (R r) (Y r)) - C r) + (∫ r, C r) =
    (∫ r, D r) + ∫ r, K r
  rw [integral_sub hSum hC]
  have hDK : Integrable (fun r => D r + K r) := hD'.add hK'
  rw [integral_add hDK hR', integral_add hD' hK', hR]
  ring

end QG.Scalar.Fields
