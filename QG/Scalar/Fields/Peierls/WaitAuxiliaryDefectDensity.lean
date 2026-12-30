import QG.Scalar.Fields.Peierls.WaitAuxiliaryActionBridge
import QG.Geometry.Constraints.ShiftBoundary

/-! The compact canonical density tested by the auxiliary probes. -/

noncomputable section

open Filter Matrix Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Geometry.SpatialSimilarity
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- The canonical density tested by the conformal, lapse and shift slots. -/
def compactAuxiliaryDefectDensity (c : Constants) (z : Fields) (p : Potentials)
    (N : Function3) (V : Vector3) (R : Space3 → Direction) (b : TestAux) (r : Space3) : ℝ :=
  let e := testAux b
  let X := generator c z p N V r
  dot3 ((R r).momentum - X.momentum) (e.1.1 r • 1) +
    e.2.1 r * scalarResidual c z p r + shiftDensity c z p e.2.2 r

/-- The velocity defect tested by the longitudinal slot. -/
def compactAuxiliaryVelocityDensity (c : Constants) (z : Fields) (p : Potentials)
    (N : Function3) (V : Vector3) (R : Space3 → Direction) (b : TestAux) (r : Space3) : ℝ :=
  dot3 ((generator c z p N V r).metric - (R r).metric) (longitudinalAt (testAux b).1.2 r)

/-- Both tested densities are carried by the same compact auxiliary
support, for arbitrary Hamiltonian and rate inputs. -/
theorem compactAuxiliaryDensities_offSupport (c : Constants) (z : Fields) (p : Potentials)
    (N : Function3) (V : Vector3) (R : Space3 → Direction) (b : TestAux)
    {r : Space3} (hr : r ∉ auxiliarySupport (testAux b)) :
    compactAuxiliaryDefectDensity c z p N V R b r = 0 ∧
      compactAuxiliaryVelocityDensity c z p N V R b r = 0 := by
  let e := testAux b
  have hz (i : AuxiliarySlot) : auxiliarySlot e i =ᶠ[𝓝 r] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hr (mem_iUnion.mpr ⟨i,h⟩)
  have hU : e.1.1 r = 0 := (hz (false,none)).eq_of_nhds
  have hN : e.2.1 r = 0 := (hz (true,none)).eq_of_nhds
  have hV (i : Axis) : e.2.2 i r = 0 := (hz (true,some i)).eq_of_nhds
  have hDY (i j : Axis) : partialD (e.1.2 i) j r = 0 := by
    have hg : e.1.2 i =ᶠ[𝓝 r] 0 := hz (false,some i)
    unfold partialD
    rw [hg.fderiv_eq (𝕜 := ℝ)]
    exact congrFun (partialD_zero j) r
  have hLong : longitudinalAt e.1.2 r = 0 := by
    ext i j
    simp only [longitudinalAt, longitudinal, Matrix.of_apply, divergence, hDY,
      Finset.sum_const_zero, add_zero, mul_zero, sub_self, Matrix.zero_apply]
  constructor
  · change dot3 _ (e.1.1 r • (1 : Mat3)) + e.2.1 r * _ + shiftDensity c z p e.2.2 r = 0
    simp only [hU, hN, shiftDensity, hV, zero_smul, dot3, Matrix.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
  · change dot3 _ (longitudinalAt e.1.2 r) = 0
    simp only [hLong, dot3, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

end QG.Scalar.Fields
