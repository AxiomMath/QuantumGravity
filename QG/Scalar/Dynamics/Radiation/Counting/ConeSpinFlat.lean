import QG.Scalar.Dynamics.Radiation.Counting.ConeFields
import QG.Scalar.Geometry.Dirichlet.FlatRate

/-! The flat term of the strong Pauli equation. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Matrix
open QG.Scalar.Geometry (flatValues)

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c)

private theorem momentum_zero (c : Constants) :
    ∀ᵐ x ∂volume, coneMomentum c 0 x = 0 := by
  have h (i j : Axis) : ∀ᵐ x ∂volume, coneMomentum c 0 x i j = 0 := by
    simp only [coneMomentum, Matrix.of_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  exact Matrix.ext hx

private theorem omega_zero (i : Axis) (x : Space3) :
    omega (coneMetric c 0) (A.F 0) (A.e 0) i x = 0 := by
  have hc : christ (coneMetric c 0) i x = 0 := by
    ext a b
    simp [christ, gamma3, coneMetric, flatValues, partialD]
  have hd : matD (A.F 0) i x = 0 := by
    ext a b
    simp [matD_apply, A.origin, partialD]
  rw [omega,hc,hd,mul_zero,sub_zero,zero_mul]

private theorem flat_derivative (u : Spinor) (w : ConeSpin) :
    ∀ᵐ x ∂volume, A.U ((0,u),w) x =
      fun i r => partialD (fun y => scalarValue y (w r)) i x := by
  filter_upwards [momentum_zero c] with x hx
  have he : A.e 0 x = 1 := by simp [e,A.origin]
  have hF : frameStress c (coneMetric c 0) (coneMomentum c 0) (A.F 0) x = 0 := by
    simp [frameStress,hx]
  funext i r
  simp [U,witDerivative,deformSpin,hF,frameSpin,he,covSpin,A.omega_zero,
    spinLift,Matrix.one_apply,ite_smul,spinD,coneSpinor,partialD]

/-- At zero physical data only the constant coefficient Pauli derivative
of the correction remains. -/
theorem flat_dirac (u : Spinor) (w : ConeSpin) (r : SpinIndex) :
    ⇑(rateValue (∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (w t))) =ᵐ[volume]
      fun x => pauliSum (A.U ((0,u),w) x) r := by
  refine EventuallyEq.trans ?_ ((A.flat_derivative u w).mono fun x hx =>
    congrArg (fun U => pauliSum U r) hx.symm)
  simp only [map_sum, map_smul, pauliSum, Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine EventuallyEq.trans (eventuallyEq_sum (g := fun i =>
    ∑ t : SpinIndex, fun x => pauli i r t * partialD (fun y => scalarValue y (w t)) i x) ?_) ?_
  · intro i _
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    apply eventuallyEq_sum
    intro t _
    exact (Lp.coeFn_smul _ _).trans ((gradientRate_ae i (w t)).const_smul (pauli i r t))
  · exact EventuallyEq.of_eq (by funext x; simp only [Finset.sum_apply])

theorem zero_dirac (q : FieldInput) (x : Space3) :
    pauliSum (A.U ((q,0),0) x) = 0 := by
  have h : coneSpinor ((q,0),0) = 0 := by
    funext y r
    simp [coneSpinor]
  have hz (i : Axis) : spinD 0 i x = 0 := by funext r; simp [spinD,partialD]
  simp [U,h,witDerivative,deformSpin,frameSpin,covSpin,hz,pauliSum]

end ConeFrame

end QG.Scalar.Dynamics.Radiation
