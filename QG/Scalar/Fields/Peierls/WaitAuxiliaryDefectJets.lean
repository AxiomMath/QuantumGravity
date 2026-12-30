import QG.Scalar.Fields.Peierls.WaitLegendreResidualJets

/-! Comparing the compact test densities on two families of momenta. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Geometry
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open private add mul sum sub coordinate from QG.Scalar.Fields.Peierls.WaitEulerParameterJets
open private dot3_tangent from QG.Scalar.Fields.Peierls.WaitLegendreResidualJets

private abbrev Param := ℝ × ScalarModel.Four

/-- Equality of the first momentum, scalar and shift residual jets
persists after contraction against the common probe. A remaining
velocity term whose first jet vanishes may be included on the
canonical side. -/
theorem sameTangent_testedDefects {O : Set Param} (hO : IsOpen O)
    {D E dH : Param → Mat3} {C C' dN K : Param → ℝ}
    {S S' dV : Param → Axis → ℝ}
    (hdH : ∀ i j, ContDiffOn ℝ ∞ (fun z => dH z i j) O)
    (hdN : ContDiffOn ℝ ∞ dN O)
    (hdV : ∀ i, ContDiffOn ℝ ∞ (fun z => dV z i) O)
    (hD : ∀ i j, SameParameterTangent O (fun z => D z i j) (fun z => E z i j))
    (hC : SameParameterTangent O C C')
    (hS : ∀ i, SameParameterTangent O (fun z => S z i) (fun z => S' z i))
    (hK : SameParameterTangent O K (fun _ => 0)) :
    SameParameterTangent O
      (fun z => dot3 (D z) (dH z) + dN z * C z + (∑ i : Axis, dV z i * S z i) + K z)
      (fun z => dot3 (E z) (dH z) + dN z * C' z + ∑ i : Axis, dV z i * S' z i) := by
  simpa only [add_zero] using
    add (add (add (dot3_tangent hD (fun i j => SameParameterTangent.refl hO (hdH i j)))
      (mul (SameParameterTangent.refl hO hdN) hC))
      (sum fun i _ => mul (SameParameterTangent.refl hO (hdV i)) (hS i))) hK

/-- A common smooth generator coefficient can be added to a matching
Lie and pressure jet. The momentum time derivative enters directly as
the temporal coordinate derivative of the matching momentum jet. -/
theorem sameTangent_momentumRateDefect {O : Set Param} (hO : IsOpen O)
    {P Q : Param → Mat3} {L L' T T' F : Param → ℝ}
    (hP : ∀ i j, SameParameterTangent O (fun z => P z i j) (fun z => Q z i j))
    (hL : SameParameterTangent O L L') (hT : SameParameterTangent O T T')
    (hF : ContDiffOn ℝ ∞ F O) (i j : Axis) :
    SameParameterTangent O
      (fun z => d4 (fun q => P (z.1,q) i j) 0 z.2 - (L z - (F z + T z)))
      (fun z => d4 (fun q => Q (z.1,q) i j) 0 z.2 - (L' z - (F z + T' z))) :=
  sub (coordinate hO (hP i j) 0) (sub hL (add (SameParameterTangent.refl hO hF) hT))

/-- The tested velocity defect has zero first jet if the metric
configuration velocity equation holds to first order. -/
theorem sameTangent_testedVelocityDefect {O : Set Param} (hO : IsOpen O)
    {A B L : Param → Mat3}
    (hL : ∀ i j, ContDiffOn ℝ ∞ (fun z => L z i j) O)
    (hV : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j)) :
    SameParameterTangent O (fun z => dot3 (A z - B z) (L z)) (fun _ => 0) := by
  have h (i j : Axis) : SameParameterTangent O (fun z => (A z - B z) i j)
      (fun z => (0 : Mat3) i j) := by
    simpa only [Matrix.sub_apply, Matrix.zero_apply, sub_self] using
      sub (hV i j) (SameParameterTangent.refl hO (hV i j).right)
  simpa only [dot3, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] using
    dot3_tangent h (fun i j => SameParameterTangent.refl hO (hL i j))

end QG.Scalar.Fields
