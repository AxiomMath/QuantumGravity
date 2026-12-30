import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRows

/-! The normalized rr projection of a Lie displacement. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Canonical.Null (tangentMix tangentBlock)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem flight_frame_ward_radial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} {ξ : Four → Four}
    (ha : a ∈ (P.realize hχ hz).patch)
    (hξ : ∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap (P.realize hχ hz).q a n.val))
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    let α := seedPolarLieAlpha H j X
    flightFrameWardRadial D H j (ScalarModel.Null.lie D.g ξ) a =
      fderiv ℝ α a (0,1) := by
  intro D X α
  have hξ₁ (n : Angle) : ContDiffAt ℝ 1 ξ (radialMap D.q a n.val) :=
    (hξ n).of_le (by decide)
  have hX := P.polarLieCoordinate_smooth_cut hχ hz ha 1 hξ₁
  let r (n : Space3) := polarFrame D.q a n (0,1) 0
  have hCoeff (n : Angle) :
      metricPair (ScalarModel.Null.lie D.g ξ (radialMap D.q a n.val)) (r n.val) (r n.val) =
        -2 * D.k a * (fderiv ℝ X (a,n.val) ((0,1),0)).1.1 :=
    (P.polarLieMetric_radialMixed hχ hz (p := (a,n.val)) ha
      (mem_sphere_zero_iff_norm.mp n.property) (hξ₁ n) (w := 0) (by simp)).1
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  rw [show fderiv ℝ α a (0,1) = _ from (seedPolarLie_scalarJets H j hX (0,1)).1]
  unfold flightFrameWardRadial readScalar
  dsimp only [r] at hCoeff
  simp only [hCoeff, mul_assoc, integral_const_mul]
  field_simp [hk]
  ring

end QG.Scalar.Fields
