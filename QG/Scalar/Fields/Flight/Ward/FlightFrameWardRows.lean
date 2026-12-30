import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeProjected
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterProjectionAdd

/-! The three metric rows which determine the cut correction.
They vanish in Bondi gauge and are evaluated on the original field. -/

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

def flightFrameWardRadial (D : QG.Canonical.Null.Diamond e b z) (H : Harmonics)
    (j : ModeIndex) (v : Metric4) (a : QuotientPoint) : ℝ :=
  -readScalar H j (fun n =>
    let R := polarFrame D.q a n (0,1) 0
    metricPair (v (radialMap D.q a n)) R R) / (2 * D.k a)

def flightFrameWardMixed (D : QG.Canonical.Null.Diamond e b z) (H : Harmonics)
    (j : ModeIndex) (v : Metric4) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, ∑ i : Axis, tangentMix D v a n.val (0,1) i *
    sphereGradient (H.atMode j) n.val i ∂solid) / (a.2^2 * angular j)

def flightFrameWardTrace (D : QG.Canonical.Null.Diamond e b z) (H : Harmonics)
    (j : ModeIndex) (v : Metric4) (a : QuotientPoint) : ℝ :=
  readScalar H j (fun n => (tangentBlock D v a n).trace) / (4*a.2)

theorem flight_frame_ward_rows (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {h : Source} (V : SeedMasterMove P hχ hz h)
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field h V.ξ
    ∀ a ∈ D.patch, flightFrameWardRadial D H j v.1 a = 0 ∧
      flightFrameWardMixed D H j v.1 a = 0 ∧ flightFrameWardTrace D H j v.1 a = 0 := by
  intro D v a ha
  have hb (n : Angle) := V.bondi a ha n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hR (n : Angle) : metricPair (v.1 (radialMap D.q a n.val))
      (polarFrame D.q a n.val (0,1) 0) (polarFrame D.q a n.val (0,1) 0) = 0 := (hb n).1
  have hM (n : Angle) (i : Axis) : tangentMix D v.1 a n.val (0,1) i = 0 := (hb n).2.1 i
  have hT (n : Angle) : (tangentBlock D v.1 a n.val).trace = 0 := (hb n).2.2
  simp only [flightFrameWardRadial,flightFrameWardMixed,flightFrameWardTrace,readScalar,
    hR,hM,hT,zero_mul,Finset.sum_const_zero,integral_zero,neg_zero,zero_div,and_self]

end QG.Scalar.Fields
