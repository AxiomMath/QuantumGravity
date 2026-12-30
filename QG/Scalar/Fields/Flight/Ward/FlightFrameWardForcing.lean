import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRows

/-! The gauge equations with their original field as forcing.
The three identities hold on the entire positive areal patch. -/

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

open private seedBondi_pair_add from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiMove

theorem flight_frame_ward_forcing (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {h : Source} (V : SeedMasterMove P hχ hz h)
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let L := ScalarModel.Null.lie D.g V.ξ
    ∀ a ∈ D.patch,
      flightFrameWardRadial D H j L a = -flightFrameWardRadial D H j h.1 a ∧
      flightFrameWardMixed D H j L a = -flightFrameWardMixed D H j h.1 a ∧
      flightFrameWardTrace D H j L a = -flightFrameWardTrace D H j h.1 a := by
  intro D L a ha
  let r (n) := polarFrame D.q a n (0,1) 0
  let q (n) := radialMap D.q a n
  have hb (n : Angle) := V.bondi a ha n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hr (n : Angle) : metricPair (L (q n.val)) (r n.val) (r n.val) =
      -metricPair (h.1 (q n.val)) (r n.val) (r n.val) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm,← seedBondi_pair_add]
    exact (hb n).1
  have hm (n : Angle) (i : Axis) : tangentMix D L a n.val (0,1) i =
      -tangentMix D h.1 a n.val (0,1) i := by
    apply eq_neg_of_add_eq_zero_left
    unfold QG.Canonical.Null.tangentMix
    rw [add_comm,← seedBondi_pair_add]
    exact (hb n).2.1 i
  have ht (n : Angle) : (tangentBlock D L a n.val).trace =
      -(tangentBlock D h.1 a n.val).trace := by
    have he : tangentBlock D (h.1+L) a n.val =
        tangentBlock D h.1 a n.val + tangentBlock D L a n.val := by
      ext i k
      exact seedBondi_pair_add _ _ _ _
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm,← Matrix.trace_add,← he]
    exact (hb n).2.2
  dsimp only [q,r] at hr
  simp only [flightFrameWardRadial,flightFrameWardMixed,flightFrameWardTrace,
    readScalar,hr,hm,ht,neg_mul,Finset.sum_neg_distrib,integral_neg,neg_div,neg_neg,and_self]

end QG.Scalar.Fields
