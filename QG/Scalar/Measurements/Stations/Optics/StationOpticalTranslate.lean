import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import QG.Scalar.Measurements.Stations.Optics.StationOpticalMatch

/-! The original cut and the optical inverse agree after shifting the
proper clock by their equatorial clock difference. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem StationOpticalSlice.translate {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {b : ℝ} (P : SeedDiamondRawInputs e z τ b) (hb : 2*b < ε)
    (hArc : ∀ r ∈ Icc 0 P.rim, P.q (0,r) ∈ Icc 0 (2*b) ×ˢ Icc 0 b) (d : ℝ) :
    ∀ r ∈ Ioc 0 P.rim,
      P.q =ᶠ[𝓝 (0,r)] fun p => A.raw d (p.1+(A.K b-A.K d),p.2) := by
  let W : Set QuotientPoint := (fun a => (A.y,a)) ⁻¹' A.H.source
  have hW : IsOpen W := A.H.open_source.preimage (continuous_const.prodMk continuous_id)
  have hIn (r : ℝ) (hr : r ∈ Icc 0 P.rim) : P.q (0,r) ∈ W := by
    obtain ⟨ht,hs⟩ := hArc r hr
    apply A.original
    exact ⟨⟨(neg_lt_zero.mpr A.width).trans_le ht.1,ht.2.trans_lt hb⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hs.1,hs.2.trans_lt (by linarith [P.radius_pos])⟩⟩
  have hC : DifferentiableOn ℝ A.C W := fun a ha =>
    (A.slope a ha).1.differentiableWithinAt
  obtain ⟨_,hMatch⟩ := P.stationOpticalMatch hχ hz hW hIn hC
    (fun t ht => A.axis t ht) (fun a ha => (A.slope a ha).2.2.1)
  have hb' : b ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans P.radius_pos, by linarith [P.radius_pos]⟩
  intro r hr
  filter_upwards [hMatch r hr] with p hp
  obtain ⟨hSrc,hClock,hRadius⟩ := hp
  have hRecover := A.recover hSrc d
  rw [hClock,A.initial hb',hRadius] at hRecover
  simpa only [add_sub_assoc] using hRecover.symm

end QG.Scalar.Measurements.Stations
