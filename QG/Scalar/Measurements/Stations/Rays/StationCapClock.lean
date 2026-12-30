import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds

/-! Upper affine clock control on both families of characteristic faces. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {a τ : ℝ}

/-- The physical affine density is uniformly close to its unit vertex
value on a sufficiently small cone, before choosing the member or Ward data. -/
theorem StationLowDomain.capClock (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p₀ : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ B : SeedBox e hχ d τ p₀, B.r = r →
      ∀ θ ∈ closedBall p₀ B.r, ∀ {u v : QuotientPoint → ℝ}
        {H : Amp → FaceAffineL2 (B.D θ).B} (C : StationRankCone D B θ u v H),
      ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        C.P.fields.k (D.bondi θ d (d-C.X s,C.X s)) ≤ 2 := by
  obtain ⟨L⟩ := D.jointFamily ha
  let Ω := L.Ω ∩ L.k ⁻¹' Iio 2
  have ho : IsOpen Ω := L.metric.continuousOn.isOpen_inter_preimage L.opened isOpen_Iio
  have h₀ : (((0,a),0),0,0) ∈ Ω := by
    refine ⟨L.origin,?_⟩
    rw [mem_preimage,mem_Iio,L.normalized]
    norm_num
  filter_upwards [D.jointImage ha ho h₀ zero_lt_one,Ioo_mem_nhdsGT (half_pos zero_lt_one)]
    with b hI hb
  filter_upwards [hI] with η hη
  filter_upwards [hη] with r hr
  intro p₀ d hd B hB θ hθ u v H C s hs
  obtain ⟨T,_,hsub,_,hCone⟩ := hr
  have hd' : d ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans_le hd.1,hd.2.trans_lt (by linarith only [hb.2])⟩
  obtain ⟨_,hy,hImage⟩ := hCone d hd hd' θ (hB ▸ hθ)
  have hx := (C.cap s hs).1
  have ht := sub_nonneg.mpr hx.2.le
  have he : d-C.X s+C.X s ≤ d := (sub_add_cancel _ _).le
  have hw := hsub (hImage (d-C.X s,C.X s) ht he hx.1.le)
  have hq := (C.chart.nullRates (p := (d-C.X s,C.X s)) ht he hx.1).2.1
  have hread := L.read C.P hχ C.hz (B.label θ (B.covers hθ)) hy.ne' C.raw _ hq hw.1
  exact hread.self_of_nhds.1.le.trans (le_of_lt hw.2)

end QG.Scalar.Measurements.Stations
