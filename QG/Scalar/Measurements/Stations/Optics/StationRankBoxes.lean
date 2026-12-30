import QG.Scalar.Measurements.Stations.Optics.StationRankCone
import QG.Scalar.Measurements.Stations.Optics.PrescribedBall

/-! Both ranks on the prescribed closed ball in the physical order of choices. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {a τ b δ : ℝ} {J : Param × QuotientPoint → QuotientPoint}

open QG.Boson QG.Scalar.Fields

variable {hχ : Completion χ} {p : Param}

/-- All coefficients are fixed before the mark, density and incident test. -/
structure StationRankBox (D : StationLowDomain e χ τ a) (B : SeedBox e hχ b τ p) where
  covered : ∀ θ ∈ closedBall p B.r, θ ∈ D.O ∧ 0 < θ.1
  width : 2*b < D.ε
  u : Param × QuotientPoint → ℝ
  v : Param × QuotientPoint → ℝ
  angular : ContDiffOn ℝ ∞ u ((D.O ∩ B.V) ×ˢ stationOpticalSquare D.ε)
  mass : ContDiffOn ℝ ∞ v ((D.O ∩ B.V) ×ˢ stationOpticalSquare D.ε)
  positive : ∀ w ∈ (D.O ∩ B.V) ×ˢ stationOpticalSquare D.ε, 0 < 1+w.2.2^2*u w
  member : ∀ θ ∈ closedBall p B.r, ∀ T : Amp → FaceAffineL2 (B.D θ).B,
    FlightWardOn (B.D θ) hχ θ τ T →
    Nonempty (StationRankCone D B θ (fun q => u (θ,q)) (fun q => v (θ,q)) T)

/-- One cone estimate at fixed shape works at both radii on every
sufficiently small closed ball about the prescribed positive centre. -/
theorem StationLowDomain.boxes (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ d ∈ Icc b (2*b), ∀ B : SeedBox e hχ d τ (Real.pi*c.G*η^2,a),
        B.r = r → Nonempty (StationRankBox D B) := by
  obtain ⟨α,hα,cones⟩ := D.cones (hχ := hχ) ha
  let Y := rimStrengthToAmplitude c
  have hY : Continuous Y := by unfold Y rimStrengthToAmplitude; fun_prop
  have hY₀ : Y (0,a) = (0,a) := by simp [Y,rimStrengthToAmplitude]
  have hnear : ∀ᶠ θ in 𝓝[{p : Param | 0 < p.1}] (0,a),
      θ ∈ D.O ∧ 0 < θ.1 ∧ Y θ ∈ ball ((0,a) : Param) α := by
    have hlim : Tendsto Y (𝓝[{p : Param | 0 < p.1}] (0,a)) (𝓝 (0,a)) := by
      simpa only [hY₀] using (hY.continuousAt (x := ((0,a) : Param))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {p : Param | 0 < p.1}))
    filter_upwards [D.near,self_mem_nhdsWithin,hlim.eventually (ball_mem_nhds _ hα)]
      with θ hθ hp hy
    exact ⟨hθ,hp,hy⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hα)] with b hb
  filter_upwards [eventually_prescribed_closedBall c ha hnear] with η hη
  obtain ⟨ρ,hρ,_,_,hsub⟩ := hη
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  intro d hd B hB
  have hmem θ (hθ : θ ∈ closedBall (Real.pi*c.G*η^2,a) B.r) := by
    rw [hB] at hθ
    exact hsub θ (closedBall_subset_closedBall hr.2.le hθ)
  obtain ⟨u,v,hu,hv,hpos,hwidth,h⟩ := cones d ⟨hb.1.trans_le hd.1,
    hd.2.trans_lt (by linarith only [hb.2])⟩ B hmem
  exact ⟨⟨fun θ hθ => ⟨(hmem θ hθ).1,(hmem θ hθ).2.1⟩,hwidth,u,v,hu,hv,hpos,h⟩⟩

end QG.Scalar.Measurements.Stations
