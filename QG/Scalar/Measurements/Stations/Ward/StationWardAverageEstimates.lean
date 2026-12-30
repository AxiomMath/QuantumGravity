import QG.Scalar.Measurements.Stations.Ward.StationWardAverage
import QG.Scalar.Measurements.Stations.Ward.StationWardBox

/-! A single signed average on two physical labels, and the low energy
estimate, suffice on the measured field. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {τ : ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

/-- The window and the Green solutions are fixed before the order.
Only the initial screen, the threshold and the constants depend on it. -/
def StationWardAverageEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
  ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
  ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ B : SeedBox e hχ b τ p, B.r = ρ → StationProbeBox B δ →
    ∀ (R : StationRankBox D B) (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ)) →
      ∃ s l r d T h : ℝ, StationWardStrip s l (b/4) r d b ∧ l ≤ T ∧ T < h ∧ h < b ∧
      ∃ ψ : QuotientPoint → ℝ, StationWaveWindow 0 T h ψ ∧
        (∀ q ∈ Icc s l ×ˢ Icc (0:ℝ) d, ψ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ∃ C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ),
      ∃ (m : ℕ) (K : ℝ), (∀ θ hθ, (C θ hθ).WardLow ψ m K) ∧
      ∀ N : ℕ, ∃ (n : ℕ) (I : Set (Time)) (p₀ : Time → Function3)
        (g : Fin n → Param → ℝ → Factor) (P : Fin n → Time → Space3 → Space3 → Mat) (M : ℝ),
        IsOpen I ∧ (∀ θ ∈ closedBall p B.r, (θ,(0:ℝ)) ∈ I) ∧
        FlightFrameCoefficient I p₀ ∧
        (∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) ∧
        (∀ θ ∈ closedBall p B.r, ∃ F, FlightFrameAt b M (pilotGrazingLogOp (p₀ (θ,0)))
          ((pilotGrazingCorrections g θ).map fun f => f 0) F) ∧
        ∀ L : ℕ → ℝ, (∀ j, 1 ≤ L j) →
          ∃ Q > (1:ℝ), ∃ A > (0:ℝ), ∀ θ hθ, ∃ J : ℕ,
            (C θ hθ).WardAverage T ψ (flightFrameTimeUndo p₀ (pilotGrazingCorrections g) θ 0)
              Q A N J (L J)

theorem StationWardAverageEstimates.packets (tests : StationWardAverageEstimates e τ) :
    StationWardPacketEstimates e τ := by
  intro χ hχ
  obtain ⟨δ,hδ,estimate⟩ := tests χ hχ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [estimate] with a ha
  intro D
  filter_upwards [ha D] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with ρ hρ
  intro p B hB box R H hH
  obtain ⟨s,l,r,d,T,h,U,hl,hT,hh,ψ,cut,one,C,m,K,low,orders⟩ := hρ B hB box R H hH
  refine ⟨s,l,r,d,T,h,U,hl,hT,hh,ψ,cut,one,?_⟩
  apply stationWardBox R H C (U.geometry.1.trans_le hl) hT hh cut low
  intro N
  obtain ⟨n,I,p₀,g,P,M,hI,sites,hp,hg,frames,averages⟩ := orders N
  exact stationWardSampleOrder R H C hI sites hp hg frames averages

open QG.Scalar.Integration Witness QG.Approximation

theorem stationMeasuredAverages (c : Constants) :
    ∃ reg : QG.Scalar.Measurements.Laboratory.Registration c,
      let w := reg.field
      let e := reg.D.background reg.F reg.p reg.o
      let S := reg.D.S
      MeasuredG w c.G ∧ Canonical.EinsteinLimit w e S ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationWardAverageEstimates e τ →
        Canonical.Boundary w e S ∧ Canonical.Pilot w e S ∧ StationNetworkFamily w e S hτ := by
  obtain ⟨reg,measured,einstein,install⟩ := stationMeasuredPackets c
  exact ⟨reg,measured,einstein,fun hτ price => install hτ price.packets⟩

end QG.Scalar.Measurements.Stations
