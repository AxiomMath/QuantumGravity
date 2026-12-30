import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeFamily
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeOperators
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeCongr
import QG.Scalar.Measurements.Stations.Waves.StationWaveInitialColumn

/-! The physical time Fourier operator is intrinsic to the installed optical reading. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

/-- Take the continuous real extension of the indicated odd time column.
The characterization below proves existence and uniqueness on every
installed pair, independently of the auxiliary Bondi presentation. -/
def stationWaveObserver (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (l : ℝ) (ψ : ℝ → ℝ)
    (θ : Param) (i : ModeIndex × ℤ) : amplitudeSpace →L[ℝ] Radial :=
  Classical.epsilon fun Z : amplitudeSpace →L[ℝ] Radial =>
    ∀ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W →
      ∀ w : Label, ⇑(Z (amplitudePoint (amplitude_valid c.quantum w))) =ᵐ[volume]
        (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W w i.1) i.2)

theorem StationOpticalPair.observer (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall center B.r) {C C₁ : ℝ}
    (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    (hl : 0 < l) (hd : l < b) (hψ : StationTimeCutoff J l ψ)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    (i : ModeIndex × ℤ) (hi : i.1.type = .odd) (Z : amplitudeSpace →L[ℝ] Radial) :
    Z = stationWaveObserver B Q l ψ θ i ↔
      ∀ w : Label, ⇑(Z (amplitudePoint (amplitude_valid c.quantum w))) =ᵐ[volume]
        (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W w i.1) i.2) := by
  let reads := fun Y : amplitudeSpace →L[ℝ] Radial =>
    ∀ (u' v' : QuotientPoint → ℝ) (W' : Label → ModeIndex → QuotientPoint → ℝ),
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u' v' W' →
      ∀ w : Label, ⇑(Y (amplitudePoint (amplitude_valid c.quantum w))) =ᵐ[volume]
        (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W' w i.1) i.2)
  obtain ⟨_,_,family⟩ := A.timeFamily
  obtain ⟨_,_,_,_,wave,ward⟩ := family θ hθ
  obtain ⟨Y,hY⟩ := A.timeOperators hθ V V₁ hV hV₁ hl hd hψ wave ward
  have read : reads (Y i) := by
    intro u' v' W' ward' w
    rw [← A.timeCongr hθ hl hd hψ ward ward' w hi i.2]
    exact hY i hi w
  have spec : reads (stationWaveObserver B Q l ψ θ i) :=
    Classical.epsilon_spec (show ∃ T, reads T from ⟨Y i,read⟩)
  constructor
  · rintro rfl
    exact spec u v W hWard
  intro h
  apply stationWaveTimeUnique (c := c)
  intro w
  exact Lp.ext ((h w).trans (spec u v W hWard w).symm)

end QG.Scalar.Measurements.Stations
