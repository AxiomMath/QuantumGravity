import QG.Scalar.Measurements.Stations.Rays.StationRayDensity
import QG.Scalar.Measurements.Stations.Rays.StationRayObserver
import QG.Scalar.Measurements.Stations.Rays.StationRayIdentify
import QG.Scalar.Measurements.Stations.Rays.StationRayTrace
import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutRead
import QG.Scalar.Measurements.Area.Traces.Flat

/-! Regular Cauchy data of the marked flat observation, with an arbitrary outer radius. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open Barriers (modes)
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


private theorem rayField {Y : ℝ × ℝ → ℝ} (n : ℕ) (hY : ContDiff ℝ ∞ Y)
    (h₀ : ∀ a, Y (a,0) = 0)
    (he : ∀ a r : ℝ, 0 < r →
      stationWaveResidual (fun p => (n:ℝ)*(n+1)/p.2^2) Y (a,r) = 0) (b : ℝ) :
    StationWaveField b 0 0 (fun p => (n:ℝ)*(n+1)/p.2^2) Y (fun _ r => Y (b-r,r)) where
  regular := fun _ _ _ _ => (hY.of_le (by simp)).contDiffAt
  equation := by
    intro p _ _ hp i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    exact he p.1 p.2 hp
  axis := by
    intro s _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]
    exact ⟨(hY.of_le (by simp)).contDiffAt,h₀ s⟩
  trace := by
    intro x _ i hi
    rw [Nat.eq_zero_of_le_zero hi,stationWaveTime_zero]

/-- The same wave gives the entire marked profile and the ordinary
equatorial pairs on every finite scalar and polar list. -/
theorem stationRayReading (c : Constants) (I : Band) {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) {f : Amp} (hf : Annular f) :
    ∃ h q p : StationCutSlot S P → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, StationCutRegular t (q i) (p i)) ∧
      (∀ i, StationRayLink t d (h i) (stationCutIndex i).degree (q i) (p i)) ∧
      (∀ i, ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
        (∫ x, deriv (h i) x * g x) = (pairAmp f (stationRayMode c I (stationCutIndex i) g)).im) ∧
      StationFlatCutRead c I f (stationCauchyCut d false q p) := by
  obtain ⟨U,hU⟩ := Area.Sky.annular_rays c I hf
  choose h hh read using fun j => stationRayDensity c I j hf
  choose Y hY h₀ he link observe using fun j : ModeIndex =>
    stationRayObserver ht hd j.degree (hh j)
  have field (j : ModeIndex) := rayField j.degree (hY j) (h₀ j) (he j)
  let W : Profile := fun j r => Y j (d-r,r)
  let cap : StationFlatCap d W := ⟨Y,fun j => field j d,fun _ _ _ => rfl⟩
  let J := stationCutIndex (S := S) (P := P)
  refine ⟨fun i => h (J i),fun i r => Y (J i) (0,r),
    fun i r => stationWaveTime (Y (J i)) 1 (0,r),fun i => hh (J i),
    fun i => (field (J i) t).equator ht,fun i => link (J i),fun i => read (J i),
    U,hU,W,cap,?_,?_⟩
  · apply PiLp.ext
    rintro (j | ⟨m,i⟩) <;> rfl
  · intro j
    have hW : ContDiff ℝ ∞ (W j) :=
      (hY j).comp ((contDiff_const.sub contDiff_id).prodMk contDiff_id)
    exact stationRayIdentify c I hf hU j (stationRayTrace c I hf hU j) hd hW (read j) (observe j)

end QG.Scalar.Measurements.Stations
