import QG.Scalar.Measurements.Stations.Waves.StationWaveUndoBound
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageValue
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageRead

/-! Single-frequency physical time tests at almost every optical radius. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l d : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {ρ : ℝ → ℝ}

/-- Test the Cartesian moment on just the excluded high frequencies.
At a given frequency and radius the accuracy can be chosen before either label. -/
def StationWaveSharpTests (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (d l : ℝ) (ρ : ℝ → ℝ)
    (Y : FrameOp) (q : List Factor) (M δ H : ℝ) : Prop :=
  ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
    (0 ≤ k ∨ |Records.dialCenteredFreq l k| < δ*(1+s^2)) →
    H ≤ 1+s^2+|(k:ℝ)| →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let v := stationWaveUndo Y q
      let y := amplitudePoint hz.1
      ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 d → ∀ η > (0:ℝ),
        ∃ w u : Label, ‖amplitudePoint (amplitude_valid c.quantum w) - v y‖ ≤ η ∧
          ‖amplitudePoint (amplitude_valid c.quantum u) - v (Complex.I • y)‖ ≤ η ∧
          ∀ i, ∀ x : Angle,
            ‖flightFrameTimeMoment e z₀ F l ρ k w u r i x.val‖ ≤ M/(1+s^2+|(k:ℝ)|)^15 + η

/-- Project after choosing the two labels. Only the error tolerance
is reduced. The angular bound is uniform in the odd harmonic. -/
theorem stationWaveSharpValue (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ {M R : ℝ}, 0 ≤ M → 0 < R →
      ∀ {V : Label → Label → Axis → Space3 → ℂ} {x y : amplitudeSpace},
      (∀ η > (0:ℝ), ∃ w u : Label,
        ‖amplitudePoint (amplitude_valid c.quantum w) - x‖ ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum u) - y‖ ≤ η ∧
        ∀ i, ∀ a : Angle, ‖V w u i a.val‖ ≤ M/R^15 + η) →
      ∀ m : ModeIndex, m.type = .odd → ∀ η > (0:ℝ), ∃ w u : Label,
        ‖amplitudePoint (amplitude_valid c.quantum w) - x‖ ≤ η ∧
        ‖amplitudePoint (amplitude_valid c.quantum u) - y‖ ≤ η ∧
        ‖stationWaveMomentScore c m (V w u)‖ ≤ C*M/R^15 + η := by
  obtain ⟨C,hC,value⟩ := stationWaveAverageValue c
  refine ⟨C,hC,?_⟩
  intro M R hM hR V x y sharp m hm η hη
  let α := η/(1+C)
  have hα : 0 < α := div_pos hη (by positivity)
  have cost : α + C*α = η := by
    rw [← one_add_mul,show α = η/(1+C) from rfl,mul_div_cancel₀ _ (by positivity : 1+C ≠ 0)]
  have smaller : α ≤ η := by linarith only [cost,mul_nonneg hC hα.le]
  obtain ⟨w,u,hw,hu,cap⟩ := sharp α hα
  refine ⟨w,u,hw.trans smaller,hu.trans smaller,(value (by positivity) cap m hm).trans ?_⟩
  rw [mul_add,← mul_div_assoc]
  exact add_le_add_right (by linarith only [cost,hα]) _


/-- The local sharp assumption after angular projection. A different
pair of labels may be used for each harmonic. -/
def StationWaveProjectedTests (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (d l : ℝ) (ρ : ℝ → ℝ)
    (Y : FrameOp) (q : List Factor) (M δ H : ℝ) : Prop :=
  ∀ m : ModeIndex, m.type = .odd →
  ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
    (0 ≤ k ∨ |Records.dialCenteredFreq l k| < δ*(1+s^2)) →
    H ≤ 1+s^2+|(k:ℝ)| →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let v := stationWaveUndo Y q
      let y := amplitudePoint hz.1
      ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 d → ∀ η > (0:ℝ),
        ∃ w u : Label, ‖amplitudePoint (amplitude_valid c.quantum w) - v y‖ ≤ η ∧
          ‖amplitudePoint (amplitude_valid c.quantum u) - v (Complex.I • y)‖ ≤ η ∧
          ‖stationWaveMomentScore c m (flightFrameTimeMoment e z₀ F l ρ k w u r)‖ ≤
            M/(1+s^2+|(k:ℝ)|)^15 + η

theorem stationWaveProjectSharp (c : Constants) :
    ∃ P ≥ (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x} {z₀ : Label}
      {F : QuotientPoint → QuotientPoint} {d l : ℝ} {ρ : ℝ → ℝ}
      {Y : FrameOp} {q : List Factor} {M δ H : ℝ}, 0 ≤ M →
      StationWaveSharpTests e z₀ F d l ρ Y q M δ H →
      StationWaveProjectedTests e z₀ F d l ρ Y q (P*M) δ H := by
  obtain ⟨P,hP,project⟩ := stationWaveSharpValue c
  refine ⟨P,hP,?_⟩
  intro x e z₀ F d l ρ Y q M δ H hM sharp m hm i s hs a ha hi high z hz unit support v y
  filter_upwards [sharp i s hs a ha hi high z hz unit support] with r hr inside
  exact project (R := 1+s^2+|(i:ℝ)|) hM (by positivity)
    (V := fun w u => flightFrameTimeMoment e z₀ F l ρ i w u r) (hr inside) m hm

end QG.Scalar.Measurements.Stations
