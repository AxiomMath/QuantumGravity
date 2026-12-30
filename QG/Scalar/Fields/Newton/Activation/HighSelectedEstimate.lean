import QG.Scalar.Fields.Newton.Activation.HighTrialSlope
import QG.Scalar.Fields.Newton.Angular.HighConeTrial
import QG.Scalar.Fields.Newton.Angular.HighThinEdge
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient

/-! Selection prices for the physical Hamiltonian and its single-row
first variation. They are independent of the incident centre, sign,
order and laboratory length. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Radiation (BroadTrialGradient)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- One cap for the stationary cone, the fixed-ball physical jets
and the two thin-edge tests, chosen before selecting the bank. -/
def highFlightCap (c : Constants) : ℝ :=
  min (highConeCap c) ((min (high_price_edge c).choose (high_thin_edge c).choose / 3)^2 / c.mass)

theorem high_flight_cap (c : Constants) :
    0 < highFlightCap c ∧ highFlightCap c ≤ highConeCap c := by
  have hr := (high_price_edge c).choose_spec.1
  have hs := (high_thin_edge c).choose_spec.1
  have hm : 0 < c.mass := planck_pos c
  exact ⟨lt_min (high_cone_cap c).1 (by positivity),min_le_left _ _⟩

private theorem flight_radii {c : Constants} {a : ℝ} (ha : a ≤ highFlightCap c) :
    3 * Real.sqrt (c.mass * a) ≤ min (high_price_edge c).choose (high_thin_edge c).choose := by
  have hr := (high_price_edge c).choose_spec.1
  have hs := (high_thin_edge c).choose_spec.1
  have hm : 0 < c.mass := planck_pos c
  have hMass := (le_div_iff₀' hm).mp (le_min_iff.mp ha).2
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 3)).mp
    (Real.sqrt_le_iff.mpr ⟨by positivity,hMass⟩)

theorem high_flight_size {c : Constants} {a : ℝ} (ha : a ≤ highFlightCap c) :
    3 * Real.sqrt (c.mass * a) ≤ (high_price_edge c).choose :=
  (le_min_iff.mp (flight_radii ha)).1

theorem high_flight_thin_size {c : Constants} {a : ℝ} (ha : a ≤ highFlightCap c) :
    3 * Real.sqrt (c.mass * a) ≤ (high_thin_edge c).choose :=
  (le_min_iff.mp (flight_radii ha)).2

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The closing estimates use the actual restricted derivative tests,
including on smooth inputs whose inverse energy label is singular. -/
theorem high_selected_slope {m : ℕ} (hm : 6 ≤ m) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ}, 0 < L →
      1 ≤ L / scale i → ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ δ →
      ∃ g : Amp, BroadTrialGradient c (fun z =>
        newtonSignedValue S.design trial.stages (toAmp c z) L i) y g ∧
          xNorm m g ≤ D * xNorm m y ^ 2 := by
  obtain ⟨δ,D,hδ,hD,hRow⟩ := high_trial_slope S.design trial.stages trial.controls trial.positive
    (high_flight_size ha) trial.width
    ((high_cone_dilation c _).and hWide |>.mono fun _ h => h.1.trans h.2) hAngular hm
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [hRow] with i hi
  intro L hL hs y hy hSmall
  obtain ⟨g,hg,hTop,hSlope⟩ := hi hL hs hy hSmall
  exact ⟨g,⟨hg,hSlope⟩,hTop⟩

/-- At fixed order one common interpolation scale works for the
sum over the actual incident bank at every large laboratory length. -/
theorem high_selected_sum_estimate {m : ℕ} (hm : 6 ≤ m) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {e : ℝ} {B : Finset ℕ}, e ≤ c.mass*S.blocks.a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive (c.mass*S.blocks.a) (L*e) B →
      ∀ y, SmoothEnergy y → xNorm m y ≤ δ →
      ∃ R, 1 ≤ R ∧ xNorm 0 y * R ^ m = xNorm m y ∧
        HighRowEstimate m y R D (newtonGradient
          (fun z => ∑ i ∈ B, highTrialRow S.design trial.stages hL i z)) :=
  high_trial_sum_estimate S.design trial.stages trial.controls trial.positive
    (high_flight_size ha) trial.width
    ((high_cone_dilation c _).and hWide |>.mono fun _ h => h.1.trans h.2) hAngular hm

end QG.Scalar.Fields
