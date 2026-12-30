import QG.Scalar.Fields.Newton.Activation.NewtonSignedNearRows
import QG.Scalar.Fields.Newton.Activation.NewtonSignedRowUnique
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Flow.NewtonTrialCentres

/-! The signed row test on all seven trial families at order 322. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (scale)
open QG.Scalar.Laboratory (NewtonTrialFits newtonTrialCentres newton_trial_centres
  newtonSignedValue NewtonSignedRow newtonWindowCost)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- The clock can pay this price as soon as the two cap sequences
and the mass parameter are fixed, before the windows are chosen. -/
def newtonRowRate (c : Constants) (a C₀ : ℝ) (b : ℕ → ℕ) (ℓ C : ℕ → ℝ) : ℕ → ℝ :=
  if h : 0 < a ∧ 0 < C₀ then (newton_signed_near_rows c h.1 h.2 b ℓ C).choose else fun _ => 1

/-- The Taylor and two Gram tests are local to one annulus. Their
constant may depend on its stage but is fixed before the radii, scale
and input. Both inequalities describing the near list are retained. -/
def NewtonRawRows (c : Constants) (a : ℝ) (b : ℕ → ℕ) (ℓ C : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → 1 ≤ ℓ j → ∀ L r : ℝ, 1 ≤ L → 1 ≤ r →
    L ≤ (j+1 : ℝ)*r → r ≤ (j+1 : ℝ)*L →
    ∀ {f : Amp}, Amplitude f → (∀ u, Amplitude (weightAmp (labelWeight u) f)) →
      normAmp (weightAmp (labelWeight 322) f) ≤ j+1 →
      X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4 →
      let e := normAmp (toEnergy c f)^2
      L*e/4 ≤ c.mass*a*r → c.mass*a*r ≤ 4*(L*e) → L*e < 2*(c.mass*a)*r →
        NewtonRawStage c a b ℓ j L r f (C j)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
  {b : ℕ → ℕ} {ℓ C : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- On a common product tail all calibrated references use the same
selected rows. Any smooth direction representing the physical first
variation can be used in the signed equation. -/
theorem newton_signed_trial_rows (ha : S.blocks.a ≤ 1)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower)
    (paid : ∀ᶠ j : ℕ in atTop, newtonRowRate c S.blocks.a C₀ b ℓ C j ≤ |rate j|)
    (raw : NewtonRawRows c S.blocks.a b ℓ C)
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ) :
    NewtonTrialFits e T δ (fun z _ t =>
      ∀ R : ℝ, ∃ K ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ p ∈ newtonTrialCentres e z t, ∀ {f : Amp}, Amplitude f →
        (∀ u, Amplitude (weightAmp (labelWeight u) f)) →
        normAmp (weightAmp (labelWeight 322) f) ≤ R →
        X 2 (toEnergy c f) → xNorm 2 (toEnergy c f - p) ≤ ρ →
        let m := normAmp (toEnergy c f)^2
        ∀ i : ℕ, L*m/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*(L*m) →
          let B := fun y => newtonSignedValue S.design trial.stages y L i
          let price := K * (1 + |rate (S.design.windows.stage (scale i))|)
          (∃ D : Amp, NewtonSignedRow c completedSectors (trial.stages.rows S.design i) L
              price (B f) f D ∧
            (∀ u, Amplitude (weightAmp (labelWeight u) D)) ∧
            ∀ g : Amp, Amplitude g → (∀ u, Amplitude (weightAmp (labelWeight u) g)) →
              HasDerivAt (fun r : ℝ => B (f + r • g)) (-2 * (pairAmp D g).im) 0) ∧
          ∀ D : Amp, Amplitude D →
            (∀ g : Amp, Amplitude g → (∀ u, Amplitude (weightAmp (labelWeight u) g)) →
              HasDerivAt (fun r : ℝ => B (f + r • g)) (-2 * (pairAmp D g).im) 0) →
            NewtonSignedRow c completedSectors (trial.stages.rows S.design i) L price (B f) f D ∧
              ∀ u, Amplitude (weightAmp (labelWeight u) D)) := by
  have ha₀ : 0 < S.blocks.a := S.fit.region.a_pos
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hY : 0 < Real.sqrt (c.mass*S.blocks.a)/8 :=
    div_pos (Real.sqrt_pos.mpr (mul_pos hm ha₀)) (by norm_num)
  have margin : newtonTaylorBudget c * Real.sqrt S.blocks.a ≤ min 1 trial.stages.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans trial.margin
  have windowPrice := (newton_signed_near_rows c ha₀ trial.positive b ℓ C).choose_spec.2
    (σ := S.core.fullSignedComparisonData) S.design (A := S.fit.region) trial.stages
    trial.controls margin trial.width windows
  have hpos : 0 < S.blocks.a ∧ 0 < C₀ := ⟨ha₀, trial.positive⟩
  intro v q f V hCal
  filter_upwards [newton_trial_centres S.design trial.stages trial.bounds trial.controls
    trial.positive ha trial.margin hb hslow trial.width completedSectors rfl e T δ hY
    v q f V hCal] with a₁ good
  intro hα ht z h hz he R
  obtain ⟨hQ,hc,hX,_⟩ := good hα ht z h hz he
  obtain ⟨ρ,hρ,K,hK,use⟩ := windowPrice
    (by simpa only [newtonRowRate, dite_eq_left hpos] using paid) hQ hc (fun p hp => (hX p hp).2) R
  refine ⟨K, hK, ρ, hρ, ?_⟩
  filter_upwards [use] with L test
  intro p hp x hx hw hR hy hClose m i left right B price
  have row := test p hp hx hw hR hy hClose i left right
    (fun _ hj hℓ hL hLo hHi hLabel hCap hUpper =>
      raw _ hj hℓ L (scale i) hL (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hLo hHi
        hx hw hLabel hy hCap left right hUpper)
  exact ⟨row, fun _ hd hDeriv =>
    newton_signed_row_of_derivative (t := B) row hd hDeriv⟩

end QG.Scalar.Fields
