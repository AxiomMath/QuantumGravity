import QG.Scalar.Fields.Newton.Spin.NewtonNonlinearIntegral
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSum
import QG.Scalar.Fields.Newton.Spin.NewtonLocalizedPair
import QG.Scalar.Fields.Newton.Spin.NewtonUnlocalizedPair
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorCoordinates

/-! Summing the physical spin slots at a fixed Fourier centre. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry
open private unlocalizedPair localizedPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The normalized inverse-Fourier intensity in the energy coordinate. -/
def newtonPositionIntensity (θ : Space3 → ℝ) (y : Amp) (b : Space3) : ℝ :=
  ∑ d : Component, ‖(trialFourierScale : ℂ) * ∫ k, cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * y k d)‖ ^ 2

/-- The translated energy coordinates for all slots of a polarized term. -/
def newtonCenteredColumn (g θ θ' : Space3 → ℝ) (y : Amp) (b : Space3) : TrialColumnSpace :=
  coordinates 0 (DS.translate (-b) (trialLocalizedWave g θ θ' b y))

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

set_option maxHeartbeats 900000 in
/-- The two signed occupations give one intensity, one free quadratic
factor and one evaluation at the same recentered column in every slot. -/
theorem newton_position_slots (hgi : Integrable g) (hθc : Continuous θ)
    (c : Constants) {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    {f : Amp} (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d))
    (b : Space3) (hX : X 2 (trialLocalizedWave g θ θ' b (toEnergy c f))) :
    let y := toEnergy c f
    let v := newtonCenteredColumn g θ θ' y b
    newtonNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c f b =
      ((newtonPositionIntensity θ y b * trialFreeColumnEnergy v : ℝ) : ℂ) * A (fun _ => v) := by
  let U (d e : Component) := ∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ *
    unlocalizedPair c θ d e (fun k => f k d) (fun k => f k e) z
  let V (d e : Component) := ∫ z : Space3 × Space3, cis ⟪b,z.2-z.1⟫_ℝ *
    localizedPair c g θ θ' d e (fun k => f k d) (fun k => f k e) z
  let W (d : Component) := ∫ k : Space3, (f k d * cis ⟪b,k⟫_ℝ) •
    trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k
  intro y v
  let o := Fintype.card (TrialNegativeSlots ε)
  let i := Fintype.card (TrialPositiveSlots ε)
  have hTail (d : Spins (o+2)) (e : Spins (i+2)) (l : Fin n) :
      trialSignedTail ε (fun r k => f k (d r)) (fun r k => f k (e r)) l =
        fun k => f k (trialSignedTail ε d e l) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm l <;> rfl
  have hU : (trialFourierScale^2 : ℂ) * (∑ d, ∑ e, U d e) =
      (newtonPositionIntensity θ y b : ℂ) := newton_unlocalized_pair c hθc hfc hfs b
  have hV : (∑ d, ∑ e, V d e) = (trialFreeColumnEnergy (∑ d, W d) : ℂ) :=
    newton_localized_pair hg hθm hθ'm hθ hθ' hS hgi hθc c hfc hfs b
  have hW : (∑ d, W d) = v :=
    newton_taylor_coordinates hg hθm hθ'm hθ hθ' hS hgi hθc c b hfc hfs hX
  unfold newtonNonlinearPosition
  simp only [trialLocalizedNonlinearPosition, hTail, ← Finset.mul_sum]
  rw [newton_spin_sum ε A U V W, ← mul_assoc, ← mul_assoc, hU, hV, hW, Complex.ofReal_mul]

end QG.Scalar.Fields
