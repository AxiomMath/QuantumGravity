import QG.Scalar.Fields.Newton.Spin.NewtonSpinComponents
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearAverage
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

/-! The position integral of the zero-time nonlinear spin pairing. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialNonlinearSpinKernel trialNonlinearSpinKernel_continuous
  trialNonlinearSpinKernel_support from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries

set_option autoImplicit false

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
variable {n : ℕ} (ε : Fin n → Bool)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

/-- The localized nonlinear position density summed over all Cartesian spins. -/
def newtonNonlinearPosition (c : Constants) (f : Amp) (b : Space3) : ℂ :=
  ∑ d : Spins (o+2), ∑ e : Spins (i+2),
    trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e
      (fun j k => f k (d j)) (fun j k => f k (e j)) b

/-- The spin row on continuous compact amplitudes has an absolutely
integrable position density whose integral equals the full pairing. -/
theorem newton_nonlinear_integral {D : Set Space3}
    (hgi : Integrable g) (hθc : Continuous θ) (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R C : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) (hA : ∀ j, TrialSlotEigen A j (ε j))
    (c : Constants)
    (hC : ∀ d e z, ‖trialNonlinearSpinKernel hg hθm hθ'm hθ hθ' hS ε A c d e z‖ ≤ C)
    {f : Amp} (hf : Amplitude f) (hfc : ∀ a, Continuous (fun k => f k a))
    (hfs : ∀ a, HasCompactSupport (fun k => f k a)) :
    Integrable (newtonNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c f) ∧
      ⟪newtonSpinProduct (o+2) hf,
        newtonSpinRow c hR
          (fun d e =>
            (trialNonlinearSpinKernel_continuous hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c d e).measurable)
          hC (trialNonlinearSpinKernel_support hg hθm hθ'm hθ hθ' hS ε A hIn c)
          (newtonSpinProduct (i+2) hf)⟫_ℂ =
        ∫ b, newtonNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c f b := by
  let Ψ (d : Spins (o+2)) (e : Spins (i+2)) :=
    trialLocalizedNonlinearPosition hg hθm hθ'm hθ hθ' hS ε A c d e
      (fun j k => f k (d j)) (fun j k => f k (e j))
  have hΨ (d : Spins (o+2)) (e : Spins (i+2)) : Integrable (Ψ d e) :=
    (trialNonlinearDensity_average hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp
      hR hIn hA c d e (fun j k => f k (d j)) (fun j k => f k (e j))
      (fun j => hfc (d j)) (fun j => hfc (e j)) (fun j => hfs (d j)) (fun j => hfs (e j))).1
  have hInner (d : Spins (o+2)) : Integrable (fun b => ∑ e : Spins (i+2), Ψ d e b) :=
    integrable_finsetSum _ fun e _ => hΨ d e
  refine ⟨integrable_finsetSum _ fun d _ => hInner d, ?_⟩
  rw [newton_spin_components]
  change _ = ∫ b, ∑ d : Spins (o+2), ∑ e : Spins (i+2), Ψ d e b
  rw [integral_finsetSum _ fun d _ => hInner d]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_finsetSum _ fun e _ => hΨ d e]
  apply Finset.sum_congr rfl
  intro e _
  exact trialLocalizedNonlinearCartesian_pairing hg hθm hθ'm hθ hθ' hS ε A hgi hθc hD hSupp
    hR hIn hA c d e (fun j k => f k (d j)) (fun j k => f k (e j))
    (fun j => hfc (d j)) (fun j => hfc (e j)) (fun j => hfs (d j)) (fun j => hfs (e j)) (hC d e)

end QG.Scalar.Fields
