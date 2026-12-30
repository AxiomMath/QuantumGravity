import QG.Scalar.Laboratory.Newton.Shear.NewtonCompactAccuracy
import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderPassage
import QG.Scalar.Laboratory.Newton.Flow.NewtonReferenceDerivative
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedEquation

/-! Physical L² tracking of the exact forward-sheared trajectory
suffices for both the moving comparison and its terminal reading. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet (amplitude_norm_of_X x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)

/-- The signed evolution accepts an entry bound at one label order and
returns a bound throughout the motion at the output order. The row
coefficient and high bound are uniform in the requested tracking accuracy. -/
def NewtonMixedFlow (rate : ℕ → ℝ) (nIn nOut : ℕ) {F : Chart c}
    (e : Canonical.Evolution F) (z : Label) (t : ℝ) : Prop :=
  ∀ R > (0:ℝ), ∃ B > (0:ℝ), ∃ K ≥ (0:ℝ),
    ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {x : Amp}, Amplitude x → (∀ j, Amplitude (weightAmp (labelWeight j) x)) →
      normAmp (weightAmp (labelWeight nIn) x) ≤ R →
      xNorm 2 (toEnergy c x - newtonStrongCentre c (energyData c z)) ≤ r →
      ∃ f : ℝ → Amp, f 0 = x ∧ (∀ u, Amplitude (f u)) ∧
        (∀ u, Amplitude (weightAmp (labelWeight 1) (f u))) ∧
        ∀ u, |u| ≤ t → (∀ j, Amplitude (weightAmp (labelWeight j) (f u))) ∧
          normAmp (weightAmp (labelWeight nOut) (f u)) ≤ B ∧
          normAmp (toEnergy c (f u) - newtonStrongCentre c (e.flow (energyData c z) u)) ≤ ε ∧
          NewtonSignedEquation S.design trial.stages completedSectors rate K L f u

/-- The signed evolution with a common entry and propagated label order. -/
def NewtonSignedFlow (rate : ℕ → ℝ) (n : ℕ) {F : Chart c}
    (e : Canonical.Evolution F) (z : Label) (t : ℝ) : Prop :=
  NewtonMixedFlow S trial rate n n e z t

/-- A compact X₂ reference and the propagated label bound suffice for
the entire passage. The same scale and the same solution work at all
times in the signed motion, including the final date. -/
theorem newton_signed_mixed_passage {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first nIn nOut : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hnOut : 70 ≤ nOut) {F : Chart c} {e : Canonical.Evolution F}
    {T : History → Tangent} {z : Label} {δ t : ℝ}
    (he : Geometry.ShortSignedEntrance e T z δ t)
    (hQ : ∀ w ∈ newtonTrialCentres e z t, Amplitude w ∧ 0 < normAmp w)
    (hc : IsCompact (ampLp '' newtonTrialCentres e z t))
    (solve : NewtonMixedFlow S trial rate nIn nOut e z t) :
    NewtonMixedPassage S trial 320 nIn nOut z (e.flow (energyData c z) t) t (newtonTrialCentres e z t) := by
  let X₀ (u : ℝ) := newtonStrongCentre c (e.flow (energyData c z) u)
  let Q := newtonTrialCentres e z t
  have mem (u : ℝ) (hu : |u| ≤ t) : X₀ u ∈ Q := ⟨u,abs_le.mp hu,rfl⟩
  have hX : ∀ w ∈ Q, X 2 w := by
    obtain ⟨_,_,strong⟩ := newton_strong_centre c
    rintro _ ⟨u,hu,rfl⟩
    exact (strong ((he.solves.2 u (abs_le.mp ((abs_le.mpr hu).trans he.horizon.2.le))).2.1 2)).1
  obtain ⟨lo,hlo,hi,_,σ,hσ,energy⟩ := newton_energy_range hQ hc
  intro D hD ρ hρ R hR
  obtain ⟨B,hB,K,hK,motion⟩ := solve R hR
  refine ⟨B,hB,?_⟩
  intro ε hε
  obtain ⟨η,hη,upgrade⟩ := newton_compact_accuracy hX (newton_reference_compact he)
    (mul_nonneg (Real.sqrt_nonneg c.hbar) hB.le) (lt_min hε hρ)
  obtain ⟨r,hr,evolve⟩ := motion (min η σ) (lt_min hη hσ)
  refine ⟨r,hr,?_⟩
  filter_upwards [evolve,newton_signed_equation S.design trial.stages completedSectors windows
    (hi := hi) hlo hK t,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop B]
    with L get ready hB' x hx hw hSize hNear
  obtain ⟨f,h0,hf,hf₁,path⟩ := get hx hw hSize hNear
  obtain ⟨M,hM,hExp,run⟩ := ready
  have ht : |t| ≤ t := (abs_of_nonneg he.horizon.1).le
  have bounds (u : ℝ) (hu : |u| ≤ t) :
      xNorm 2 (toEnergy c (f u) - X₀ u) ≤ min ε ρ ∧
      normAmp (toEnergy c (f u))^2 ∈ Icc lo hi := by
    obtain ⟨weights,hN,dist,_⟩ := path u hu
    obtain ⟨h₃,h₃N⟩ := newton_energy_label c 3 (hf u) (weights 4)
    have h₄ := (newton_lower_label (by omega : 4 ≤ nOut) (hf u) (weights nOut)).2.trans hN
    have h₃B := h₃N.trans (mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg _))
    have hAmp := (newton_label_lower_amplitudes c (hf u) (hf₁ u)).1
    exact ⟨upgrade _ (mem u hu) h₃ h₃B (dist.trans (min_le_left _ _)),
      energy _ (mem u hu) hAmp (dist.trans (min_le_right _ _))⟩
  refine ⟨f,M,h0,(path t ht).2.1,(bounds t ht).1.trans (min_le_left _ _),
    hM,hExp,hf,hf₁,?_⟩
  intro u hu
  rw [uIcc_of_le he.horizon.1] at hu
  have hTime : |u| ≤ t := (abs_of_nonneg hu.1).trans_le hu.2
  obtain ⟨weights,hN,_,eq⟩ := path u hTime
  have h₁₈ := (newton_lower_label (by omega : 18 ≤ nOut) (hf u) (weights nOut)).2.trans hN
  obtain ⟨close,hI⟩ := bounds u hTime
  exact ⟨weights,h₁₈.trans hB',⟨X₀ u,mem u hTime,close.trans (min_le_right _ _)⟩,run hI eq D⟩

/-- Specialize the signed passage to the same entry and exit label order. -/
theorem newton_signed_passage {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first n : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hn : 70 ≤ n) {F : Chart c} {e : Canonical.Evolution F}
    {T : History → Tangent} {z : Label} {δ t : ℝ}
    (he : Geometry.ShortSignedEntrance e T z δ t)
    (hQ : ∀ w ∈ newtonTrialCentres e z t, Amplitude w ∧ 0 < normAmp w)
    (hc : IsCompact (ampLp '' newtonTrialCentres e z t))
    (solve : NewtonSignedFlow S trial rate n e z t) :
    NewtonOrderPassage S trial 320 n z (e.flow (energyData c z) t) t (newtonTrialCentres e z t) :=
  newton_signed_mixed_passage S trial windows hn he hQ hc solve

end QG.Scalar.Laboratory
