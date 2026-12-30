import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsReached
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsScale
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionReachedShells
import QG.Scalar.Integration.Splitting.RegisteredConversionStarts

/-! The actual local and global outer subtractions on the same choice of
nearby test. The distance floor is chosen before either installation. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

theorem sharp_shift_shell_subtraction_newton (c : Constants) :
    ∀ᶠ visible : ℕ in atTop,
    ∀ {N j₀ : ℕ} {η Ec δ a : ℝ} {W₀ : Windows} {cube : WickVertexCubeFamily N}
      {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a)
      (_hW : TrialOnsets W₀) (g : Bump) (original : ℕ → ℝ),
    let stage := fun j => W₀.stage (r j)
    ∀ᶠ first : ℕ in atTop,
    ∃ dist : ℕ → ℝ, original ≤ dist ∧
    ∀ D : ℕ → ℝ, dist ≤ D → ∀ {s : Schedule} {B : ℝ}, 0 < B →
    ∀ {T₀ T₁ : Bool → ℕ → Op completedHilbert} {V₀ V₁ : Unitary completedHilbert completedHilbert},
    FromRows c s visible first stage Y.K (Y.A false) (nearTest c g D) T₀ 1 B V₀ →
    FromRows c s visible first stage Y.K (Y.A true) (nearTest c g D) T₁ 1 B V₁ →
    ∀ (t : Bool), let V := if t then V₁ else V₀
    let H := shellSubtractionActiveFrequency c
    (∀ {C₀ ρ θ θ' α β : ℝ}, 1 ≤ C₀ → 0 ≤ ρ → ρ < 1 → 2*α < 1-ρ →
      θ < θ' → θ' < 1 → ∀ M : ℝ,
      ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      let I := Icc (d^(-α)/C₀) (C₀*d^(-β))
      ∀ v : completedHilbert.E, Supported (base c) v (fun _ k _ =>
        Body.energy c k ∈ Icc (d^(1-ρ)/C₀) (C₀*d^(1+ρ)) ∧
        (responseBandSums c I k).1 ≤ d^(1-θ')) →
      ∀ sign : Bool, ∃ y : completedHilbert.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then V else V.symm) v - y‖ ≤ K*d^(-M)*‖v‖ ∧
        Supported (base c) y (fun _ k _ =>
          Body.energy c k ∈ Icc (d^(1-ρ)/(9*C₀)) ((9*C₀)*d^(1+ρ)) ∧
          (responseBandSums c I k).1 ≤ d^(1-θ)) ∧
        ∀ {U : Set ℝ}, MeasurableSet U → U ⊆ Ioi H → ∀ h : Prop,
          Supported (base c) v (fun _ k σ => ResponseMaxTTIn c U k σ ↔ h) →
            Supported (base c) y (fun _ k σ => ResponseMaxTTIn c U k σ ↔ h)) ∧
    (∀ {C₁ C₀ θ θ' : ℝ}, 1 ≤ C₁ → 0 < C₀ → 0 ≤ θ' → θ < θ' → θ' < 1 → ∀ M : ℝ,
      ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ v : completedHilbert.E,
      Supported (base c) v (fun _ k σ => ShiftHardShell c C₁ C₀ d θ' k σ) →
      ∀ sign : Bool, ∃ y : completedHilbert.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then V else V.symm) v - y‖ ≤ K*d^(-M)*‖v‖ ∧
        Supported (base c) y (fun _ k σ => ShiftHardShell c C₁ C₀ d θ k σ) ∧
        ∀ {U : Set ℝ}, MeasurableSet U → U ⊆ Ioi H → ∀ h : Prop,
          Supported (base c) v (fun _ k σ => ResponseMaxTTIn c U k σ ↔ h) →
            Supported (base c) y (fun _ k σ => ResponseMaxTTIn c U k σ ↔ h)) := by
  filter_upwards [shell_subtraction_newton_reached_events c] with visible hEvents
  intro N j₀ η Ec δ a W₀ cube Z Y hW g original stage
  filter_upwards [Y.raw, eventually_ge_atTop (visible+7),
    QG.Scalar.Integration.registeredConversionStarts c W₀ hW.step visible j₀] with first hRaw hFirst hStarts
  have hSelect := fun j hj => (hStarts j hj).2.2.2.2
  obtain ⟨dist, w, hOriginal, hWidth, hPaid⟩ :=
    shell_subtraction_paid_near_distances g original zero_le_one Y.hidden hRaw hFirst hSelect
  refine ⟨dist, hOriginal, ?_⟩
  intro D hD s B hB T₀ T₁ V₀ V₁ h₀ h₁ t V H
  obtain ⟨hTransfer, hPrice⟩ := hPaid D hD
  have hRows : FromRows c s visible first stage Y.K (Y.A t) (nearTest c g D)
      (if t then T₁ else T₀) 1 B V := by
    cases t
    · exact h₀
    · exact h₁
  have hPrices (t i : Bool) (j : ℕ) (hj : first ≤ j) :
      24 * w j * ‖difference c visible stage ((if t then T₁ else T₀) i) j‖ ≤ 1 := by
    cases t
    · exact hPrice false h₀ i j hj
    · exact hPrice true h₁ i j hj
  obtain ⟨hHard, hTT⟩ := hEvents (first := first) Y g D t
  have hm : 0 < c.mass := reached_prefix_mass_pos
  constructor
  · intro C₀ ρ θ θ' α β hC₀ hρ hρ' hSep hGap hθ' M
    have hC := zero_lt_one.trans_le hC₀
    let p (d : ℝ) := c.mass*(d^(1-ρ)/C₀)
    let q (d : ℝ) := c.mass*(C₀*d^(1+ρ))
    let J (d : ℝ) := Icc (d^(-α)/C₀) (C₀*d^(-β))
    have hp : Tendsto p atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hρ')).atTop_div_const hC).const_mul_atTop hm
    have hForm := shell_subtraction_newton_reached_forms Y hB g D w h₀ h₁ hFirst hSelect
      hRaw hWidth hTransfer hPrices θ p q hp J (fun _ => measurableSet_Icc)
      (shell_subtraction_filling_separation c hC hSep) t
    exact sharp_shift_shell_filling_subtraction_reached hRows hB hC₀ hρ hρ' hGap hθ' hForm hTT M
  · intro C₁ C₀ θ θ' hC₁ hC₀ hθ₀ hGap hθ' M
    have hC := zero_lt_one.trans_le hC₁
    let p (d : ℝ) := c.mass*(d/C₁)
    let q (d : ℝ) := c.mass*((C₁+1)*d)
    let J (d : ℝ) := Ioi (impulseHardThreshold C₀ d)
    have hp : Tendsto p atTop atTop := (tendsto_id.atTop_div_const hC).const_mul_atTop hm
    have hForm := shell_subtraction_newton_reached_forms Y hB g D w h₀ h₁ hFirst hSelect
      hRaw hWidth hTransfer hPrices θ p q hp J (fun _ => measurableSet_Ioi)
      (shell_subtraction_hard_separation c hC hC₀) t
    exact sharp_shift_shell_hard_subtraction_reached hRows hB hC₁ hθ₀ hGap hθ' hForm (hHard hC₀) hTT M

end QG.Scalar.Dynamics.Radiation
