import QG.Scalar.Fields.Newton.Spin.NewtonPairedIntegral
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList

/-! The position integral of the complete guarded Taylor scalar. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem weighted_list_integral {α : Type*} (xs : List α) (μ : Space3 → ℂ)
    (F : α → Space3 → ℂ) (v : α → ℂ)
    (h : ∀ x ∈ xs, Integrable (fun b => μ b * F x b) ∧ v x = ∫ b, μ b * F x b) :
    Integrable (fun b => μ b * (xs.map fun x => F x b).sum) ∧
      (xs.map v).sum = ∫ b, μ b * (xs.map fun x => F x b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hvx⟩ := h x List.mem_cons_self
    obtain ⟨ht, hvt⟩ := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact ⟨hx.add ht, by rw [integral_add hx ht, hvx, hvt]⟩

private theorem weighted_polarization_integral {α : Type*} {σ : α → Type*}
    (ps : List α) (entries : (p : α) → List (σ p)) (μ : Space3 → ℂ)
    (F : (p : α) → σ p → Space3 → ℂ) (v : (p : α) → σ p → ℂ)
    (h : ∀ p ∈ ps, ∀ e ∈ entries p, Integrable (fun b => μ b * F p e b) ∧
      v p e = ∫ b, μ b * F p e b) :
    Integrable (fun b => μ b * (ps.map fun p => ((entries p).map fun e => F p e b).sum).sum) ∧
      (ps.map fun p => ((entries p).map (v p)).sum).sum =
        ∫ b, μ b * (ps.map fun p => ((entries p).map fun e => F p e b).sum).sum := by
  exact weighted_list_integral ps μ (fun p b => ((entries p).map fun e => F p e b).sum)
    (fun p => ((entries p).map (v p)).sum) fun p hp =>
      weighted_list_integral (entries p) μ (F p) (v p) (h p hp)

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

variable {f : Amp} (hf : Amplitude f) (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d))
    (hX : ∀ b, X 2 (trialLocalizedWave g θ θ' b (toEnergy c f)))

local notation "ρ" => newtonPositionIntensity θ (toEnergy c f)
local notation "V" => newtonCenteredColumn g θ θ' (toEnergy c f)
local notation "μ" => fun b => ((ρ b * trialFreeColumnEnergy (V b) : ℝ) : ℂ)

include hfc hfs hX in
/-- The complete zero-time Taylor scalar integrates the physical guard
and all of the paired polarizations against the same center density. -/
theorem newton_taylor_integral {β : ℝ} (hβ : 0 ≤ β) (ps : List TrialRealTaylorTerm) :
    let Y := fun b => μ b * (((β * trialFreeColumnEnergy (V b) : ℝ) : ℂ) +
      (ps.map fun p => (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => V b)).sum).sum)
    Integrable Y ∧ newtonTaylorList c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hβ ps ⟨f,hf⟩ = ∫ b, Y b := by
  have hBias := newton_gram_integral c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hf hfc hfs hX
    (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le)
  simp only [newton_constant_weight] at hBias
  have hList := weighted_polarization_integral ps TrialRealTaylorTerm.polarization μ
    (fun _ e b => (e.2 + trialConjugateForm e.2) (fun _ => V b))
    (fun _ e => newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn e.1 e.2 ⟨f,hf⟩)
    fun p _ e he => newton_paired_integral c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hf hfc hfs hX
      e.1 e.2 (p.polarization_spec.1 e he)
  dsimp only
  simp only [mul_add, newtonTaylorList]
  refine ⟨hBias.1.add hList.1, ?_⟩
  rw [integral_add hBias.1 hList.1, hBias.2, hList.2]

end QG.Scalar.Fields
