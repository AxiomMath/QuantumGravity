import QG.Oscillator.Products
import QG.Oscillator.FieldGraphs
import QG.Oscillator.ScaleSteps

/-! A common one-power graph bound for the letters of a mixed product. -/

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral Filter

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))

local notation "b" => occupationBasis hh U

theorem weight_step_bound (w : ℕ) {R p L C : ℝ} (hR : 0 ≤ R) (hp : 0 ≤ p)
    (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : Occupation (g + s) → ℝ),
      (∀ j, shiftLevel j ≤ d j) → LogSteps d L →
      ∀ (E : Spectrum H) (T : Entries (g + s)), MatrixColumns E.operator b T →
      (∀ i j, T i j ≠ 0 → Shift w i j) → (∀ i j, ‖T i j‖ ≤ C * d j) →
      (∀ (ζ : {z : ℂ // 0 ≤ z.re}) (x y : H.E), Graph ((weightSpectrum b d).power p) x y →
        (weightSpectrum b d).graphBound p (flight E ζ x) (C * ‖y‖)) →
      ∀ (B : Resolution g s) (l : ProductLetter), l.bounded B R →
      ∀ x y : H.E, Graph ((weightSpectrum b d).power (p + 1)) x y →
        ∃ u, productStep hh B U E l x u ∧ (weightSpectrum b d).graphBound p u (K * ‖y‖) := by
  obtain ⟨G, hG, hgen⟩ := log_steps_operator_bound (w := w) b hp hL hC
  obtain ⟨D, hD, hdisp⟩ := field_displacement_bound hh U R L p hR hL hp
  obtain ⟨F, _, hfield⟩ := field_weight_graph hh U R L p hL hp
  let K := max (max G C) (max D F)
  have hGK : G ≤ K := (le_max_left G C).trans (le_max_left _ _)
  have hCK : C ≤ K := (le_max_right G C).trans (le_max_left _ _)
  have hDK : D ≤ K := (le_max_left D F).trans (le_max_right _ _)
  have hFK : F ≤ K := (le_max_right D F).trans (le_max_right _ _)
  refine ⟨K, hG.trans_le hGK, ?_⟩
  intro d hd hlog E T hcols hshift hentry htime B l hl x y hy
  have hd' (j) : 1 ≤ d j := (shiftLevel_one j).trans (hd j)
  have hcof : Tendsto d cofinite atTop := tendsto_atTop_mono hd shiftLevel_cofinite
  obtain ⟨v, hv, hvy⟩ := powerMono (weightNonnegative b d hd')
    (le_add_of_nonneg_right zero_le_one : p ≤ p + 1) hy
  have weaken {u : H.E} {c : ℝ} (hc : c ≤ K) (hvy' : ‖v‖ ≤ ‖y‖)
      (h : (weightSpectrum b d).graphBound p u (c * ‖v‖)) :
      (weightSpectrum b d).graphBound p u (K * ‖y‖) := by
    obtain ⟨z, hz, hb⟩ := h
    exact ⟨z, hz, hb.trans (mul_le_mul hc hvy' (norm_nonneg _) (hG.le.trans hGK))⟩
  cases l with
  | generator =>
    obtain ⟨u, hu, z, hz, hb⟩ := hgen d hd' hlog E T hcols hshift hentry x y hy
    exact ⟨u, hu, z, hz, hb.trans (mul_le_mul_of_nonneg_right hGK (norm_nonneg _))⟩
  | time ζ => exact ⟨flight E ζ x, rfl, weaken hCK hvy (htime ζ x v hv)⟩
  | displacement z =>
    exact ⟨disp hh B U z x, rfl, weaken hDK hvy (hdisp B d hd' hlog hcof z hl x v hv)⟩
  | field z =>
    obtain ⟨u, hu, v, hv, hb⟩ := hfield B z hl d hd hlog x y hy
    exact ⟨u, hu, v, hv, hb.trans (mul_le_mul_of_nonneg_right hFK (norm_nonneg _))⟩

end QG.Oscillator
