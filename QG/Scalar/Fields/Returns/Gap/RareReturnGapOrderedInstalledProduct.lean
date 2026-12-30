import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledColumns

/-! The signed chronological product on the amplification and shear
columns entering the Rare comparison. -/

noncomputable section

open Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

open private installed_graph_smul installed_price_smul
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledColumns
open private graph_add_pair from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

variable {H : Hilbert}

private theorem installed_price_add {E : Spectrum H} {p C₀ C₁ : ℝ} {v₀ v₁ : H.E}
    (h₀ : E.graphBound p v₀ C₀) (h₁ : E.graphBound p v₁ C₁) :
    E.graphBound p (v₀+v₁) (C₀+C₁) := by
  obtain ⟨w₀, hw₀, hn₀⟩ := h₀
  obtain ⟨w₁, hw₁, hn₁⟩ := h₁
  exact ⟨w₀+w₁, graph_add_pair hw₀ hw₁, (norm_add_le _ _).trans (add_le_add hn₀ hn₁)⟩

private theorem installed_price_mono {E : Spectrum H} {p C D : ℝ} {v : H.E}
    (h : E.graphBound p v C) (hCD : C ≤ D) : E.graphBound p v D := by
  obtain ⟨w, hw, hn⟩ := h
  exact ⟨w, hw, hn.trans hCD⟩

private theorem installed_flow_price {E : Spectrum H} {U : ℝ → Unitary H H} {p C : ℝ}
    (hC : 0 ≤ C) (hU : RareReturnOrderedPowerFlow E U p C) {t : ℝ}
    (ht : |t| ≤ 1) {v : H.E} {B : ℝ} (hv : E.graphBound p v B) :
    E.graphBound p (U t v) (C*B) := by
  obtain ⟨w, hw, hn⟩ := hv
  exact installed_price_mono (hU t (abs_le.mp ht) hw) (mul_le_mul_of_nonneg_left hn hC)

/-- Only the two same-colour second columns and the chronological
cross column enter the signed single-input remainder. The graph rate
is quadratic in the signed Stone parameter. -/
theorem rareReturn_ordered_installed_product_taylor {E G₀ G₁ : Spectrum H} (hE : E.nonnegative)
    {U₀ U₁ : ℝ → Unitary H H} (hU₀ : Stone G₀ U₀) (hU₁ : Stone G₁ U₁)
    {p C C₂ t K₀ K₁ K₁₀ : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    (hF₀ : RareReturnOrderedPowerFlow E U₀ p C)
    (hF₁ : RareReturnOrderedPowerFlow E U₁ p C)
    (hF₀₂ : RareReturnOrderedPowerFlow E U₀ (2*p) C₂)
    (hF₁₂ : RareReturnOrderedPowerFlow E U₁ (2*p) C₂)
    {a y₀ y₁ z₀ z₁ z₁₀ : H.E}
    (hy₀ : Graph G₀.operator a y₀) (hy₁ : Graph G₁.operator a y₁)
    (hz₀ : Graph G₀.operator y₀ z₀) (hz₁ : Graph G₁.operator y₁ z₁)
    (hz₁₀ : Graph G₁.operator y₀ z₁₀)
    (h₀ : E.graphBound p z₀ K₀) (h₁ : E.graphBound p z₁ K₁) (h₁₀ : E.graphBound p z₁₀ K₁₀)
    (hHigh₀ : ∃ w, Graph (E.power (2*p)) z₀ w)
    (hHigh₁ : ∃ w, Graph (E.power (2*p)) z₁ w)
    (hHigh₁₀ : ∃ w, Graph (E.power (2*p)) z₁₀ w) :
    E.graphBound p (U₁ t (U₀ t a) - a - ((t : ℂ)*Complex.I) • (y₀+y₁))
      ((C^2*K₀/2 + C*K₁/2 + C*K₁₀)*t^2) := by
  obtain ⟨w₀, hw₀, hn₀⟩ := h₀
  obtain ⟨w₁, hw₁, hn₁⟩ := h₁
  obtain ⟨w₁₀, hw₁₀, hn₁₀⟩ := h₁₀
  obtain ⟨_, hH₀⟩ := hHigh₀
  obtain ⟨_, hH₁⟩ := hHigh₁
  obtain ⟨_, hH₁₀⟩ := hHigh₁₀
  let q := (t : ℂ)*Complex.I
  let e₀ := U₀ t a - a - q • y₀
  let e₁ := U₁ t a - a - q • y₁
  let e₁₀ := U₁ t y₀ - y₀
  have hEq : U₁ t (U₀ t a) - a - q • (y₀+y₁) = U₁ t e₀ + e₁ + q • e₁₀ := by
    simp only [e₀, e₁, e₁₀, map_sub, map_smul, smul_add, smul_sub]
    abel
  have hE₀ : E.graphBound p e₀ (C*K₀*t^2/2) := installed_price_mono
    (rareReturn_ordered_stone_taylor hE hU₀ hp ht hF₀ hF₀₂ hy₀ hz₀ hw₀ hH₀) (by gcongr)
  have hE₁ : E.graphBound p e₁ (C*K₁*t^2/2) := installed_price_mono
    (rareReturn_ordered_stone_taylor hE hU₁ hp ht hF₁ hF₁₂ hy₁ hz₁ hw₁ hH₁) (by gcongr)
  have hE₁₀ : E.graphBound p e₁₀ (|t| *(C*K₁₀)) := installed_price_mono
    (rareReturn_ordered_stone_move hE hU₁ hp ht hF₁ hF₁₂ hz₁₀ hw₁₀ hH₁₀) (by gcongr)
  have hq : ‖q‖ = |t| := by simp [q, Real.norm_eq_abs]
  change E.graphBound p (U₁ t (U₀ t a) - a - q • (y₀+y₁)) _
  rw [hEq]
  have h := installed_price_add (installed_price_add (installed_flow_price hC hF₁ ht hE₀) hE₁)
    (installed_price_smul hE₁₀ q)
  rw [hq] at h
  convert h using 1
  rw [← sq_abs t]
  ring

/-- The two first shear columns enter only linearly, using the same
signed graph propagation as the single-input comparison. -/
theorem rareReturn_ordered_installed_product_move {E G₀ G₁ : Spectrum H} (hE : E.nonnegative)
    {U₀ U₁ : ℝ → Unitary H H} (hU₀ : Stone G₀ U₀) (hU₁ : Stone G₁ U₁)
    {p C C₂ t K₀ K₁ : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    (hF₀ : RareReturnOrderedPowerFlow E U₀ p C)
    (hF₁ : RareReturnOrderedPowerFlow E U₁ p C)
    (hF₀₂ : RareReturnOrderedPowerFlow E U₀ (2*p) C₂)
    (hF₁₂ : RareReturnOrderedPowerFlow E U₁ (2*p) C₂)
    {b y₀ y₁ : H.E} (hy₀ : Graph G₀.operator b y₀) (hy₁ : Graph G₁.operator b y₁)
    (h₀ : E.graphBound p y₀ K₀) (h₁ : E.graphBound p y₁ K₁)
    (hHigh₀ : ∃ w, Graph (E.power (2*p)) y₀ w)
    (hHigh₁ : ∃ w, Graph (E.power (2*p)) y₁ w) :
    E.graphBound p (U₁ t (U₀ t b) - b) ((C^2*K₀+C*K₁)*|t|) := by
  obtain ⟨w₀, hw₀, hn₀⟩ := h₀
  obtain ⟨w₁, hw₁, hn₁⟩ := h₁
  obtain ⟨_, hH₀⟩ := hHigh₀
  obtain ⟨_, hH₁⟩ := hHigh₁
  have hE₀ : E.graphBound p (U₀ t b - b) (|t| *(C*K₀)) := installed_price_mono
    (rareReturn_ordered_stone_move hE hU₀ hp ht hF₀ hF₀₂ hy₀ hw₀ hH₀) (by gcongr)
  have hE₁ : E.graphBound p (U₁ t b - b) (|t| *(C*K₁)) := installed_price_mono
    (rareReturn_ordered_stone_move hE hU₁ hp ht hF₁ hF₁₂ hy₁ hw₁ hH₁) (by gcongr)
  have hh : U₁ t (U₀ t b) - b = U₁ t (U₀ t b - b) + (U₁ t b - b) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hh]
  convert installed_price_add (installed_flow_price hC hF₁ ht hE₀) hE₁ using 1
  ring

end QG.Scalar.Fields
