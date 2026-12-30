import QG.Scalar.Fields.Returns.Sharp.SharpReturnPairing

/-! The gap integral can use a frozen bra on a short duration interval.
A uniform continuity modulus then transfers the lower pairing to the
actual moving finite-count bra. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

/-- The interval comparison only differentiates the scalar test times the
frozen vector. The moving bra incurs the explicit uniform norm error. -/
theorem sharpReturn_pairing_in_interval_of_frozen (B : Spectrum H) {L a c d : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hcd : c < d)
    (v ξ f₀ : H.E) {β δ ε η M₀ M₁ ρ C : ℝ} (hβ : 0 ≤ β)
    {f F F' : ℝ → H.E} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc c d)) (hψpos : ∀ t ∈ Icc c d, 0 ≤ ψ t)
    (hF : ∀ t, F t = (ψ t : ℂ) • f₀)
    (hderiv : ∀ t ∈ Icc c d, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Icc c d)) (hM₁ : ∀ t ∈ Icc c d, ‖F' t‖ ≤ M₁)
    (hc : F c = 0) (hd : F d = 0) (hM₀ : ‖f₀‖ ≤ M₀)
    (hpos : 2*δ ≤ β * (⟪f₀,v⟫_ℂ).re)
    (hwait : ∀ t ∈ Icc c d,
      ‖B.bounded (wave (-(L*t))) v - wave (-(L*t)) a • v‖ ≤ ε)
    (hlow : ‖B.P (Iic (2*a)) ξ‖ ≤ η) (herrors : M₀ * (β*ε+η) ≤ δ/2)
    (hgap : (d-c) * (M₁ * ((L*a)⁻¹ * ‖ξ‖)) < δ/2 * (∫ t in c..d, ψ t))
    (hclose : ∀ t ∈ Icc c d, ‖f t-f₀‖ ≤ ρ) (hinput : ‖(β : ℂ) • v+ξ‖ ≤ C) :
    ∃ t ∈ Icc c d,
      δ-ρ*C ≤ ‖⟪f t,B.bounded (wave (-(L*t))) ((β : ℂ) • v + ξ)⟫_ℂ‖ := by
  obtain ⟨t,ht,hbound⟩ := sharpReturn_pairing_in_interval B hL ha hcd v ξ hβ
    (f := fun _ => f₀) hψ hψpos hF hderiv hF' hM₁ hc hd (fun _ _ => hM₀)
    (fun _ _ => hpos) hwait hlow herrors hgap
  let u := B.bounded (wave (-(L*t))) ((β : ℂ) • v+ξ)
  have hu : ‖u‖ ≤ C := by
    let U := unitaryPhase B (waveBB (-(L*t)))
      (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
    exact (U.norm_map _).trans_le hinput
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hclose t ht)
  have he : ‖⟪f₀,u⟫_ℂ-⟪f t,u⟫_ℂ‖ ≤ ρ*C := by
    rw [← inner_sub_left]
    have hn : ‖f₀-f t‖ ≤ ρ := by rw [norm_sub_rev]; exact hclose t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hn hu (norm_nonneg _) hρ)
  have hs : ‖⟪f₀,u⟫_ℂ‖ ≤ ‖⟪f₀,u⟫_ℂ-⟪f t,u⟫_ℂ‖ + ‖⟪f t,u⟫_ℂ‖ := by
    simpa only [sub_add_cancel] using norm_add_le (⟪f₀,u⟫_ℂ-⟪f t,u⟫_ℂ) ⟪f t,u⟫_ℂ
  change δ ≤ ‖⟪f₀,u⟫_ℂ‖ at hbound
  exact ⟨t,ht,by linarith⟩

end QG.Scalar.Fields
