import QG.Scalar.Geometry.Flow.EinsteinTransport

/-! A common small-energy radius gives physical core control at all signed
dates in a prescribed compact interval. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_time_core {c : Constants} (F : EinsteinFlow c)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {x : Amp}, SmoothEnergy x → xNorm 6 x ≤ d →
    ∀ {t : ℝ}, |t| ≤ τ →
      (∃ T : ℝ, |t| < T ∧ F.TangentInterval K x T) ∧
      CoreOperator c K (fun v => F.tangent x v t) := by
  obtain ⟨d₀, hd₀, _, ρ, hρ, _, K, hK, hInterval⟩ := F.reversible_intervals
  let d := min d₀ (ρ / τ)
  have hd : 0 < d := lt_min hd₀ (div_pos hρ hτ)
  have hτd : τ ≤ ρ / d := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]
    exact (le_div_iff₀ hτ).1 (min_le_right d₀ (ρ / τ))
  refine ⟨d, hd, K, hK, ?_⟩
  intro x hx hxNorm t ht
  obtain ⟨T, S, htT, _, _, htS₂, hForward, hReverse, hBack⟩ :=
    hInterval (δ := d) ⟨hd, min_le_left _ _⟩ hx hxNorm (ht.trans hτd)
  exact ⟨⟨T, htT, hForward⟩, hForward.core hReverse hK htT htS₂ hBack⟩

end QG.Scalar.Fields
