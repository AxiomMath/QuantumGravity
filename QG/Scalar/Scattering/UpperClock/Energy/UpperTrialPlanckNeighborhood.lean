import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckFlux

/-! A uniform flux margin around a compact family of nonzero amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- A strict flux margin on the compact family persists, with slack, on a
single norm neighborhood of all its members. -/
theorem trialPlanckFlux_near {Q : Set Amp}
    (hQ : ∀ p ∈ Q, Amplitude p ∧ 0 < normAmp p)
    (hK : IsCompact (ampLp '' Q))
    (hFlux : ∀ p ∈ Q, ‖flux p‖ ≤ normAmp p ^ 2 / 4) :
    ∃ ρ > (0 : ℝ), ∀ p ∈ Q, ∀ {q : Amp}, Amplitude q →
      normAmp (q - p) ≤ ρ → ‖flux q‖ ≤ normAmp q ^ 2 / 2 := by
  classical
  by_contra! hNoRadius
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hBad (n : ℕ) : ∃ p ∈ Q, ∃ q : Amp, Amplitude q ∧
      normAmp (q - p) ≤ δ n ∧ normAmp q ^ 2 / 2 < ‖flux q‖ :=
    hNoRadius (δ n) (by dsimp [δ]; positivity)
  choose p hp q hq hNear hBadFlux using hBad
  obtain ⟨_, ⟨p₀, hp₀, rfl⟩, φ, hφ, hPLim⟩ :=
    hK.tendsto_subseq (x := fun n => ampLp (p n))
      (fun n => Set.mem_image_of_mem ampLp (hp n))
  have hDelta : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDifference :
      Tendsto (fun n => ampLp (q (φ n)) - ampLp (p (φ n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hDelta.comp hφ.tendsto_atTop)
    rw [← ampLp_sub (hq (φ n)) (hQ (p (φ n)) (hp (φ n))).1,
      ampLp_norm (amplitude_sub (hq (φ n)) (hQ (p (φ n)) (hp (φ n))).1)]
    exact hNear (φ n)
  have hQLim : Tendsto (fun n => ampLp (q (φ n))) atTop (𝓝 (ampLp p₀)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hDifference.add hPLim
  have hQNorm : Tendsto (fun n => normAmp (q (φ n))) atTop (𝓝 (normAmp p₀)) := by
    simpa only [ampLp_norm (hq _), ampLp_norm (hQ p₀ hp₀).1] using hQLim.norm
  have hQFlux : Tendsto (fun n => flux (q (φ n))) atTop (𝓝 (flux p₀)) :=
    trialPlanckFlux_tendsto (fun n => hq (φ n)) (hQ p₀ hp₀).1
      ((ampLp_tendsto (fun n => hq (φ n)) (hQ p₀ hp₀).1).mp hQLim)
  have hLower : normAmp p₀ ^ 2 / 2 ≤ ‖flux p₀‖ :=
    le_of_tendsto_of_tendsto ((hQNorm.pow 2).div_const 2) hQFlux.norm
      (Eventually.of_forall fun n => (hBadFlux (φ n)).le)
  have hPos := pow_pos (hQ p₀ hp₀).2 2
  linarith [hFlux p₀ hp₀]

end QG.Scalar.Scattering
