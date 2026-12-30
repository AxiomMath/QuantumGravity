import QG.Canonical.BlackHoles.Precut

/-! The original age guard and old-fibre projection, with the loss of
removing the intervening translating-momentum and age-frequency cut. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped InnerProductSpace

namespace QG.Scalar.Evaporation.ClockPrecutAge

open QG.Canonical.Precut

variable {c : Constants} {x : Realized c} {H : ScalarModel.Null.Harmonics}
  {s : IdleLaw.Setting} {radial : ℝ → ℝ} {price : ℝ} {L : Finset ScalarModel.BH.Multiplet}

/-- Keep the installed smooth age guard and old fibre cut. Only the
intermediate translating charge restriction is omitted in this comparison. -/
def ageOnly (D : Data x H s radial price L) (v : Space x.H) : Space x.H :=
  D.fibre.compLp (D.guarded v)

/-- The age-only comparison has the exact support of the original
age guard before the pointwise fibre operator. -/
theorem ageOnly_support (D : Data x H s radial price L) (v : Space x.H)
    {I : Set ℝ} (h : tsupport radial ⊆ I) :
    ∀ᵐ q ∂(volume : Measure Four), q.1 ∉ I → ageOnly D v q = 0 := by
  filter_upwards [D.fibre.coeFn_compLp' (D.guarded v), D.guarded_ae v] with q hF hD hq
  change D.fibre.compLp (D.guarded v) q = 0
  rw [hF, hD, image_eq_zero_of_notMem_tsupport (fun hk => hq (h hk)), zero_smul, map_zero]

private theorem fibre_opNorm_le (D : Data x H s radial price L) : ‖D.fibre‖ ≤ 1 := by
  exact (show IsStarProjection D.fibre from ⟨D.fibreProjection.2, D.fibreProjection.1⟩).norm_le

private theorem energy_eq {V : Hilbert} (v : Space V) :
    ‖v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  exact integral_congr_ae (ae_of_all _ fun q => (norm_sq_eq_re_inner (𝕜 := ℂ) (v q)).symm)

/-- The squared error on the original Hilbert field is at most exactly
the guarded translating spectrum discarded by the original cut. -/
theorem apply_ageOnly_error (D : Data x H s radial price L) (v : Space x.H) :
    ‖D.apply v - ageOnly D v‖ ^ 2 ≤
      ∫ q in (translatingWindow s)ᶜ, ‖D.fourier (D.guarded v) q‖ ^ 2 := by
  let u := D.fourier (D.guarded v)
  let Δ := retainFourier s u - u
  let B := D.fibre.compLpL 2 (volume : Measure Four)
  have hEq : D.apply v - ageOnly D v = B (D.fourier.symm Δ) := by
    rw [show Δ = retainFourier s u - u from rfl, map_sub, map_sub]
    dsimp only [u]
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hNorm : ‖D.apply v - ageOnly D v‖ ≤ ‖Δ‖ := by
    rw [hEq]
    have h1 := D.fibre.norm_compLp_le (D.fourier.symm Δ)
    have h2 := mul_le_mul_of_nonneg_right (fibre_opNorm_le D) (norm_nonneg (D.fourier.symm Δ))
    rw [one_mul, D.fourier.symm.norm_map] at h2
    rw [D.fourier.symm.norm_map] at h1
    exact h1.trans h2
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq ?_
  rw [energy_eq, ← integral_indicator (translatingWindow_measurable s).compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (retainFourier s u) u, retainFourier_ae s u] with q h₁ h₂
  change ‖(retainFourier s u - u) q‖ ^ 2 =
    (translatingWindow s)ᶜ.indicator (fun q => ‖u q‖ ^ 2) q
  rw [h₁, Pi.sub_apply, h₂]
  by_cases hq : q ∈ translatingWindow s
  · rw [indicator_of_mem hq, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      indicator_of_notMem (not_not_intro hq)]
  · rw [indicator_of_notMem hq, zero_sub, norm_neg, indicator_of_mem hq]

end QG.Scalar.Evaporation.ClockPrecutAge
