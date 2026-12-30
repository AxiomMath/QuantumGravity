import QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveEstimate

/-! Polarization of the two scalar intensity limits in the physical norm. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Fields Scattering Geometry.Dirichlet
open private weakNorm weakHilbert
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private CenterWaveLp from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The weighted intensities for the density and its square recover the
strong L² limit of the wave pullback. No convergence of its pointwise
kernel or spatial derivatives is required. -/
theorem newton_wave_limit {u y : ℕ → ↥freeSpace} {x : ↥freeSpace}
    {w : ℕ → CenterWaveLp} {w₀ : CenterWaveLp} {d : ℕ → Space3 → ℝ} {D C : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 w₀))
    (hIso : ‖w₀‖ = weakNorm x)
    (hdM : ∀ᶠ n in atTop, AEStronglyMeasurable (d n) volume)
    (hdB : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |d n b| ≤ C)
    (hd : ∀ᵐ b ∂volume, Tendsto (fun n => d n b) atTop (𝓝 D))
    (hPull : ∀ᶠ n in atTop,
      weakNorm (y n) ^ 2 ≤ (∫ b, ‖w n b‖ ^ 2 * d n b ^ 2) ∧
        trialWeakPhasePair (y n) (u n) = 2 * ∫ b, ‖w n b‖ ^ 2 * d n b) :
    Tendsto (fun n => weakNorm (y n - D • x)) atTop (𝓝 0) := by
  have h₁ := newton_intensity_limit w w₀ d hw hdM hdB hd
  have h₂ := newton_intensity_limit w w₀ (fun n b => d n b ^ 2) (C := C ^ 2) hw
    (hdM.mono fun _ h => h.pow 2)
    (hdB.mono fun _ h => h.mono fun b hb => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2)
    (hd.mono fun _ h => h.pow 2)
  have hU : Tendsto (fun n => weakHilbert (u n)) atTop (𝓝 (weakHilbert x)) :=
    (weakHilbert.continuous.tendsto _).comp hu
  have hBound := (h₂.sub (h₁.const_mul (2*D))).add ((hU.norm.pow 2).const_mul (D^2))
  rw [hIso, show weakNorm x ^ 2 * D ^ 2 - 2*D*(weakNorm x ^ 2 * D) +
      D ^ 2 * ‖weakHilbert x‖ ^ 2 = 0 by unfold weakNorm; ring] at hBound
  have hSq : Tendsto (fun n => weakNorm (y n - D • u n) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hPull] with n hn
    have hInner : ⟪weakHilbert (y n),weakHilbert (u n)⟫_ℝ =
        ∫ b, ‖w n b‖ ^ 2 * d n b :=
      mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num) hn.2
    simp only [weakNorm,map_sub,map_smul,norm_sub_sq_real,real_inner_smul_right,hInner,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hNorm : ‖weakHilbert (y n)‖ ^ 2 ≤ _ := hn.1
    linarith only [hNorm]
  have hError : Tendsto (fun n => weakHilbert (y n) - D • weakHilbert (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hSq.sqrt
    simp only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),weakNorm,map_sub,map_smul] at h
    exact h
  have hTotal : Tendsto (fun n => weakHilbert (y n)) atTop (𝓝 (D • weakHilbert x)) := by
    simpa only [sub_add_cancel,zero_add] using hError.add (hU.const_smul D)
  simpa only [weakNorm,map_sub,map_smul] using tendsto_iff_norm_sub_tendsto_zero.mp hTotal

end QG.Scalar.Laboratory
