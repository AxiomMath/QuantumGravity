import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient

/-! Uniform quadratic gradient errors from weighted label continuity. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_energy_label)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

private theorem broad_path_size_of_labels {c : Constants} {L b : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    (T : ℝ) (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hc : ∀ᶠ n in atTop, ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s)))))
    (m : ℕ) : ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T, xNorm m (y n s) ≤ K * |b n| := by
  let F (n : ℕ) (s : ℝ) := ampLp (weightAmp (labelWeight (m + 1)) (toAmp c (y n s)))
  have hChoice (n : ℕ) : ∃ q : ℝ, Continuous (F n) →
      ∀ s ∈ uIcc (0 : ℝ) T, ‖F n s‖ ≤ ‖F n q‖ := by
    by_cases hCont : Continuous (F n)
    · obtain ⟨q, _, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ hCont.norm.continuousOn
      exact ⟨q, fun _ _ hs => hMax hs⟩
    · exact ⟨0, fun h => (hCont h).elim⟩
  choose q hMax using hChoice
  obtain ⟨D, hD, hSize⟩ := (hEntry q).input.size (m + 1)
  have hRoot : 0 ≤ Real.sqrt c.hbar := Real.sqrt_nonneg _
  refine ⟨Real.sqrt c.hbar * D, mul_nonneg hRoot hD, ?_⟩
  have hNorm (n : ℕ) (s : ℝ) :
      ‖F n s‖ = normAmp (weightAmp (labelWeight (m + 1)) (toAmp c (y n s))) :=
    ampLp_norm ((hEntry (fun _ => s)).input.weighted n (m + 1))
  filter_upwards [hc, hSize] with n hCont hBound s hs
  have hInput := (hEntry (fun _ => s)).input
  have hEnergy := newton_energy_label c m (hInput.valid n) (hInput.weighted n (m + 1))
  calc
    xNorm m (y n s) = xNorm m (toEnergy c (toAmp c (y n s))) :=
      (xNorm_eq_of_ae m (toEnergy_toAmp c (y n s))).symm
    _ ≤ Real.sqrt c.hbar * ‖F n s‖ := by rw [hNorm]; exact hEnergy.2
    _ ≤ Real.sqrt c.hbar * ‖F n (q n)‖ :=
      mul_le_mul_of_nonneg_left (hMax n (hCont (m + 1)) s hs) hRoot
    _ ≤ (Real.sqrt c.hbar * D) * |b n| := by
      rw [hNorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hBound hRoot

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The sampled entry bounds and the continuous weighted labels put the
whole signed path within the quadratic estimate at each fixed order. -/
theorem broad_path_gradient {L b : ℕ → ℝ} {y g : ℕ → ℝ → Amp} (T : ℝ)
    (hs : SmallSignal L b) (hG : BroadTrialEstimate S trial)
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hc : ∀ᶠ n in atTop, ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s)))))
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      SmoothEnergy (y n s) ∧ BroadTrialGradient c (broadTrialEnergy S trial (L n)) (y n s) (y n s + g n s)) :
    ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      X m (g n s) ∧ xNorm m (g n s) ≤ C * (b n)^2 := by
  intro m
  obtain ⟨k, K, hK, ε, hε, hEstimate⟩ := hG m
  obtain ⟨D, _, hSize⟩ := broad_path_size_of_labels T hEntry hc k
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hDecay : Tendsto (fun n => D * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb.abs.const_mul D
  refine ⟨K * D^2, mul_nonneg hK (sq_nonneg _), ?_⟩
  filter_upwards [hs.1.eventually hEstimate, hSize, hy, hDecay.eventually_le_const hε]
    with n hEstimate hSize hPath hSmall s hS
  obtain ⟨hSmooth, hGrad⟩ := hPath s hS
  have hDiff : y n s + g n s - y n s = g n s := by abel
  have hX := x_sub (hGrad.1 m) (hSmooth m)
  have hBound := hEstimate _ _ hSmooth hGrad ((hSize s hS).trans hSmall)
  rw [hDiff] at hX hBound
  refine ⟨hX, hBound.trans ?_⟩
  calc
    _ ≤ K * (D * |b n|)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) (hSize s hS) 2) hK
    _ = _ := by rw [mul_pow, sq_abs, mul_assoc]

end QG.Scalar.Dynamics.Radiation
