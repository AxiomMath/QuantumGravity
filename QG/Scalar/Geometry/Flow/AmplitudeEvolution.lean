import QG.Scalar.Geometry.Flow.AmplitudeCurve

/-! Continuity of the actual L² amplitude representatives along a
Hamiltonian solution, for increments and for admissible initial amplitudes. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace QG.Scalar.Geometry
open ScalarModel Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem toAmp_sub_eq (c : Constants) (u v : Amp) :
    toAmp c (u - v) = toAmp c u - toAmp c v := by
  funext k
  exact smul_sub _ _ _

variable {c : Constants}

/-- The increments from time zero give an actual L²-valued Lipschitz
curve without an infrared integrability assumption on the initial datum. -/
theorem HamiltonianBranch.amplitude_increments_lipschitz (H : HamiltonianBranch c) {y : Amp}
    {f : ℝ → Amp} {T : ℝ} (hf : solves H.radius H.gradient.grad y f T) :
    (∀ t, |t| ≤ T → Amplitude (toAmp c (f t - f 0))) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun t => ampLp (toAmp c (f t - f 0))) (Icc (-T) T) := by
  obtain ⟨K, hK⟩ := H.amplitude_difference hf
  have hvalid (t : ℝ) (ht : |t| ≤ T) : Amplitude (toAmp c (f t - f 0)) :=
    (hK t 0 ht (by simpa only [abs_zero] using (abs_nonneg t).trans ht)).1
  let K₀ : ℝ≥0 := ⟨max 0 K, le_max_left _ _⟩
  refine ⟨hvalid, K₀, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  change dist (ampLp (toAmp c (f t - f 0))) (ampLp (toAmp c (f s - f 0))) ≤
    max 0 K * dist t s
  have ht' := abs_le.mpr ht
  have hs' := abs_le.mpr hs
  have hsub : (f t - f 0) - (f s - f 0) = f t - f s := by abel
  rw [dist_eq_norm, ← ampLp_sub (hvalid t ht') (hvalid s hs'), ← toAmp_sub_eq, hsub,
    ampLp_norm (hK t s ht' hs').1, Real.dist_eq]
  exact (hK t s ht' hs').2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- The absolute amplitude is an actual continuous L² curve whenever the
initial energy datum has a square-integrable physical amplitude. -/
theorem HamiltonianBranch.amplitude_continuousOn (H : HamiltonianBranch c) {y : Amp}
    {f : ℝ → Amp} {T : ℝ} (hf : solves H.radius H.gradient.grad y f T)
    (hy : Amplitude (toAmp c y)) :
    (∀ t, |t| ≤ T → Amplitude (toAmp c (f t))) ∧
      ContinuousOn (fun t => ampLp (toAmp c (f t))) (Icc (-T) T) := by
  obtain ⟨hvalid, K, hLip⟩ := H.amplitude_increments_lipschitz hf
  have hAE : toAmp c y =ᵐ[volume] toAmp c (f 0) :=
    hf.1.symm.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  have h₀ : Amplitude (toAmp c (f 0)) := by
    refine ⟨fun i => (memLp_congr_ae (hAE.fun_comp (fun v => v i))).mp (hy.1 i), ?_⟩
    filter_upwards [hy.2, hAE] with k hk he
    exact he ▸ hk
  have hsum (t : ℝ) : toAmp c (f t - f 0) + toAmp c (f 0) = toAmp c (f t) := by
    rw [toAmp_sub_eq, sub_add_cancel]
  refine ⟨fun t ht => hsum t ▸ amplitude_add (hvalid t ht) h₀, ?_⟩
  have hcont : ContinuousOn (fun t => ampLp (toAmp c (f t - f 0)) + ampLp (toAmp c (f 0)))
      (Icc (-T) T) := hLip.continuousOn.add continuousOn_const
  refine hcont.congr fun t ht => ?_
  change ampLp (toAmp c (f t)) = ampLp (toAmp c (f t - f 0)) + ampLp (toAmp c (f 0))
  rw [← ampLp_add (hvalid t (abs_le.mpr ht)) h₀, hsum]

end QG.Scalar.Geometry
