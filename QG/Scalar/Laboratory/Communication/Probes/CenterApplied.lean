import QG.Scalar.Laboratory.Communication.Probes.CenterLimits
import QG.ScalarModel.ResolvedStress

/-! Smoothness of the applied centre limit and passage of the eight-profile identity. -/

open Filter
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)

set_option autoImplicit false

/-- The positive fixed width turns the scaled bounds on all finite-cut
derivatives into uniform bounds for the smooth centre limit theorem. -/
theorem center_applied {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → Space3 → E) (G : Space3 → E)
    (hf : ∀ n, ContDiff ℝ ∞ (F n))
    (h : ∀ r, Tendsto (fun n => F n r) atTop (𝓝 (G r)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (b : ∀ m : ℕ, ∃ K : ℝ, ∀ (n : ℕ) r,
      (ρ + (n + 1 : ℝ)⁻¹) ^ m * ‖iteratedFDeriv ℝ m (F n) r‖ ≤ K) :
    ContDiff ℝ ∞ G ∧ ∀ m : ℕ, ∀ r,
      Tendsto (fun n => iteratedFDeriv ℝ m (F n) r) atTop
        (𝓝 (iteratedFDeriv ℝ m G r)) := by
  apply center_limits F G hf h
  intro m
  obtain ⟨K, hK⟩ := b m
  refine ⟨K / ρ ^ m, fun n r => (le_div_iff₀ (pow_pos hρ m)).2 ?_⟩
  have hscale : ρ ≤ ρ + (n + 1 : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hscale m) (norm_nonneg _)).trans
    (hK n r)

/-- The scaled directional derivative identity of the finite cuts passes to
the applied limit when the first derivatives and the eight profiles converge. -/
theorem center_transition {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → Space3 → E) (G : Space3 → E) (r e : Space3) (ρ : ℝ)
    (hderiv : Tendsto (fun n => iteratedFDeriv ℝ 1 (F n) r) atTop
      (𝓝 (iteratedFDeriv ℝ 1 G r)))
    (a : Fin 8 → ℝ) (U : Fin 8 → ℕ → E) (V : Fin 8 → E)
    (hU : ∀ k, Tendsto (U k) atTop (𝓝 (V k)))
    (hcut : ∀ n : ℕ, (ρ + (n + 1 : ℝ)⁻¹) • fderiv ℝ (F n) r e = ∑ k, a k • U k n) :
    ρ • fderiv ℝ G r e = ∑ k, a k • V k := by
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Space3) E (fun _ => e)
  have hdir : Tendsto (fun n => fderiv ℝ (F n) r e) atTop (𝓝 (fderiv ℝ G r e)) := by
    simpa only [Function.comp_def, eval, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_one_apply] using eval.continuous.continuousAt.tendsto.comp hderiv
  have hinv : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hscale : Tendsto (fun n : ℕ => ρ + (n + 1 : ℝ)⁻¹) atTop (𝓝 ρ) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hsum : Tendsto (fun n => ∑ k, a k • U k n) atTop (𝓝 (∑ k, a k • V k)) :=
    tendsto_finsetSum Finset.univ fun k _ => (hU k).const_smul (a k)
  have hleft : Tendsto (fun n => ∑ k, a k • U k n) atTop (𝓝 (ρ • fderiv ℝ G r e)) := by
    simpa only [hcut] using hscale.smul hdir
  exact tendsto_nhds_unique hleft hsum

end QG.Scalar.Measurements.Laboratory
