import QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel
import QG.Scalar.Scattering.Collision.Generators.StrongInteractionLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Signed Duhamel integrals on a chain of occupied number weights. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private exponential_intertwining_duhamel continuous_exp_time
  from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

variable {H : Hilbert}

/-- The signed finite-cut secant extends to a weighted representation by inserting
one decoder at each link. The generators in this identity include the factor i. -/
theorem weighted_signed_duhamel_cut {d₀ d₁ d₂ d₃ : Op H}
    (hd₃ : Function.Injective d₃) (X Y : Op H) (t : ℝ) (u : H.E)
    (L R : ℝ → Op H) (B : Op H) (a b : H.E)
    (hL : ∀ s v, d₃ (L s v) = exp (s • X) (d₂ v))
    (hR : ∀ s v, d₁ (R s v) = exp (s • Y) (d₀ v))
    (hB : ∀ v, d₂ (B v) = (Y-X) (d₁ v))
    (ha : d₃ a = exp (t • X) (d₀ u)) (hb : d₃ b = exp (t • Y) (d₀ u))
    (hI : IntervalIntegrable (fun s => L (t-s) (B (R s u))) volume 0 t) :
    b-a = ∫ s in 0..t, L (t-s) (B (R s u)) := by
  apply hd₃
  rw [map_sub, hb, ha, ← d₃.intervalIntegral_comp_comm hI]
  have he := exponential_intertwining_duhamel X Y (1 : Op H) t
  simp only [one_mul, mul_one] at he
  have hIc : IntervalIntegrable (fun s : ℝ => exp ((t-s) • X) * (Y-X) * exp (s • Y)) volume 0 t := by
    exact ((((continuous_exp_time X).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_time Y)).intervalIntegrable 0 t
  have he' := congrArg (fun A : Op H => A (d₀ u)) he
  change _ = ∫ s in 0..t, d₃ (L (t-s) (B (R s u)))
  have hEval (s : ℝ) : d₃ (L (t-s) (B (R s u))) =
      (exp ((t-s) • X) * (Y-X) * exp (s • Y)) (d₀ u) := by
    rw [hL, hB, hR]
    rfl
  simp_rw [hEval]
  let ed : Op H →L[ℂ] H.E := ContinuousLinearMap.apply ℂ H.E (d₀ u)
  change _ = ∫ s in 0..t, ed (exp ((t-s) • X) * (Y-X) * exp (s • Y))
  rw [ed.intervalIntegral_comp_comm hIc]
  exact he'

private theorem signedDuHamel_reverse_mem {s t : ℝ} (h : s ∈ uIcc 0 t) :
    t-s ∈ uIcc 0 t := by
  rcases le_total (0 : ℝ) t with ht | ht
  · rw [uIcc_of_le ht] at h ⊢
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [uIcc_of_ge ht] at h ⊢
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- A varying signed Duhamel integrand converges strongly when each of its
three links does, with a uniform bound on the three weight transfers. -/
theorem tendsto_weighted_signed_duhamel {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated]
    (t : ℝ) (u : H.E) (L R : ι → ℝ → Op H) (B : ι → Op H)
    (L₀ R₀ : ℝ → Op H) (B₀ : Op H)
    {Cₗ Cᵣ Cᵦ : ℝ} (hCₗ : 0 ≤ Cₗ) (hCᵦ : 0 ≤ Cᵦ)
    (hL : ∀ i, ∀ s ∈ uIcc 0 t, ‖L i s‖ ≤ Cₗ) (hR : ∀ i, ∀ s ∈ uIcc 0 t, ‖R i s‖ ≤ Cᵣ)
    (hB : ∀ i, ‖B i‖ ≤ Cᵦ)
    (hLt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun i => L i s v) f (𝓝 (L₀ s v)))
    (hRt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun i => R i s v) f (𝓝 (R₀ s v)))
    (hBt : ∀ v, Tendsto (fun i => B i v) f (𝓝 (B₀ v)))
    (hM : ∀ i, AEStronglyMeasurable (fun s => L i (t-s) (B i (R i s u)))
      (volume.restrict (uIoc 0 t))) :
    Tendsto (fun i => ∫ s in 0..t, L i (t-s) (B i (R i s u))) f
      (𝓝 (∫ s in 0..t, L₀ (t-s) (B₀ (R₀ s u)))) := by
  let C := Cₗ * (Cᵦ * (Cᵣ * ‖u‖))
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (fun _ => C)
  · exact Eventually.of_forall hM
  · exact Eventually.of_forall fun i => ae_of_all _ fun s hs =>
      ((L i (t-s)).le_of_opNorm_le (hL i (t-s) (signedDuHamel_reverse_mem (uIoc_subset_uIcc hs))) _).trans
        (mul_le_mul_of_nonneg_left (((B i).le_of_opNorm_le (hB i) _).trans
          (mul_le_mul_of_nonneg_left ((R i s).le_of_opNorm_le (hR i s (uIoc_subset_uIcc hs)) u) hCᵦ)) hCₗ)
  · exact continuous_const.intervalIntegrable 0 t
  · refine ae_of_all _ fun s hs => ?_
    have hs' := uIoc_subset_uIcc hs
    have hrs := signedDuHamel_reverse_mem hs'
    exact tendsto_apply_of_uniform_bound (fun i => hL i (t-s) hrs)
      (tendsto_apply_of_uniform_bound hB (hRt s hs' u) (hBt (R₀ s u))) (hLt (t-s) hrs (B₀ (R₀ s u)))

/-- The original signed Duhamel integral survives removal of the finite count
cut when the represented groups and generator difference converge between
the indicated strict weights. The right and left sides keep the same signed
time variable for negative as well as positive elapsed times. -/
theorem weighted_signed_duhamel_limit (t : ℝ) (u : H.E)
    (L R : ℕ → ℝ → Op H) (B : ℕ → Op H) (L₀ R₀ : ℝ → Op H) (B₀ : Op H)
    (a b : ℕ → H.E) (a₀ b₀ : H.E)
    {Cₗ Cᵣ Cᵦ : ℝ} (hCₗ : 0 ≤ Cₗ) (hCᵦ : 0 ≤ Cᵦ)
    (hL : ∀ n, ∀ s ∈ uIcc 0 t, ‖L n s‖ ≤ Cₗ) (hR : ∀ n, ∀ s ∈ uIcc 0 t, ‖R n s‖ ≤ Cᵣ)
    (hB : ∀ n, ‖B n‖ ≤ Cᵦ)
    (hLt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun n => L n s v) atTop (𝓝 (L₀ s v)))
    (hRt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun n => R n s v) atTop (𝓝 (R₀ s v)))
    (hBt : ∀ v, Tendsto (fun n => B n v) atTop (𝓝 (B₀ v)))
    (hM : ∀ n, AEStronglyMeasurable (fun s => L n (t-s) (B n (R n s u)))
      (volume.restrict (uIoc 0 t)))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hEq : ∀ n, b n-a n = ∫ s in 0..t, L n (t-s) (B n (R n s u))) :
    b₀-a₀ = ∫ s in 0..t, L₀ (t-s) (B₀ (R₀ s u)) := by
  apply tendsto_nhds_unique (hb.sub ha)
  simpa only [hEq] using tendsto_weighted_signed_duhamel t u L R B L₀ R₀ B₀
    hCₗ hCᵦ hL hR hB hLt hRt hBt hM

/-- Differentiation of the realized signed group follows by applying the signed
secant identity to the actual weighted generator difference. The intermediate
group links use strong, rather than operator-norm, continuity. -/
theorem hasDerivAt_of_weighted_signed_duhamel_slope
    (x t : ℝ) (u : H.E) (F : ℝ → H.E)
    (L R : ℝ → ℝ → Op H) (B : ℝ → Op H) (L₀ R₀ : ℝ → Op H) (B₀ : Op H)
    {Cₗ Cᵣ Cᵦ : ℝ} (hCₗ : 0 ≤ Cₗ) (hCᵦ : 0 ≤ Cᵦ)
    (hL : ∀ y, ∀ s ∈ uIcc 0 t, ‖L y s‖ ≤ Cₗ) (hR : ∀ y, ∀ s ∈ uIcc 0 t, ‖R y s‖ ≤ Cᵣ)
    (hB : ∀ y, ‖B y‖ ≤ Cᵦ)
    (hLt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun y => L y s v) (𝓝[≠] x) (𝓝 (L₀ s v)))
    (hRt : ∀ s ∈ uIcc 0 t, ∀ v, Tendsto (fun y => R y s v) (𝓝[≠] x) (𝓝 (R₀ s v)))
    (hBt : ∀ v, Tendsto (fun y => B y v) (𝓝[≠] x) (𝓝 (B₀ v)))
    (hM : ∀ y, AEStronglyMeasurable (fun s => L y (t-s) (B y (R y s u)))
      (volume.restrict (uIoc 0 t)))
    (hSecant : ∀ᶠ y in 𝓝[≠] x, slope F x y = ∫ s in 0..t, L y (t-s) (B y (R y s u))) :
    HasDerivAt F (∫ s in 0..t, L₀ (t-s) (B₀ (R₀ s u))) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact (tendsto_weighted_signed_duhamel t u L R B L₀ R₀ B₀
    hCₗ hCᵦ hL hR hB hLt hRt hBt hM).congr' (hSecant.mono fun _ hy => hy.symm)

end QG.Scalar.Scattering
