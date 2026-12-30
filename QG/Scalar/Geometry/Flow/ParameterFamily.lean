import QG.Scalar.Geometry.Flow.AffineBounds
import QG.Scalar.Geometry.Flow.AffineFamily

/-! Uniform regularity of parameter families on a prescribed smaller radius. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

universe u
variable {c : Constants} (F : EinsteinFlow c)

/-- The size bound for a prescribed solve radius is independent of the
parameter space and the initial-data family. -/
theorem family_uniform_small_radius {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {z : P → Amp} {O : Set P} {p : P} {δ : ℝ},
        IsOpen O → p ∈ O → TangentBuffer.SmoothFamily z O → xNorm 6 (z p) ≤ δ → δ ∈ Ioc 0 d →
        ∃ ρ > 0, Metric.closedBall p ρ ⊆ O ∧ ∃ T > F.time / δ, ∃ L : ℕ → ℝ,
          ∀ u ∈ Metric.closedBall p ρ, xNorm 6 (z u) ≤ 2 * δ ∧
            solves r F.gradient.grad (z u) (F.flow (z u)) T ∧
            ∀ t, |t| ≤ T → ∀ m, xNorm m (F.flow (z u) t) ≤ L m := by
  have hgrow : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := min F.size (r / (4 * F.growth))
  have hd : 0 < d := lt_min F.sizes.1 (div_pos hr (mul_pos (by norm_num) hgrow))
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  intro P _ _ _ z O p δ hO hp hz hsize hδ
  have hδpublic : δ ∈ Ioc 0 F.size := ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨by exact mul_pos (by norm_num) hδ.1,
      mul_le_mul_of_nonneg_left hδpublic.2 (by norm_num)⟩
  have hsmall : F.growth * (2 * δ) < r := by
    have hcap : δ ≤ r / (4 * F.growth) := hδ.2.trans (min_le_right ..)
    have hprod := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hgrow)).mp hcap
    linarith
  obtain ⟨ρ, hρ, hsub, T₀, hT₀, L, hL⟩ := F.family_uniform hO hp hz hsize hδpublic
  let T₁ := 4 * F.time / (2 * δ)
  let T := min T₀ T₁
  have hT₁ : F.time / δ < T₁ := by
    have hpT : 0 < F.time / δ := div_pos F.sizes.2.1 hδ.1
    have he : T₁ = 2 * (F.time / δ) := by
      dsimp only [T₁]
      field_simp
      ring
    rw [he]
    linarith
  have hT : F.time / δ < T := lt_min hT₀ hT₁
  refine ⟨ρ, hρ, hsub, T, hT, L, fun u hu => ?_⟩
  have husize := (hL u hu).1
  have huS := hz.1 u (hsub hu)
  have hsol := F.solves_of_growth_bound huS husize hδ₂ hsmall
  have hTle : T ≤ T₁ := min_le_right ..
  refine ⟨husize, ⟨hsol.1, fun t ht => ?_⟩, fun t ht => (hL u hu).2.2 t
    (ht.trans (min_le_left ..))⟩
  exact hsol.2 t (Icc_subset_Icc (neg_le_neg hTle) hTle ht)

end QG.Scalar.Geometry.EinsteinFlow
