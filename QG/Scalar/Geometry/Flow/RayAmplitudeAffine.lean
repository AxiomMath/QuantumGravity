import QG.Scalar.Geometry.Flow.RayAmplitude
import QG.Scalar.Geometry.Flow.EinsteinVariation

/-! Physical amplitude differentiation for affine Einstein initial data. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

variable {c : Constants}

/-- The first variation converges in the physical amplitude norm when the
initial direction has a square-integrable physical amplitude. -/
theorem amplitude_variation (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∀ {δ : ℝ} {x w : Amp}, δ ∈ Ioc 0 d →
      SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy w → Amplitude (toAmp c w) →
      ∀ t, |t| ≤ F.time / δ →
        L2Limit (𝓝[≠] (0 : ℝ))
          (fun h => toAmp c (variationQuotient h (F.flow (x + h • w) t) (F.flow x t)))
          (toAmp c (F.tangent x w t)) := by
  obtain ⟨d₁, hd₁, hd₁F, hvariation⟩ := F.first_variation
  obtain ⟨d₂, hd₂, _, hfamily⟩ := F.affine_family F.positive
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁F, ?_⟩
  intro δ x w hδ hx hsize hw hwA t ht
  let T := F.time / δ
  let X (h : ℝ) := x + h • w
  let u (h : ℝ) := F.flow (X h)
  let v := F.tangent x w
  have hu₀ : u 0 = F.flow x := by simp only [u, X, zero_smul, add_zero]
  have hδ₁ : δ ∈ Ioc 0 d₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδ₂ : δ ∈ Ioc 0 d₂ := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨hv₀, hvt, T₁, hT₁, hreg⟩ := hvariation hδ₁ hx hsize hw
  obtain ⟨ρ, hρ, T₂, hT₂, _, hsolve, _, _⟩ := hfamily hδ₂ hx hsize hw
  have hu (h : ℝ) (hh : |h| ≤ ρ) : solves F.radius F.gradient.grad (X h) (u h) T := by
    obtain ⟨hi, hs⟩ := hsolve h hh
    exact ⟨hi, fun s hs' => hs s (Icc_subset_Icc (neg_le_neg hT₂.le) hT₂.le hs')⟩
  have hv : F.gradient.Tangent (u 0) v T := by rw [hu₀]; exact hvt
  have hlim : TendstoUniformlyOn (fun h s => coordinates 2 (variationQuotient h (u h s) (u 0 s)))
      (coordinates 2 ∘ v) (𝓝[≠] 0) (Icc (-T) T) := by
    simpa only [u, X, zero_smul, add_zero] using
      ((hreg 2).2.2.mono (Icc_subset_Icc (neg_le_neg hT₁.le) hT₁.le))
  have hinit : L2Limit (𝓝[≠] (0 : ℝ)) (fun h => toAmp c (variationQuotient h (X h) (X 0)))
      (toAmp c w) := by
    have hnz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
    have heq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), toAmp c (variationQuotient h (X h) (X 0)) = toAmp c w := by
      filter_upwards [hnz] with h hh
      simp only [X, zero_smul, add_zero, variationQuotient, add_sub_cancel_left, inv_smul_smul₀ hh]
    refine ⟨hwA, ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [heq] with h he
      exact he.symm ▸ hwA
    · filter_upwards [heq] with h he
      rw [he, sub_self, normAmp_zero]
  rw [← hu₀]
  exact F.gradient.ray_amplitude F.subset hρ hu hv ⟨hw, hwA⟩ hv₀ hinit hlim t ht

end QG.Scalar.Geometry.EinsteinFlow
