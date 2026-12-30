import QG.Boson.AmpSpace

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- Testing every convergent sequence of valid labels gives an eventual
upper bound uniform on a compact set of labels. -/
theorem flight_compact_labels {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f)
    (E : ℕ → Amp → ℝ)
    (h : ∀ (f : ℕ → Amp) (g : Amp), (∀ n, Amplitude (f n)) → Amplitude g →
      Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) →
      Tendsto (fun n => E n (f n)) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ f ∈ K, E n f ≤ ε := by
  classical
  intro ε hε
  by_contra hUniform
  obtain ⟨b, hb, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hUniform)
  have hViolating (n : ℕ) : ∃ f ∈ K, ¬ E (b n) f ≤ ε := by
    obtain ⟨f, hf⟩ := not_forall.mp (hBad n)
    exact ⟨f, not_imp.mp hf⟩
  choose f hf hFail using hViolating
  obtain ⟨_, ⟨g, hgK, rfl⟩, φ, hφ, hLp⟩ :=
    hK.tendsto_subseq (x := fun n => ampLp (f n))
      (fun n => Set.mem_image_of_mem ampLp (hf n))
  have hg := hValid g hgK
  have hSub : Tendsto (fun n => normAmp (f (φ n) - g)) atTop (𝓝 0) :=
    (ampLp_tendsto (fun n => hValid _ (hf (φ n))) hg).mp hLp
  let σ := b ∘ φ
  have hσ : StrictMono σ := hb.comp hφ
  let F := Function.extend σ (fun n => f (φ n)) (fun _ => g)
  have hOn (n : ℕ) : F (σ n) = f (φ n) := hσ.injective.extend_apply _ _ _
  have hOff (n : ℕ) (hn : ¬ ∃ j, σ j = n) : F n = g :=
    Function.extend_apply' _ _ _ hn
  have hF (n : ℕ) : Amplitude (F n) := by
    by_cases hn : ∃ j, σ j = n
    · obtain ⟨j, rfl⟩ := hn
      rw [hOn]
      exact hValid _ (hf (φ j))
    · rw [hOff n hn]
      exact hg
  have hLimit : Tendsto (fun n => normAmp (F n - g)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hSub δ hδ)
    filter_upwards [eventually_ge_atTop (σ N)] with n hn
    by_cases hr : ∃ j, σ j = n
    · obtain ⟨j, rfl⟩ := hr
      rw [hOn]
      exact hN j (hσ.le_iff_le.mp hn)
    · rw [hOff n hr, sub_self, normAmp_zero, dist_self]
      exact hδ
  have hError : ∀ᶠ n in atTop, E n (F n) < ε :=
    (h F g hF hg hLimit).eventually_lt_const hε
  obtain ⟨n, hn⟩ := (hσ.tendsto_atTop.eventually hError).exists
  change E (σ n) (F (σ n)) < ε at hn
  rw [hOn] at hn
  exact hFail (φ n) hn.le

/-- Adjoining the negative labels preserves compactness in the amplitude
space and validity of every label. -/
theorem flight_compact_signed {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f) :
    IsCompact (ampLp '' (K ∪ Neg.neg '' K)) ∧
      ∀ f ∈ K ∪ Neg.neg '' K, Amplitude f := by
  have hImage : ampLp '' (Neg.neg '' K) = Neg.neg '' (ampLp '' K) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr (fun f hf => ampLp_neg (hValid f hf))
  constructor
  · rw [Set.image_union, hImage]
    exact hK.union (hK.image continuous_neg)
  · intro f hf
    rcases hf with hf | ⟨g, hg, rfl⟩
    · exact hValid f hf
    · exact amplitude_neg (hValid g hg)

end QG.Scalar.Fields
