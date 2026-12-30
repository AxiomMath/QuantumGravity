import QG.Scalar.Geometry.Dirichlet.VariationForcing
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A uniform limit of directional quotients is a continuous directional derivative. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

theorem continuous_directional_quotient {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S D : Set P} {I : Set ℝ} {y : P → ℝ → Amp} {v : P × ℝ → Amp} {ε : ℝ} {w : P}
    (hε : 0 < ε) (hshift : ∀ p ∈ S, ∀ h : ℝ, |h| ≤ ε → p + h • w ∈ D)
    (hX : ∀ q ∈ D ×ˢ I, SmoothEnergy (y q.1 q.2))
    (hcont : ∀ m, ContinuousOn (fun q : P × ℝ => coordinates m (y q.1 q.2)) (D ×ˢ I))
    (hlim : ∀ m, TendstoUniformlyOn
      (fun h (q : P × ℝ) => coordinates m (variationQuotient h (y (q.1 + h • w) q.2) (y q.1 q.2)))
      (coordinates m ∘ v) (𝓝[≠] 0) (S ×ˢ I)) :
    ∀ m, ContinuousOn (coordinates m ∘ v) (S ×ˢ I) ∧
      ∀ q ∈ S ×ˢ I, HasDerivAt (fun h : ℝ => coordinates m (y (q.1 + h • w) q.2)) (coordinates m (v q)) 0 := by
  have hS : S ⊆ D := fun p hp => by
    simpa only [zero_smul, add_zero] using hshift p hp 0 (abs_zero.le.trans hε.le)
  intro m
  constructor
  · apply (hlim m).continuousOn
    apply Eventually.frequently
    have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) ε :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [hsmall] with h hh
    have hh' : |h| < ε := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
    let k (q : P × ℝ) := (q.1 + h • w, q.2)
    have hk : Continuous k := (continuous_fst.add continuous_const).prodMk continuous_snd
    have hmaps : MapsTo k (S ×ˢ I) (D ×ˢ I) := fun q hq => ⟨hshift q.1 hq.1 h hh'.le, hq.2⟩
    have shifted := (hcont m).comp hk.continuousOn hmaps
    have base := (hcont m).mono (fun q hq => ⟨hS hq.1, hq.2⟩ : S ×ˢ I ⊆ D ×ˢ I)
    change ContinuousOn (fun q : P × ℝ =>
      coordinates m (variationQuotient h (y (k q).1 (k q).2) (y q.1 q.2))) (S ×ˢ I)
    apply ((continuousOn_const (c := h⁻¹)).smul (shifted.sub base)).congr
    intro q hq
    have hXh := hX (k q) (hmaps hq) m
    have hX₀ := hX q ⟨hS hq.1, hq.2⟩ m
    change coordinates m (variationQuotient h (y (k q).1 (k q).2) (y q.1 q.2)) = _
    rw [variationQuotient, coordinates_smul _ (x_sub hXh hX₀), coordinates_sub hXh hX₀]
    rfl
  · intro q hq
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply ((hlim m).tendsto_at hq).congr'
    have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) ε :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [hsmall] with h hh
    have hh' : |h| < ε := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh
    have hXh := hX (q.1 + h • w, q.2) ⟨hshift q.1 hq.1 h hh'.le, hq.2⟩ m
    have hX₀ := hX q ⟨hS hq.1, hq.2⟩ m
    rw [zero_add, variationQuotient, coordinates_smul _ (x_sub hXh hX₀), coordinates_sub hXh hX₀]
    simp only [zero_smul, add_zero]

end QG.Scalar.Geometry.Dirichlet
