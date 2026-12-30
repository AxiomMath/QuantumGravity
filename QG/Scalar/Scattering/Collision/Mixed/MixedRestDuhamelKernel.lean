import QG.Scalar.Scattering.Collision.Angular.MixedDeflectionVariable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrating the weighted crossing kernel through the full middle group. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

/-- The two ordered Duhamel times for unit evolution time. -/
def mixedDuhamelTimes : Set (ℝ × ℝ) :=
  {s | 0 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ 1}

theorem measurableSet_mixedDuhamelTimes : MeasurableSet mixedDuhamelTimes :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- Lebesgue measure on the unit Duhamel triangle. -/
def mixedDuhamelMeasure : Measure (ℝ × ℝ) := volume.restrict mixedDuhamelTimes

instance : IsFiniteMeasure mixedDuhamelMeasure := by
  let S := (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
  have hsub : mixedDuhamelTimes ⊆ S := fun s hs =>
    ⟨⟨hs.1, hs.2.1.trans hs.2.2⟩, ⟨hs.1.trans hs.2.1, hs.2.2⟩⟩
  refine ⟨?_⟩
  rw [mixedDuhamelMeasure, Measure.restrict_apply_univ]
  exact (measure_mono hsub).trans_lt
    ((isCompact_Icc.prod isCompact_Icc : IsCompact S).measure_lt_top)

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The negative two-crossing contribution. Each time-dressed column is
tested through the supplied middle evolution on the entire common fibre. -/
def mixedRestDuhamelKernel (K : ℝ × ℝ → H →L[ℂ] H)
    (f : ℝ × ℝ → Lp H 2 μ) (g : ℝ × ℝ → Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    Lp ℂ 2 (μ.prod ν) :=
  -(∫ s, crossingKernelLp (K s) (f s) (g s) hω hM hωB ∂mixedDuhamelMeasure)

/-- Strong convergence of the full middle evolution and L² convergence of
the dressed columns suffice for measured L² convergence of the correction.
The time-uniform bounds are needed only on the Duhamel triangle. -/
theorem tendsto_mixedRestDuhamelKernel {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : ι → ℝ × ℝ → H →L[ℂ] H} {K₀ : ℝ × ℝ → H →L[ℂ] H}
    {f : ι → ℝ × ℝ → Lp H 2 μ} {f₀ : ℝ × ℝ → Lp H 2 μ}
    {g : ι → ℝ × ℝ → Lp H 2 ν} {g₀ : ℝ × ℝ → Lp H 2 ν}
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M C B D : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M)
    (hmeas : ∀ᶠ j in l, AEStronglyMeasurable
      (fun s => crossingKernelLp (K j s) (f j s) (g j s) hω hM hωB) mixedDuhamelMeasure)
    (hbound : ∀ᶠ j in l, ∀ s ∈ mixedDuhamelTimes, ‖K j s‖ ≤ C ∧ ‖f j s‖ ≤ B ∧ ‖g j s‖ ≤ D)
    (hK₀B : ∀ᵐ s ∂mixedDuhamelMeasure, ‖K₀ s‖ ≤ C)
    (hK : ∀ᵐ s ∂mixedDuhamelMeasure, ∀ v, Tendsto (fun j => K j s v) l (𝓝 (K₀ s v)))
    (hf : ∀ᵐ s ∂mixedDuhamelMeasure, Tendsto (fun j => f j s) l (𝓝 (f₀ s)))
    (hg : ∀ᵐ s ∂mixedDuhamelMeasure, Tendsto (fun j => g j s) l (𝓝 (g₀ s))) :
    Tendsto (fun j => mixedRestDuhamelKernel (K j) (f j) (g j) hω hM hωB) l
      (𝓝 (mixedRestDuhamelKernel K₀ f₀ g₀ hω hM hωB)) := by
  let Φ (j : ι) (s : ℝ × ℝ) := crossingKernelLp (K j s) (f j s) (g j s) hω hM hωB
  let Φ₀ (s : ℝ × ℝ) := crossingKernelLp (K₀ s) (f₀ s) (g₀ s) hω hM hωB
  have htime : ∀ᵐ s ∂mixedDuhamelMeasure, s ∈ mixedDuhamelTimes :=
    ae_restrict_mem measurableSet_mixedDuhamelTimes
  have hlim : Tendsto (fun j => ∫ s, Φ j s ∂mixedDuhamelMeasure) l
      (𝓝 (∫ s, Φ₀ s ∂mixedDuhamelMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M*C*B*D)
    · exact hmeas
    · filter_upwards [hbound] with j hj
      filter_upwards [htime] with s hs
      have h := hj s hs
      have hh := norm_crossingKernelLp_le (K j s) (f j s) (g j s) hω hM hωB
      have hD : 0 ≤ D := (norm_nonneg _).trans h.2.2
      exact hh.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h.1 hM) h.2.1
        (norm_nonneg _) (mul_nonneg hM hC)) h.2.2 (norm_nonneg _)
        (mul_nonneg (mul_nonneg hM hC) hB))
    · exact integrable_const _
    · filter_upwards [hK₀B, hK, hf, hg, htime] with s h₀ h₁ h₂ h₃ hs
      exact tendsto_crossingKernelLp_of_strong_of_cols
        (hbound.mono fun _ h => (h s hs).1) h₀ h₁ h₂ h₃ hω hM hωB
  exact hlim.neg

end QG.Scalar.Scattering
