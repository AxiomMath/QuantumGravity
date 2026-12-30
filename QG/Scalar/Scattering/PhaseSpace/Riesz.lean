import QG.Canonical.Scattering
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Measure representation of compactly supported integral limits and a closed support test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology CompactlySupported

namespace QG.Scalar.Scattering

theorem riesz_limit {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : ℝ → Measure X)
    (hi : ∀ ε > 0, ∀ f : C_c(X, ℝ), Integrable f (μ ε))
    (hl : ∀ f : C_c(X, ℝ), ∃ a : ℝ,
      Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0) (𝓝 a)) :
    ∃ ν : Measure X, IsLocallyFiniteMeasure ν ∧ ∀ f : C_c(X, ℝ),
      Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0) (𝓝 (∫ x, f x ∂ν)) := by
  classical
  choose L hL using hl
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  let Λ₀ : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr' ?_)
        filter_upwards [hpos] with ε hε
        change (∫ x, f x ∂μ ε) + (∫ x, g x ∂μ ε) = ∫ x, f x + g x ∂μ ε
        exact (integral_add (hi ε hε f) (hi ε hε g)).symm
      map_smul' := fun r f => by
        refine tendsto_nhds_unique (hL (r • f))
          (((hL f).const_mul r).congr' (Eventually.of_forall fun ε => ?_))
        change r * (∫ x, f x ∂μ ε) = ∫ x, r * f x ∂μ ε
        exact (integral_const_mul (μ := μ ε) r f).symm }
  have hmono : Monotone Λ₀ := by
    intro f g hfg
    refine le_of_tendsto_of_tendsto (hL f) (hL g) ?_
    filter_upwards [hpos] with ε hε
    exact integral_mono (hi ε hε f) (hi ε hε g) fun x => hfg x
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := ⟨Λ₀, hmono⟩
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact hL f

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem ae_mem_of_tests_off_closed (ν : Measure X) [IsLocallyFiniteMeasure ν]
    {S : Set X} (hS : IsClosed S)
    (hzero : ∀ f : C_c(X, ℝ), Disjoint (tsupport f) S → ∫ x, f x ∂ν = 0) :
    ∀ᵐ x ∂ν, x ∈ S := by
  rw [ae_iff]
  change ν Sᶜ = 0
  rw [hS.isOpen_compl.measure_eq_iSup_isCompact ν]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKS hK
  obtain ⟨g, hgK, hgcomp, hgsup, hgrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hS.isOpen_compl hKS
  let f : C_c(X, ℝ) := ⟨g, hasCompactSupport_def.mpr hgcomp⟩
  have hd : Disjoint (tsupport f) S :=
    Set.disjoint_left.mpr fun _ hx hxs => hgsup hx hxs
  have hfzero := hzero f hd
  have hKsupport : K ⊆ Function.support f := by
    intro x hx
    change g x ≠ 0
    rw [hgK hx]
    exact one_ne_zero
  have hnonneg : 0 ≤ (f : X → ℝ) := fun x => (hgrange x).1
  have hsupport : ν (Function.support f) = 0 := by
    by_contra hne
    have hpos := (integral_pos_iff_support_of_nonneg hnonneg f.integrable).mpr
      (pos_iff_ne_zero.mpr hne)
    exact hpos.ne' hfzero
  exact measure_mono_null hKsupport hsupport

end QG.Scalar.Scattering
