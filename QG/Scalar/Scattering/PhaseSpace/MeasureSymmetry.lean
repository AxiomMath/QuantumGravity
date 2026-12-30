import QG.Scalar.Scattering.PhaseSpace.Conservation
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! The regular compact tests determine the entire conserving measure.
In particular the permutation and exchange identities hold on arbitrary
measurable sets, including near the excluded strata. -/

noncomputable section
open Filter MeasureTheory Set
open scoped CompactlySupported Topology ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem locallyFinite_of_tests {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (hi : ∀ g : C_c(X, ℝ), Integrable g μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨f, hf, hk, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) isOpen_univ (subset_univ _)
  let g : C_c(X, ℝ) := ⟨f, hasCompactSupport_def.mpr hk⟩
  have hx : ‖g x‖ = 1 := by rw [show g x = 1 from hf (mem_singleton x), norm_one]
  have h : ∀ᶠ y in 𝓝 x, (1/2 : ℝ) ≤ ‖g y‖ :=
    (g.continuous.norm.continuousAt.eventually (le_mem_nhds (show (1/2 : ℝ) < ‖g x‖ by
      rw [hx]; norm_num)))
  exact ⟨_, h, (hi g).norm.measure_ge_lt_top (by norm_num : (0 : ℝ) < 1/2)⟩

theorem measure_ext_open {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hu : IsOpen U) {μ ν : Measure X}
    (hm : ∀ᵐ x ∂μ, x ∈ U) (hn : ∀ᵐ x ∂ν, x ∈ U)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Integrable f μ ∧ Integrable f ν ∧ (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let e := MeasurableEmbedding.subtype_coe hu.measurableSet
  have hμ : (μ.comap (Subtype.val : U → X)).map Subtype.val = μ := by
    rw [e.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hm]
  have hν : (ν.comap (Subtype.val : U → X)).map Subtype.val = ν := by
    rw [e.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hn]
  have he (g : C_c(U, ℝ)) :
      Integrable g (μ.comap Subtype.val) ∧ Integrable g (ν.comap Subtype.val) ∧
      (∫ x, g x ∂μ.comap Subtype.val) = ∫ x, g x ∂ν.comap Subtype.val := by
    let f : X → ℝ := Subtype.val.extend g 0
    have hfg : (g : U → ℝ) = f ∘ Subtype.val :=
      funext fun x => (Subtype.val_injective.extend_apply g 0 x).symm
    have hh := h f (HasCompactSupport.continuous_extend_zero hu g.continuous g.hasCompactSupport)
      (g.hasCompactSupport.extend_zero continuous_subtype_val)
      ((g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _))
    rw [← hμ, ← hν, e.integrable_map_iff, e.integrable_map_iff, e.integral_map, e.integral_map] at hh
    rw [hfg]
    exact hh
  have := locallyFinite_of_tests (μ.comap (Subtype.val : U → X)) (fun g => (he g).1)
  have := locallyFinite_of_tests (ν.comap (Subtype.val : U → X)) (fun g => (he g).2.1)
  have heq : μ.comap (Subtype.val : U → X) = ν.comap Subtype.val :=
    Measure.ext_of_integral_eq_on_compactlySupported fun g => (he g).2.2
  rw [← hμ, heq, hν]

variable {r s : ℕ} {μ ν : Measure (Shell r × Shell s)}

theorem conservation_unique (hμ : Conservation μ) (hν : Conservation ν) : μ = ν := by
  refine measure_ext_open (U := {z : Shell r × Shell s | massShell z.1 ∧ massShell z.2})
    ((isOpen_massShell.preimage continuous_fst).inter (isOpen_massShell.preimage continuous_snd))
    (hμ.1.mono fun _ h => ⟨h.1, h.2.1⟩) (hν.1.mono fun _ h => ⟨h.1, h.2.1⟩) ?_
  intro f hc hs ht
  obtain ⟨hi, hl⟩ := hμ.2 f hc hs (fun z hz => ht hz)
  obtain ⟨hi', hl'⟩ := hν.2 f hc hs (fun z hz => ht hz)
  exact ⟨hi, hi', tendsto_nhds_unique hl hl'⟩

private theorem conservation_preserving {a b : ℕ} {ρ : Measure (Shell a × Shell b)}
    (hμ : Conservation μ) (hρ : Conservation ρ)
    (e : (Shell a × Shell b) ≃ₜ (Shell r × Shell s))
    (hm : ∀ z, (massShell (e z).1 ∧ massShell (e z).2) ↔ massShell z.1 ∧ massShell z.2)
    (h : ∀ f : Shell r × Shell s → ℝ, Continuous f → HasCompactSupport f →
      (∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) →
      (∫ z, f (e z) ∂ρ) = ∫ z, f z ∂μ) :
    MeasurePreserving e ρ μ := by
  refine ⟨e.measurable, measure_ext_open (U := {z : Shell r × Shell s | massShell z.1 ∧ massShell z.2})
    ((isOpen_massShell.preimage continuous_fst).inter (isOpen_massShell.preimage continuous_snd))
    (e.measurableEmbedding.ae_map_iff.mpr ?_) (hμ.1.mono fun _ hz => ⟨hz.1, hz.2.1⟩) ?_⟩
  · exact hρ.1.mono fun z hz => (hm z).mpr ⟨hz.1, hz.2.1⟩
  intro f hc hs ht
  rw [e.measurableEmbedding.integrable_map_iff, e.measurableEmbedding.integral_map]
  refine ⟨?_, (hμ.2 f hc hs (fun z hz => ht hz)).1, h f hc hs (fun z hz => ht hz)⟩
  exact (hρ.2 _ (hc.comp e.continuous) (hs.comp_homeomorph e) fun z hz =>
    (hm z).mp (ht (tsupport_comp_subset_preimage f e.continuous hz))).1

theorem conservation_permute_preserving (hμ : Conservation μ)
    (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
    MeasurePreserving (fun z : Shell r × Shell s => (z.1 ∘ σ, z.2 ∘ τ)) μ μ := by
  let e := (shellPermHomeomorph σ).prodCongr (shellPermHomeomorph τ)
  have he : ⇑e = fun z => (z.1 ∘ σ, z.2 ∘ τ) := by
    funext z
    exact Prod.ext (shellPermHomeomorph_apply σ z.1) (shellPermHomeomorph_apply τ z.2)
  rw [← he]
  apply conservation_preserving hμ hμ e
  · intro z
    simp only [he, massShell_perm]
  · rw [he]
    exact conservation_permute hμ σ τ

theorem conservation_swap_preserving {ν : Measure (Shell s × Shell r)}
    (hμ : Conservation μ) (hν : Conservation ν) :
    MeasurePreserving Prod.swap ν μ :=
  conservation_preserving hμ hν (Homeomorph.prodComm _ _) (fun _ => and_comm)
    (conservation_swap hμ hν)

end QG.Scalar.Scattering
