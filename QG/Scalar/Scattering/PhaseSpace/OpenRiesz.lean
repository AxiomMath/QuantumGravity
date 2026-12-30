import QG.Scalar.Scattering.PhaseSpace.Riesz

noncomputable section
open Filter MeasureTheory
open scoped Topology CompactlySupported

namespace QG.Scalar.Scattering

theorem represent_limits_on_open {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℝ → Measure X) {U S : Set X} (hu : IsOpen U) (hs : IsClosed S)
    (hl : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ ε > 0, Integrable f (μ ε)) ∧ ∃ a : ℝ,
        Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0) (𝓝 a))
    (hz : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Disjoint (tsupport f) S →
        Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0) (𝓝 0)) :
    ∃ ν : Measure X, (∀ᵐ x ∂ν, x ∈ U ∩ S) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
        Integrable f ν ∧ Tendsto (fun ε => ∫ x, f x ∂μ ε) (𝓝[>] 0)
          (𝓝 (∫ x, f x ∂ν)) := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let μU (ε : ℝ) : Measure U := (μ ε).comap Subtype.val
  let extend (g : C_c(U, ℝ)) : X → ℝ := Subtype.val.extend g 0
  have hcont (g : C_c(U, ℝ)) : Continuous (extend g) :=
    HasCompactSupport.continuous_extend_zero hu g.continuous g.hasCompactSupport
  have hcompact (g : C_c(U, ℝ)) : HasCompactSupport (extend g) :=
    g.hasCompactSupport.extend_zero continuous_subtype_val
  have hsupport (g : C_c(U, ℝ)) :
      tsupport (extend g) ⊆ (Subtype.val : U → X) '' tsupport g :=
    g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hinside (g : C_c(U, ℝ)) : tsupport (extend g) ⊆ U :=
    (hsupport g).trans (Subtype.coe_image_subset _ _)
  have hextend (g : C_c(U, ℝ)) : extend g ∘ Subtype.val = (g : U → ℝ) := by
    funext x
    exact Subtype.val_injective.extend_apply g 0 x
  have integral_restrict (f : X → ℝ) (hfU : tsupport f ⊆ U) (ε : ℝ) :
      (∫ x : U, f x ∂μU ε) = ∫ x, f x ∂μ ε := by
    rw [integral_subtype_comap hu.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfU hx'))
  have integral_extend (g : C_c(U, ℝ)) :
      (fun ε => ∫ x, g x ∂μU ε) = fun ε => ∫ x, extend g x ∂μ ε := by
    funext ε
    calc
      (∫ x, g x ∂μU ε) = ∫ x : U, extend g x ∂μU ε := by
        rw [← hextend g]
        rfl
      _ = ∫ x, extend g x ∂μ ε := integral_restrict (extend g) (hinside g) ε
  have hinputs (g : C_c(U, ℝ)) :=
    hl (extend g) (hcont g) (hcompact g) (hinside g)
  have hiU (ε : ℝ) (hε : 0 < ε) (g : C_c(U, ℝ)) : Integrable g (μU ε) := by
    rw [← hextend g]
    exact (integrableOn_iff_comap_subtypeVal hu.measurableSet).mp
      ((hinputs g).1 ε hε).integrableOn
  have hlU (g : C_c(U, ℝ)) : ∃ a : ℝ,
      Tendsto (fun ε => ∫ x, g x ∂μU ε) (𝓝[>] 0) (𝓝 a) := by
    rw [integral_extend g]
    exact (hinputs g).2
  obtain ⟨νU, hνU, hlim⟩ := riesz_limit μU hiU hlU
  let : IsLocallyFiniteMeasure νU := hνU
  have hS : ∀ᵐ x : U ∂νU, (x : X) ∈ S := by
    refine ae_mem_of_tests_off_closed νU (hs.preimage continuous_subtype_val) ?_
    intro g hg
    have hd : Disjoint (tsupport (extend g)) S := by
      refine Set.disjoint_left.mpr fun x hx hxS => ?_
      obtain ⟨y, hy, rfl⟩ := hsupport g hx
      exact Set.disjoint_left.mp hg hy hxS
    have hzero : Tendsto (fun ε => ∫ x, g x ∂μU ε) (𝓝[>] 0) (𝓝 0) := by
      rw [integral_extend g]
      exact hz (extend g) (hcont g) (hcompact g) (hinside g) hd
    exact tendsto_nhds_unique (hlim g) hzero
  let he := MeasurableEmbedding.subtype_coe hu.measurableSet
  refine ⟨νU.map Subtype.val, he.ae_map_iff.mpr ?_, ?_⟩
  · filter_upwards [hS] with x hx
    exact ⟨x.property, hx⟩
  intro f hfc hfk hfU
  have hpre : IsCompact ((Subtype.val : U → X) ⁻¹' tsupport f) := by
    refine Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hfk ?_
    rwa [Subtype.range_coe]
  let g : C_c(U, ℝ) :=
    ⟨⟨f ∘ Subtype.val, hfc.comp continuous_subtype_val⟩,
      HasCompactSupport.of_support_subset_isCompact hpre
        (fun _ hx => subset_tsupport f hx)⟩
  refine ⟨he.integrable_map_iff.mpr g.integrable, ?_⟩
  rw [he.integral_map f]
  exact (hlim g).congr' (Eventually.of_forall (integral_restrict f hfU))

end QG.Scalar.Scattering
