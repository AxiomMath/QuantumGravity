import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitModularOperator

/-! Polar data for the actual installed ordinary scalar interior Tomita graph. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private abbrev Phys (B : FlatInverse e H I) (t : ℝ) := areaMonopolePhysicalLogitComplexSpan B t

/-- Transport of the ordinary scalar modular conjugation to the closed
installed physical scalar interior span. -/
def areaMonopolePhysicalLogitModularConj (B : FlatInverse e H I) (t : ℝ) :
    Phys B t ≃ₛₗᵢ[starRingEnd ℂ] Phys B t :=
  (areaMonopoleLogitPhysicalEquiv B t).symm.trans
    ((areaMonopoleLogitModularConj c).trans (areaMonopoleLogitPhysicalEquiv B t))

theorem areaMonopolePhysicalLogitModularConj_ae (B : FlatInverse e H I) (t : ℝ) (u : Phys B t) :
    (areaMonopoleLogitPhysicalEquiv B t).symm (areaMonopolePhysicalLogitModularConj B t u)
      =ᵐ[volume] areaMonopoleLogitModularConjFun ((areaMonopoleLogitPhysicalEquiv B t).symm u) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  change U.symm (U (areaMonopoleLogitModularConj c (U.symm u))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact areaMonopoleLogitModularConj_ae c _

theorem areaMonopolePhysicalLogitModularConj_involutive (B : FlatInverse e H I) (t : ℝ) :
    Function.Involutive (areaMonopolePhysicalLogitModularConj B t) := by
  intro u
  let U := areaMonopoleLogitPhysicalEquiv B t
  let J := areaMonopoleLogitModularConj c
  change U (J (U.symm (U (J (U.symm u))))) = u
  rw [LinearIsometryEquiv.symm_apply_apply, areaMonopoleLogitModularConj_involutive c,
    LinearIsometryEquiv.apply_symm_apply]

/-- The maximal real multiplication graph transported through the physical
scalar interior Gram isometry. -/
def areaMonopolePhysicalLogitMulGraph (B : FlatInverse e H I) (t : ℝ) (m : ℝ → ℝ) :
    Set (Phys B t × Phys B t) :=
  areaMonopoleLogitPhysicalPairEquiv B t '' areaMonopoleLogitMulGraph c m

theorem areaMonopolePhysicalLogitMulGraph_mem_iff (B : FlatInverse e H I) (t : ℝ) (m : ℝ → ℝ)
    (u v : Phys B t) :
    (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t m ↔
      (areaMonopoleLogitPhysicalEquiv B t).symm v =ᵐ[volume]
        areaMonopoleLogitMul m ((areaMonopoleLogitPhysicalEquiv B t).symm u) := by
  rw [areaMonopolePhysicalLogitMulGraph]
  let P := areaMonopoleLogitPhysicalPairEquiv B t
  change (u, v) ∈ P '' areaMonopoleLogitMulGraph c m ↔
    P.symm (u, v) ∈ areaMonopoleLogitMulGraph c m
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← he, Homeomorph.symm_apply_apply]
    exact hz
  · intro hz
    exact ⟨P.symm (u, v), hz, P.apply_symm_apply _⟩

/-- The exact maximal operator domain under the physical scalar unitary. -/
theorem areaMonopolePhysicalLogitMulGraph_domain (B : FlatInverse e H I) (t : ℝ) (m : ℝ → ℝ)
    (u : Phys B t) :
    (∃ v, (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t m) ↔
      MemLp (areaMonopoleLogitMul m ((areaMonopoleLogitPhysicalEquiv B t).symm u))
        2 (areaMonopoleLogitMeasure c) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  rw [← areaMonopoleLogitMulGraph_domain c m (U.symm u)]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨U.symm v, (areaMonopolePhysicalLogitMulGraph_mem_iff B t m _ _).1 hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨U v, (areaMonopolePhysicalLogitMulGraph_mem_iff B t m _ _).2 ?_⟩
    change U.symm (U v) =ᵐ[volume] areaMonopoleLogitMul m (U.symm u)
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hv

theorem areaMonopolePhysicalLogitMulGraph_isClosed (B : FlatInverse e H I) (t : ℝ)
    {m : ℝ → ℝ} (hm : Continuous m) :
    IsClosed (areaMonopolePhysicalLogitMulGraph B t m) :=
  (areaMonopoleLogitPhysicalPairEquiv B t).isClosed_image.2 (areaMonopoleLogitMulGraph_isClosed c hm)

theorem areaMonopolePhysicalLogitMulGraph_nonneg (B : FlatInverse e H I) (t : ℝ)
    {m : ℝ → ℝ} (hm : ∀ p, 0 ≤ m p) {u v : Phys B t}
    (h : (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t m) : 0 ≤ (⟪u, v⟫_ℂ).re := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  have h' := areaMonopoleLogitMulGraph_nonneg c hm
    (u := U.symm u) (v := U.symm v) ((areaMonopolePhysicalLogitMulGraph_mem_iff B t m _ _).1 h)
  rw [U.symm.inner_map_map] at h'
  exact h'

private theorem physical_mul_mem (B : FlatInverse e H I) (t : ℝ) (m : ℝ → ℝ) (u v : Phys B t) :
    (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t m ↔
      ((areaMonopoleLogitPhysicalEquiv B t).symm u, (areaMonopoleLogitPhysicalEquiv B t).symm v)
        ∈ areaMonopoleLogitMulGraph c m :=
  areaMonopolePhysicalLogitMulGraph_mem_iff B t m u v

/-- The maximal physical multiplier has dense domain. -/
theorem areaMonopolePhysicalLogitMulGraph_dense_domain (B : FlatInverse e H I) (t : ℝ)
    {m : ℝ → ℝ} (hm : Continuous m) :
    Dense {u : Phys B t | ∃ v, (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t m} := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  apply (U.surjective.denseRange.dense_image U.continuous
    (areaMonopoleLogitMulGraph_dense_domain c hm)).mono
  rintro _ ⟨u, ⟨v, hv⟩, rfl⟩
  refine ⟨U v, (physical_mul_mem B t m (U u) (U v)).2 ?_⟩
  simpa only [U, LinearIsometryEquiv.symm_apply_apply] using hv

set_option maxHeartbeats 800000 in
/-- The maximal physical multiplier has exactly the graph of its adjoint. -/
theorem areaMonopolePhysicalLogitMulGraph_adjoint_iff (B : FlatInverse e H I) (t : ℝ)
    {m : ℝ → ℝ} (hm : Continuous m) (u z : Phys B t) :
    (∀ y b : Phys B t, (y, b) ∈ areaMonopolePhysicalLogitMulGraph B t m →
        ⟪b, u⟫_ℂ = ⟪y, z⟫_ℂ) ↔
      (u, z) ∈ areaMonopolePhysicalLogitMulGraph B t m := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  rw [physical_mul_mem B t m u z, ← areaMonopoleLogitMulGraph_adjoint_iff c hm]
  constructor
  · intro h y b hyb
    have hb := (physical_mul_mem B t m (U y) (U b)).2
      (by simpa only [U, LinearIsometryEquiv.symm_apply_apply] using hyb)
    have h' := h (U y) (U b) hb
    rw [← U.inner_map_map b (U.symm u), U.apply_symm_apply,
      ← U.inner_map_map y (U.symm z), U.apply_symm_apply]
    exact h'
  · intro h y b hyb
    have h' := h (U.symm y) (U.symm b) ((physical_mul_mem B t m y b).1 hyb)
    rw [U.symm.inner_map_map, U.symm.inner_map_map] at h'
    exact h'

set_option maxHeartbeats 800000 in
/-- The full physical modular power has precisely the composition domain of
the positive half-power on the installed scalar span. -/
theorem areaMonopolePhysicalLogitDelta_graph_square (B : FlatInverse e H I) (t : ℝ)
    (u z : Phys B t) :
    (u, z) ∈ areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitDelta ↔
      ∃ v, (u, v) ∈ areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitHalf ∧
        (v, z) ∈ areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitHalf := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  rw [physical_mul_mem B t _ u z, areaMonopoleLogitDelta_graph_square]
  constructor
  · rintro ⟨v, huv, hvz⟩
    refine ⟨U v, (physical_mul_mem B t _ u (U v)).2 ?_,
      (physical_mul_mem B t _ (U v) z).2 ?_⟩
    · simpa only [U, LinearIsometryEquiv.symm_apply_apply] using huv
    · simpa only [U, LinearIsometryEquiv.symm_apply_apply] using hvz
  · rintro ⟨v, huv, hvz⟩
    exact ⟨U.symm v, (physical_mul_mem B t _ u v).1 huv, (physical_mul_mem B t _ v z).1 hvz⟩

private theorem physical_tomita_mem (B : FlatInverse e H I) (t : ℝ) (u v : Phys B t) :
    (u, v) ∈ areaMonopolePhysicalLogitTomitaGraph B t ↔
      ((areaMonopoleLogitPhysicalEquiv B t).symm u, (areaMonopoleLogitPhysicalEquiv B t).symm v)
        ∈ range (areaMonopoleLogitTomitaPair c) :=
  (areaMonopolePhysicalLogitTomitaGraph_mem_iff B t u v).trans
    (areaMonopoleLogitTomitaPair_mem_range_iff c _ _).symm

/-- Polar factorization of the ordinary installed physical scalar Tomita graph.
The first graph is the maximal positive half-power with multiplier `exp (-π p)`. -/
theorem areaMonopolePhysicalLogitTomita_polar_graph (B : FlatInverse e H I) (t : ℝ) (u v : Phys B t) :
    (u, v) ∈ areaMonopolePhysicalLogitTomitaGraph B t ↔
      ∃ z, (u, z) ∈ areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitHalf ∧
        v = areaMonopolePhysicalLogitModularConj B t z := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let J := areaMonopoleLogitModularConj c
  rw [physical_tomita_mem, areaMonopoleLogitTomita_polar_graph]
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨U z, (areaMonopolePhysicalLogitMulGraph_mem_iff B t _ _ _).2 ?_, ?_⟩
    · change U.symm (U z) =ᵐ[volume] areaMonopoleLogitMul areaMonopoleLogitHalf (U.symm u)
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact hz
    · change v = U (J (U.symm (U z)))
      rw [LinearIsometryEquiv.symm_apply_apply, ← he, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨U.symm z, (areaMonopolePhysicalLogitMulGraph_mem_iff B t _ _ _).1 hz, ?_⟩
    change U.symm (U (J (U.symm z))) = J (U.symm z)
    rw [LinearIsometryEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
/-- The maximal graph with multiplier `exp (-2π p)` is the full operator
associated with the ordinary physical scalar Tomita quadratic form.
In particular this is the graph of `S* S` in the form characterization. -/
theorem areaMonopolePhysicalLogitDelta_graph_iff_tomita_form (B : FlatInverse e H I) (t : ℝ)
    (u z : Phys B t) :
    (u, z) ∈ areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitDelta ↔
      ∃ a, (u, a) ∈ areaMonopolePhysicalLogitTomitaGraph B t ∧
        ∀ y b : Phys B t, (y, b) ∈ areaMonopolePhysicalLogitTomitaGraph B t →
          ⟪a, b⟫_ℂ = ⟪y, z⟫_ℂ := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  rw [physical_mul_mem B t _ u z, areaMonopoleLogitDelta_graph_iff_tomita_form]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨U a, (physical_tomita_mem B t u (U a)).2 ?_, ?_⟩
    · change (U.symm u, U.symm (U a)) ∈ range (areaMonopoleLogitTomitaPair c)
      rwa [LinearIsometryEquiv.symm_apply_apply]
    · intro y b hyb
      have h' := h (U.symm y) (U.symm b) ((physical_tomita_mem B t y b).1 hyb)
      rw [← U.inner_map_map a (U.symm b), U.apply_symm_apply, U.symm.inner_map_map] at h'
      exact h'
  · rintro ⟨a, ha, h⟩
    refine ⟨U.symm a, (physical_tomita_mem B t u a).1 ha, ?_⟩
    intro y b hyb
    have hb : (U y, U b) ∈ areaMonopolePhysicalLogitTomitaGraph B t := by
      apply (physical_tomita_mem B t (U y) (U b)).2
      change (U.symm (U y), U.symm (U b)) ∈ range (areaMonopoleLogitTomitaPair c)
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hyb
    have h' := h (U y) (U b) hb
    rw [← U.inner_map_map (U.symm a) b, U.apply_symm_apply, ← U.inner_map_map y (U.symm z),
      U.apply_symm_apply]
    exact h'

end QG.Scalar.Laboratory
