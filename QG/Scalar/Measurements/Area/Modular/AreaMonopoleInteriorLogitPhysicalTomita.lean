import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry

/-! The ordinary closed scalar Tomita graph on the installed physical interior real span. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null Set
open scoped Topology

namespace QG.Scalar.Laboratory

open private measure_ac_volume volume_ac first_dense from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private abbrev Freq (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)
private abbrev Phys (B : FlatInverse e H I) (t : ℝ) := areaMonopolePhysicalLogitComplexSpan B t

/-- The installed test vector as an element of its closed complex span. -/
def areaMonopolePhysicalLogitTest (B : FlatInverse e H I) (t : ℝ) (f : AreaMonopoleLogitTest) :
    Phys B t :=
  ⟨areaMonopoleLogitTestPhysical B t f, subset_closure (Submodule.subset_span (mem_range_self f))⟩

private theorem physicalEquiv_apply (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) :
    areaMonopoleLogitPhysicalEquiv B t (areaMonopoleLogitTestFrequency c f) =
      areaMonopolePhysicalLogitTest B t f :=
  Subtype.ext (areaMonopoleLogitPhysicalEquiv_apply_test B t f)

private theorem frequencyTest_range (c : Constants) :
    range (areaMonopoleLogitTestFrequency c) = areaMonopoleLogitRealTests c := by
  ext v
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.1, f.2.1, f.2.2, areaMonopoleLogitTestFrequency_ae c f⟩
  · rintro ⟨f, hfC, hfS, hv⟩
    let F : AreaMonopoleLogitTest := ⟨f, hfC, hfS⟩
    exact ⟨F, Lp.ext ((areaMonopoleLogitTestFrequency_ae c F).trans hv.symm)⟩

/-- The closure of the real span of the installed scalar logit tests, within
their closed physical complex span. -/
def areaMonopolePhysicalLogitRealSpan (B : FlatInverse e H I) (t : ℝ) :
    Submodule ℝ (Phys B t) :=
  (Submodule.span ℝ (range (areaMonopolePhysicalLogitTest B t))).topologicalClosure

private theorem test_image (B : FlatInverse e H I) (t : ℝ) :
    areaMonopoleLogitPhysicalEquiv B t '' areaMonopoleLogitRealTests c =
      range (areaMonopolePhysicalLogitTest B t) := by
  rw [← frequencyTest_range, ← range_comp]
  exact congrArg range (funext (physicalEquiv_apply B t))

/-- The unitary sends the closed real frequency test space to the closed
installed physical real span. -/
theorem areaMonopoleLogitPhysicalEquiv_realSpan (B : FlatInverse e H I) (t : ℝ) :
    areaMonopoleLogitPhysicalEquiv B t '' closure (areaMonopoleLogitRealTests c) =
      ↑(areaMonopolePhysicalLogitRealSpan B t) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let Uℝ := U.toLinearEquiv.toLinearMap.restrictScalars ℝ
  have hSpan : U '' (↑(Submodule.span ℝ (areaMonopoleLogitRealTests c)) : Set (Freq c)) =
      ↑(Submodule.span ℝ (range (areaMonopolePhysicalLogitTest B t))) := by
    have h := Submodule.map_span Uℝ (areaMonopoleLogitRealTests c)
    change (Submodule.span ℝ (areaMonopoleLogitRealTests c)).map Uℝ =
      Submodule.span ℝ (U '' areaMonopoleLogitRealTests c) at h
    rw [test_image B t] at h
    exact congrArg (fun S : Submodule ℝ (Phys B t) => (S : Set (Phys B t))) h
  have hClosed := congrArg (fun S : Submodule ℝ (Freq c) => (S : Set (Freq c)))
    (areaMonopoleLogitClosedRealSpan_eq c)
  change closure (areaMonopoleLogitRealTests c) =
    closure (↑(Submodule.span ℝ (areaMonopoleLogitRealTests c)) : Set (Freq c)) at hClosed
  rw [hClosed]
  change U.toHomeomorph '' closure (↑(Submodule.span ℝ (areaMonopoleLogitRealTests c)) :
    Set (Freq c)) = _
  rw [Homeomorph.image_closure]
  change closure (U '' (↑(Submodule.span ℝ (areaMonopoleLogitRealTests c)) : Set (Freq c))) =
    closure (↑(Submodule.span ℝ (range (areaMonopolePhysicalLogitTest B t))) : Set (Phys B t))
  rw [hSpan]

def areaMonopoleLogitPhysicalPairEquiv (B : FlatInverse e H I) (t : ℝ) :
    (Freq c × Freq c) ≃ₜ (Phys B t × Phys B t) :=
  (areaMonopoleLogitPhysicalEquiv B t).toHomeomorph.prodCongr
    (areaMonopoleLogitPhysicalEquiv B t).toHomeomorph

/-- The maximal scalar frequency graph transported to the installed physical
interior span. -/
def areaMonopolePhysicalLogitTomitaGraph (B : FlatInverse e H I) (t : ℝ) :
    Set (Phys B t × Phys B t) :=
  areaMonopoleLogitPhysicalPairEquiv B t '' range (areaMonopoleLogitTomitaPair c)

private theorem pairEquiv_coordinates (B : FlatInverse e H I) (t : ℝ) :
    areaMonopoleLogitPhysicalPairEquiv B t ∘ areaMonopoleTomitaCoordinates (Freq c) =
      areaMonopoleTomitaCoordinates (Phys B t) ∘ areaMonopoleLogitPhysicalPairEquiv B t := by
  funext q
  let U := areaMonopoleLogitPhysicalEquiv B t
  change (U (q.1 + Complex.I • q.2), U (q.1 - Complex.I • q.2)) =
    (U q.1 + Complex.I • U q.2, U q.1 - Complex.I • U q.2)
  rw [map_add, map_sub, map_smul]

set_option maxHeartbeats 800000 in
/-- The transported maximal graph sends `x + I • y` to `x - I • y` for
inputs from the closed real span of the installed interior tests. -/
theorem areaMonopolePhysicalLogitTomitaGraph_eq (B : FlatInverse e H I) (t : ℝ) :
    areaMonopolePhysicalLogitTomitaGraph B t =
      areaMonopoleTomitaCoordinates (Phys B t) ''
        ((↑(areaMonopolePhysicalLogitRealSpan B t) : Set (Phys B t)) ×ˢ
          (↑(areaMonopolePhysicalLogitRealSpan B t) : Set (Phys B t))) := by
  let S := closure (areaMonopoleLogitRealTests c)
  let P := areaMonopoleLogitPhysicalPairEquiv B t
  let CF := areaMonopoleTomitaCoordinates (Freq c)
  let CP := areaMonopoleTomitaCoordinates (Phys B t)
  rw [areaMonopolePhysicalLogitTomitaGraph, areaMonopoleLogitTomita_closedRealSpan, image_image]
  change (P ∘ CF) '' (S ×ˢ S) = _
  rw [show P ∘ CF = CP ∘ P from pairEquiv_coordinates B t]
  change (fun z => CP (P z)) '' (S ×ˢ S) = _
  rw [← Set.image_image CP P (S ×ˢ S)]
  have h := prodMap_image_prod (areaMonopoleLogitPhysicalEquiv B t)
    (areaMonopoleLogitPhysicalEquiv B t) (closure (areaMonopoleLogitRealTests c))
    (closure (areaMonopoleLogitRealTests c))
  change P '' (S ×ˢ S) = _ at h
  rw [h, areaMonopoleLogitPhysicalEquiv_realSpan B t]

/-- The ordinary installed interior Tomita graph is closed. -/
theorem areaMonopolePhysicalLogitTomitaGraph_isClosed (B : FlatInverse e H I) (t : ℝ) :
    IsClosed (areaMonopolePhysicalLogitTomitaGraph B t) :=
  (areaMonopoleLogitPhysicalPairEquiv B t).isClosed_image.2 (areaMonopoleLogitTomitaPair_isClosed c)

/-- In the unitary Fourier coordinates the ordinary physical graph acts by
reflection and conjugation on its maximal weighted domain. -/
theorem areaMonopolePhysicalLogitTomitaGraph_mem_iff (B : FlatInverse e H I) (t : ℝ)
    (u v : Phys B t) :
    (u, v) ∈ areaMonopolePhysicalLogitTomitaGraph B t ↔
      (areaMonopoleLogitPhysicalEquiv B t).symm v =ᵐ[volume]
        areaMonopoleLogitTomita ((areaMonopoleLogitPhysicalEquiv B t).symm u) := by
  rw [areaMonopolePhysicalLogitTomitaGraph]
  let P := areaMonopoleLogitPhysicalPairEquiv B t
  have h : (u, v) ∈ P '' range (areaMonopoleLogitTomitaPair c) ↔
      P.symm (u, v) ∈ range (areaMonopoleLogitTomitaPair c) := by
    constructor
    · rintro ⟨z, hz, he⟩
      rw [← he, Homeomorph.symm_apply_apply]
      exact hz
    · intro hz
      exact ⟨P.symm (u, v), hz, P.apply_symm_apply _⟩
  rw [h]
  exact areaMonopoleLogitTomitaPair_mem_range_iff c _ _


/-- The ordinary physical graph has the exact weighted scalar domain under the
unitary extension of the installed Gram map. -/
theorem areaMonopolePhysicalLogitTomitaGraph_domain (B : FlatInverse e H I) (t : ℝ)
    (u : Phys B t) :
    (∃ v, (u, v) ∈ areaMonopolePhysicalLogitTomitaGraph B t) ↔
      MemLp ((areaMonopoleLogitPhysicalEquiv B t).symm u) 2
        (areaMonopoleLogitGraphMeasure c) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let q := U.symm u
  have hq := (Lp.aestronglyMeasurable q).mono_ac (volume_ac c)
  change _ ↔ MemLp q 2 (areaMonopoleLogitGraphMeasure c)
  rw [areaMonopoleLogitTomita_domain c hq, and_iff_right (Lp.memLp q)]
  constructor
  · rintro ⟨v, hv⟩
    exact (Lp.memLp (U.symm v)).ae_eq ((measure_ac_volume c).ae_eq
      ((areaMonopolePhysicalLogitTomitaGraph_mem_iff B t u v).1 hv))
  · intro hv
    refine ⟨U (hv.toLp _), (areaMonopolePhysicalLogitTomitaGraph_mem_iff B t u _).2 ?_⟩
    change U.symm (U (hv.toLp _)) =ᵐ[volume] areaMonopoleLogitTomita q
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (volume_ac c).ae_eq hv.coeFn_toLp

/-- The physical graph is single-valued on the closed installed interior span. -/
theorem areaMonopolePhysicalLogitTomitaGraph_unique (B : FlatInverse e H I) (t : ℝ)
    {u v₁ v₂ : Phys B t} (h₁ : (u, v₁) ∈ areaMonopolePhysicalLogitTomitaGraph B t)
    (h₂ : (u, v₂) ∈ areaMonopolePhysicalLogitTomitaGraph B t) : v₁ = v₂ := by
  apply (areaMonopoleLogitPhysicalEquiv B t).symm.injective
  apply Lp.ext
  exact (measure_ac_volume c).ae_eq
    (((areaMonopolePhysicalLogitTomitaGraph_mem_iff B t u v₁).1 h₁).trans
      ((areaMonopolePhysicalLogitTomitaGraph_mem_iff B t u v₂).1 h₂).symm)

/-- Closing the actual installed real tests already gives their closed real span. -/
theorem areaMonopolePhysicalLogitRealSpan_eq_closure (B : FlatInverse e H I) (t : ℝ) :
    (↑(areaMonopolePhysicalLogitRealSpan B t) : Set (Phys B t)) =
      closure (range (areaMonopolePhysicalLogitTest B t)) := by
  rw [← areaMonopoleLogitPhysicalEquiv_realSpan B t]
  change (areaMonopoleLogitPhysicalEquiv B t).toHomeomorph ''
    closure (areaMonopoleLogitRealTests c) = _
  rw [Homeomorph.image_closure]
  exact congrArg closure (test_image B t)

set_option maxHeartbeats 800000 in
/-- The ordinary installed physical graph is the closure of the graph on
the original real test profiles and their imaginary multiples. -/
theorem areaMonopolePhysicalLogitTomitaGraph_core (B : FlatInverse e H I) (t : ℝ) :
    areaMonopolePhysicalLogitTomitaGraph B t =
      closure (areaMonopoleTomitaCoordinates (Phys B t) ''
        (range (areaMonopolePhysicalLogitTest B t) ×ˢ range (areaMonopolePhysicalLogitTest B t))) := by
  rw [areaMonopolePhysicalLogitTomitaGraph_eq, areaMonopolePhysicalLogitRealSpan_eq_closure,
    areaMonopoleTomitaCoordinates_closure]

set_option maxHeartbeats 800000 in
/-- The real span is separating on the installed physical scalar complex span. -/
theorem areaMonopolePhysicalLogitRealSpan_separating (B : FlatInverse e H I) (t : ℝ)
    {u v : Phys B t} (hu : u ∈ areaMonopolePhysicalLogitRealSpan B t)
    (hv : v ∈ areaMonopolePhysicalLogitRealSpan B t) (h : u + Complex.I • v = 0) :
    u = 0 ∧ v = 0 := by
  have h₁ : (0, u - Complex.I • v) ∈ areaMonopolePhysicalLogitTomitaGraph B t := by
    rw [areaMonopolePhysicalLogitTomitaGraph_eq]
    exact ⟨(u, v), ⟨hu, hv⟩, Prod.ext h rfl⟩
  have h₂ : (0, 0) ∈ areaMonopolePhysicalLogitTomitaGraph B t := by
    rw [areaMonopolePhysicalLogitTomitaGraph_eq]
    refine ⟨(0, 0), ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, ?_⟩
    change (0 + Complex.I • 0, 0 - Complex.I • 0) = ((0 : Phys B t), 0)
    simp
  have h₃ := areaMonopolePhysicalLogitTomitaGraph_unique B t h₁ h₂
  have heq : areaMonopoleTomitaCoordinates (Phys B t) (u, v) =
      areaMonopoleTomitaCoordinates (Phys B t) (0, 0) := by
    change (u + Complex.I • v, u - Complex.I • v) = (0 + Complex.I • 0, 0 - Complex.I • 0)
    rw [h, h₃, smul_zero, add_zero, sub_zero]
  have huv := (areaMonopoleTomitaCoordinates (Phys B t)).injective heq
  exact ⟨congrArg Prod.fst huv, congrArg Prod.snd huv⟩

/-- The real span and its imaginary multiple are jointly total within the
installed physical scalar interior complex span. -/
theorem areaMonopolePhysicalLogitRealSpan_total (B : FlatInverse e H I) (t : ℝ) :
    Dense ((fun z : Phys B t × Phys B t => z.1 + Complex.I • z.2) ''
      ((↑(areaMonopolePhysicalLogitRealSpan B t) : Set (Phys B t)) ×ˢ
        (↑(areaMonopolePhysicalLogitRealSpan B t) : Set (Phys B t)))) := by
  have hf := first_dense c
  change Dense (range (Prod.fst ∘ areaMonopoleLogitTomitaPair c)) at hf
  rw [range_comp] at hf
  let U := areaMonopoleLogitPhysicalEquiv B t
  have hd : Dense (Prod.fst '' areaMonopolePhysicalLogitTomitaGraph B t) := by
    rw [areaMonopolePhysicalLogitTomitaGraph, image_image]
    change Dense ((fun z => U.toHomeomorph z.1) '' range (areaMonopoleLogitTomitaPair c))
    rw [← Set.image_image U.toHomeomorph Prod.fst (range (areaMonopoleLogitTomitaPair c))]
    intro u
    rw [← Homeomorph.image_closure, hf.closure_eq]
    exact ⟨U.symm u, mem_univ _, U.apply_symm_apply _⟩
  rw [areaMonopolePhysicalLogitTomitaGraph_eq, image_image] at hd
  exact hd

end QG.Scalar.Laboratory
