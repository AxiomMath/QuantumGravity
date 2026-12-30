import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedCoherentTotal
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedAllSites
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedFiniteChart
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! The countable occupation chart of the literal tagged lattice modes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.TaggedFock

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open private occupationProduct occupationVector occupationVector_inner occupationVector_separating
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

abbrev Occupations (I : Type) := lp (fun _ : I →₀ ℕ => ℂ) 2

/-- The standard factorial-normalized coherent coefficients on finitely supported occupations. -/
def occupationExp {I : Type} (z : I →₀ ℂ) : Occupations I :=
  occupationVector (H := .mk ℂ) z 1

theorem occupationExp_apply {I : Type} (z : I →₀ ℂ) (a : I →₀ ℕ) :
    occupationExp z a = occupationProduct z a := by
  change occupationProduct z a * 1 = _
  rw [mul_one]

theorem occupationExp_inner {I : Type} (z w : I →₀ ℂ) :
    ⟪occupationExp z, occupationExp w⟫_ℂ =
      Complex.exp (∑ i : z.support, conj (z i) * w i) := by
  change ⟪occupationVector (H := .mk ℂ) z 1, occupationVector (H := .mk ℂ) w 1⟫_ℂ = _
  rw [occupationVector_inner]
  simp

theorem occupationExp_total {I : Type} : Total (occupationExp (I := I)) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply occupationVector_separating (H := .mk ℂ)
  intro z v
  have he : occupationVector (H := .mk ℂ) z v = v • occupationExp z := by
    apply lp.ext
    funext a
    change occupationProduct z a * v = v * occupationExp z a
    rw [occupationExp_apply, mul_comm]
  rw [he, inner_smul_right]
  have h := (Submodule.mem_orthogonal _ _).mp hx (occupationExp z)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self z)))
  rw [← inner_conj_symm, h, map_zero, mul_zero]

variable {A I : Type} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem linearCombination_inner (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) (z w : I →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ (⇑b) z, Finsupp.linearCombination ℂ (⇑b) w⟫_ℂ =
      ∑ i : z.support, conj (z i) * w i := by
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_coe_sort z.support (fun i : I => conj (z i) * w i), sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_sum]
  congr 1
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem occupationChart_exists (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    ∃ V : Space μ ≃ₗᵢ[ℂ] Occupations I, ∀ z : I →₀ ℂ,
      V (coherentOfLp μ (Finsupp.linearCombination ℂ (⇑b) z)) = occupationExp z := by
  apply totalEquiv (coherent_finite_total μ b) occupationExp_total
  ext z w
  simp only [Matrix.gram_apply, coherentOfLp_inner, linearCombination_inner, occupationExp_inner]

/-- A whole-Fock unitary associated to a complete one-particle basis. -/
def occupationChart (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) : Space μ ≃ₗᵢ[ℂ] Occupations I :=
  (occupationChart_exists b).choose

theorem occupationChart_coherent (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) (z : I →₀ ℂ) :
    occupationChart b (coherentOfLp μ (Finsupp.linearCombination ℂ (⇑b) z)) = occupationExp z :=
  (occupationChart_exists b).choose_spec z

end QG.Scalar.Laboratory.TaggedFock

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open private sum_latticeLp_ae latticeLp from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateTaggedFiniteChart

abbrev OneDateSiteLabel (ι : Type) := (ι × Fin 3) × (Fin 3 → ℤ)

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side)

/-- The full occupation chart with every original cube tag, polarization and reciprocal site. -/
def oneDateTaggedOccupationChart : C.fock.E ≃ₗᵢ[ℂ] TaggedFock.Occupations (OneDateSiteLabel ι) :=
  TaggedFock.occupationChart (oneDateTaggedLatticeBasis B)

theorem oneDateTaggedOccupationChart_coherent (z : OneDateSiteLabel ι →₀ ℂ) :
    oneDateTaggedOccupationChart B
      (TaggedFock.coherentOfLp C.momentumMeasure
        (Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B)) z)) =
      TaggedFock.occupationExp z :=
  TaggedFock.occupationChart_coherent _ z

variable {α : Type} {s : Finset α} (labels : s ↪ OneDateSiteLabel ι)

private theorem selected_sum_coe (c : s → ℂ) :
    (⇑(Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B))
        ((Finsupp.equivFunOnFinite.symm c).embDomain labels))) =ᵐ[C.momentumMeasure]
      OneDateTaggedSelection.modeWave side labels c := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_embDomain, Finsupp.sum_fintype]
  · simpa only [Finsupp.coe_equivFunOnFinite_symm, oneDateTaggedLatticeBasis_apply, latticeLp] using
      sum_latticeLp_ae B labels c
  · intro i
    exact zero_smul _ _

/-- Agreement with the already installed finite selected coherent chart, inside the original carrier. -/
theorem oneDateTaggedOccupationChart_selected (c : s → ℂ) :
    oneDateTaggedOccupationChart B (OneDateTaggedSelection.coherent B labels c) =
      TaggedFock.occupationExp ((Finsupp.equivFunOnFinite.symm c).embDomain labels) := by
  rw [← oneDateTaggedOccupationChart_coherent]
  apply congrArg (oneDateTaggedOccupationChart B)
  unfold OneDateTaggedSelection.coherent TaggedFock.coherentOfLp
  exact TaggedFock.coherent_congr C.momentumMeasure _ _ (selected_sum_coe B labels c).symm

end QG.Scalar.Laboratory
