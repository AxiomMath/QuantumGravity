import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationChart

/-! Exact decomposition into the selected and complementary reciprocal lattice sites. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Records
open private faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

section Partition

variable {I J : Type} (labels : J ↪ I)

abbrev RemainingSites := {i : I // i ∉ Set.range labels}

private def sitePartition : J ⊕ RemainingSites labels ≃ I :=
  (Equiv.sumCongr (Equiv.ofInjective labels labels.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range labels))

/-- Restrict an occupation to the selected labels and to their exact complement. -/
def occupationPartition {M : Type} [Zero M] :
    (I →₀ M) ≃ (J →₀ M) × (RemainingSites labels →₀ M) :=
  (Finsupp.equivCongrLeft (sitePartition labels).symm).trans Finsupp.sumFinsuppEquivProdFinsupp

@[simp]
theorem occupationPartition_selected {M : Type} [Zero M] (a : I →₀ M) (j : J) :
    (occupationPartition labels a).1 j = a (labels j) := by
  change (Finsupp.equivMapDomain (sitePartition labels).symm a) (Sum.inl j) = _
  rw [Finsupp.equivMapDomain_symm_apply]
  rfl

@[simp]
theorem occupationPartition_remaining {M : Type} [Zero M]
    (a : I →₀ M) (j : RemainingSites labels) :
    (occupationPartition labels a).2 j = a j.val := by
  change (Finsupp.equivMapDomain (sitePartition labels).symm a) (Sum.inr j) = _
  rw [Finsupp.equivMapDomain_symm_apply]
  rfl

private def remainingEmbedding : RemainingSites labels ↪ I :=
  Function.Embedding.subtype _

theorem occupationPartition_join {M : Type} [AddZeroClass M]
    (a : J →₀ M) (b : RemainingSites labels →₀ M) :
    (occupationPartition labels).symm (a, b) = a.embDomain labels + b.embDomain (remainingEmbedding labels) := by
  apply (occupationPartition labels).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · ext j
    rw [occupationPartition_selected, Finsupp.add_apply, Finsupp.embDomain_apply_self,
      Finsupp.embDomain_of_notMem_range (remainingEmbedding labels) b _ ?_, add_zero]
    rintro ⟨i, hi⟩
    exact i.property ⟨j, hi.symm⟩
  · ext j
    rw [occupationPartition_remaining, Finsupp.add_apply,
      Finsupp.embDomain_of_notMem_range labels a _ j.property]
    change b j = 0 + (b.embDomain (remainingEmbedding labels)) ((remainingEmbedding labels) j)
    rw [Finsupp.embDomain_apply_self, zero_add]

private theorem occupationPartition_product (z : I →₀ ℂ) (a : I →₀ ℕ) :
    occupationProduct z a =
      occupationProduct (occupationPartition labels z).1 (occupationPartition labels a).1 *
        occupationProduct (occupationPartition labels z).2 (occupationPartition labels a).2 := by
  let y := occupationPartition labels a
  have he : a = y.1.embDomain labels + y.2.embDomain (remainingEmbedding labels) :=
    ((occupationPartition labels).symm_apply_apply a).symm.trans
      (occupationPartition_join labels y.1 y.2)
  have hd : Disjoint (y.1.embDomain labels).support
      (y.2.embDomain (remainingEmbedding labels)).support := by
    simp only [Finsupp.support_embDomain, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, hj⟩
    exact j.property ⟨i, hj.symm⟩
  conv_lhs => rw [he]
  unfold occupationProduct
  rw [Finsupp.prod_add_index_of_disjoint hd, Finsupp.prod_embDomain, Finsupp.prod_embDomain]
  simp only [occupationPartition_selected, occupationPartition_remaining]
  rfl

end Partition

section Split

variable {ι α : Type} {C : TaggedCubes ι} {side : ι → ℝ} {s : Finset α}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side) (labels : s ↪ OneDateSiteLabel ι)

abbrev SelectedOccupationHilbert (s : Finset α) := joint (.mk ℂ) (s →₀ ℕ)

abbrev RemainingOccupationHilbert := joint (.mk ℂ) (RemainingSites labels →₀ ℕ)

def oneDateTaggedOccupationBasis :
    HilbertBasis (OneDateSiteLabel ι →₀ ℕ) ℂ C.fock.E :=
  HilbertBasis.ofRepr (oneDateTaggedOccupationChart B)

private def coordinateBasis (I : Type) : HilbertBasis I ℂ (lp (fun _ : I => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem basis_total {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis I ℂ H) : Total (⇑b) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top]
  exact b.dense_span

private theorem split_exists :
    ∃ S : Split (SelectedOccupationHilbert s) (RemainingOccupationHilbert labels) C.fock,
      ∀ a, S.pair (coordinateBasis _ (occupationPartition labels a).1)
        (coordinateBasis _ (occupationPartition labels a).2) =
        oneDateTaggedOccupationBasis B a := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit (SelectedOccupationHilbert s) (RemainingOccupationHilbert labels)
  let e := occupationPartition (M := ℕ) labels
  let f := oneDateTaggedOccupationBasis B
  let u := coordinateBasis (s →₀ ℕ)
  let v := coordinateBasis (RemainingSites labels →₀ ℕ)
  let q (a : OneDateSiteLabel ι →₀ ℕ) := J.pair (u (e a).1) (v (e a).2)
  have ht : Total q := by
    rw [totalSpan]
    have he : range q = range (fun p : (s →₀ ℕ) × (RemainingSites labels →₀ ℕ) =>
        J.pair (u p.1) (v p.2)) := by
      change range ((fun p => J.pair (u p.1) (v p.2)) ∘ e) = _
      rw [range_comp, e.surjective.range_eq, image_univ]
    rw [he]
    exact (totalSpan _).mp (faceSwap_pairTotal J (basis_total u) (basis_total v))
  have hg : Matrix.gram ℂ (⇑f) = Matrix.gram ℂ q := by
    ext a b
    simp only [Matrix.gram_apply, q, J.inner, orthonormal_iff_ite.mp f.orthonormal,
      orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp v.orthonormal]
    by_cases h : a = b
    · subst b
      simp
    · by_cases h₁ : (e a).1 = (e b).1
      · have h₂ : (e a).2 ≠ (e b).2 := fun he => h (e.injective (Prod.ext h₁ he))
        simp [h, h₂]
      · simp [h, h₁]
  obtain ⟨U, hU⟩ := totalEquiv (basis_total f) ht hg
  exact ⟨transportSplit J U, fun a => U.symm_apply_eq.mpr (hU a).symm⟩

/-- Actual Fock split indexed by the selected finite sites and their full complement. -/
def oneDateTaggedOccupationSplit :
    Split (SelectedOccupationHilbert s) (RemainingOccupationHilbert labels) C.fock :=
  (split_exists B labels).choose

private theorem coordinateBasis_apply (I : Type) [DecidableEq I] (i : I) :
    coordinateBasis I i = lp.single 2 i 1 := by
  exact (coordinateBasis I).repr_self i

theorem oneDateTaggedOccupationSplit_basis (a : OneDateSiteLabel ι →₀ ℕ) :
    (oneDateTaggedOccupationSplit B labels).pair
      (lp.single 2 (occupationPartition labels a).1 1)
      (lp.single 2 (occupationPartition labels a).2 1) =
      oneDateTaggedOccupationBasis B a := by
  rw [← coordinateBasis_apply (s →₀ ℕ), ← coordinateBasis_apply (RemainingSites labels →₀ ℕ)]
  exact (split_exists B labels).choose_spec a

theorem oneDateTaggedOccupationSplit_coordinate
    (x : (SelectedOccupationHilbert s).E) (y : (RemainingOccupationHilbert labels).E)
    (a : OneDateSiteLabel ι →₀ ℕ) :
    oneDateTaggedOccupationChart B ((oneDateTaggedOccupationSplit B labels).pair x y) a =
      x (occupationPartition labels a).1 * y (occupationPartition labels a).2 := by
  change (oneDateTaggedOccupationBasis B).repr ((oneDateTaggedOccupationSplit B labels).pair x y) a = _
  rw [HilbertBasis.repr_apply_apply, ← oneDateTaggedOccupationSplit_basis B labels a,
    (oneDateTaggedOccupationSplit B labels).inner, lp.inner_single_left, lp.inner_single_left,
    RCLike.inner_apply', RCLike.inner_apply']
  simp

/-- Every finitely supported lattice coherent vector factors into coherent vectors on the two sets. -/
theorem oneDateTaggedOccupationSplit_coherent (z : OneDateSiteLabel ι →₀ ℂ) :
    (oneDateTaggedOccupationSplit B labels).pair
      (TaggedFock.occupationExp (occupationPartition labels z).1)
      (TaggedFock.occupationExp (occupationPartition labels z).2) =
      TaggedFock.coherentOfLp C.momentumMeasure
        (Finsupp.linearCombination ℂ (⇑(oneDateTaggedLatticeBasis B)) z) := by
  apply (oneDateTaggedOccupationChart B).injective
  rw [oneDateTaggedOccupationChart_coherent]
  apply lp.ext
  funext a
  rw [oneDateTaggedOccupationSplit_coordinate, TaggedFock.occupationExp_apply,
    TaggedFock.occupationExp_apply, TaggedFock.occupationExp_apply, occupationPartition_product labels z a]

/-- The selected factor paired with the complementary vacuum reads the installed selected wave. -/
theorem oneDateTaggedOccupationSplit_selected (c : s → ℂ) :
    (oneDateTaggedOccupationSplit B labels).pair
      (TaggedFock.occupationExp (Finsupp.equivFunOnFinite.symm c))
      (TaggedFock.occupationExp 0) =
    OneDateTaggedSelection.coherent B labels c := by
  have hz : occupationPartition labels ((Finsupp.equivFunOnFinite.symm c).embDomain labels) =
      (Finsupp.equivFunOnFinite.symm c, 0) := by
    apply (occupationPartition labels).symm.injective
    rw [Equiv.symm_apply_apply, occupationPartition_join]
    simp
  have h := oneDateTaggedOccupationSplit_coherent B labels ((Finsupp.equivFunOnFinite.symm c).embDomain labels)
  rw [hz] at h
  apply (oneDateTaggedOccupationChart B).injective
  rw [h, oneDateTaggedOccupationChart_coherent, oneDateTaggedOccupationChart_selected]

private theorem selectedOccupationChart_exists :
    ∃ U : Unitary (OneDateTaggedSelection.fock B labels) (SelectedOccupationHilbert s), ∀ c : s → ℂ,
      U (OneDateTaggedSelection.exp B labels c) =
        TaggedFock.occupationExp (Finsupp.equivFunOnFinite.symm c) := by
  let v (c : s → ℂ) := TaggedFock.occupationExp (Finsupp.equivFunOnFinite.symm c)
  have ht : Total v := by
    rw [totalSpan]
    have he : range v = range (TaggedFock.occupationExp (I := s)) := by
      change range (TaggedFock.occupationExp ∘ Finsupp.equivFunOnFinite.symm) = _
      rw [range_comp, Finsupp.equivFunOnFinite.symm.surjective.range_eq, image_univ]
    rw [he]
    exact (totalSpan _).mp TaggedFock.occupationExp_total
  have hg : Matrix.gram ℂ (OneDateTaggedSelection.exp B labels) = Matrix.gram ℂ v := by
    ext c d
    change ⟪OneDateTaggedSelection.coherent B labels c, OneDateTaggedSelection.coherent B labels d⟫_ℂ =
      ⟪v c, v d⟫_ℂ
    simp only [OneDateTaggedSelection.coherent_inner, v, TaggedFock.occupationExp_inner]
    congr 1
    let z : s →₀ ℂ := Finsupp.equivFunOnFinite.symm c
    change (∑ i : s, conj (z i) * d i) = ∑ i : z.support, conj (z i) * d i
    rw [Finset.sum_coe_sort z.support (fun i : s => conj (z i) * d i)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    change conj (z i) * d i = 0
    rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul]
  exact totalEquiv (OneDateTaggedSelection.exp_total B labels) ht hg

/-- The occupation chart on the original finite selected coherent subspace. -/
def oneDateTaggedSelectedOccupationChart :
    Unitary (OneDateTaggedSelection.fock B labels) (SelectedOccupationHilbert s) :=
  (selectedOccupationChart_exists B labels).choose

theorem oneDateTaggedSelectedOccupationChart_exp (c : s → ℂ) :
    oneDateTaggedSelectedOccupationChart B labels (OneDateTaggedSelection.exp B labels c) =
      TaggedFock.occupationExp (Finsupp.equivFunOnFinite.symm c) :=
  (selectedOccupationChart_exists B labels).choose_spec c

/-- The entire selected subspace embeds as its occupation factor paired with the complementary vacuum. -/
theorem oneDateTaggedOccupationSplit_inclusion (v : (OneDateTaggedSelection.fock B labels).E) :
    (oneDateTaggedOccupationSplit B labels).pair
      (oneDateTaggedSelectedOccupationChart B labels v) (TaggedFock.occupationExp 0) =
      OneDateTaggedSelection.inclusion B labels v := by
  let U := (oneDateTaggedSelectedOccupationChart B labels).toLinearIsometry.toContinuousLinearMap
  let P := pairWith (oneDateTaggedOccupationSplit B labels) (TaggedFock.occupationExp 0)
  let I := (OneDateTaggedSelection.inclusion B labels).toContinuousLinearMap
  have h : P.comp U = I := by
    apply onTotal (OneDateTaggedSelection.exp_total B labels)
    intro c
    change (oneDateTaggedOccupationSplit B labels).pair
      (oneDateTaggedSelectedOccupationChart B labels (OneDateTaggedSelection.exp B labels c))
        (TaggedFock.occupationExp 0) =
      OneDateTaggedSelection.inclusion B labels (OneDateTaggedSelection.exp B labels c)
    rw [oneDateTaggedSelectedOccupationChart_exp, OneDateTaggedSelection.inclusion_exp,
      oneDateTaggedOccupationSplit_selected]
  exact DFunLike.congr_fun h v

end Split
end QG.Scalar.Laboratory
