import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationSplit
import QG.Spectral.Diagonal

/-! Projection to occupations supported on finitely many literal sites. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral QG.Scalar.Records

variable {ι : Type} {C : TaggedCubes ι} {side : ι → ℝ}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (B : OneDateCubeGeometry C side)

private def siteProjectionValue (S : Finset (OneDateSiteLabel ι))
    (a : OneDateSiteLabel ι →₀ ℕ) : ℝ :=
  if a.support ⊆ S then 0 else 1

/-- Keep precisely those occupations in which all unselected sites are vacant. -/
def oneDateFiniteSiteProjection (S : Finset (OneDateSiteLabel ι)) : Op C.fock :=
  (basisSpectrum (oneDateTaggedOccupationBasis B) (siteProjectionValue S)).P {0}

theorem oneDateFiniteSiteProjection_basis (S : Finset (OneDateSiteLabel ι))
    (a : OneDateSiteLabel ι →₀ ℕ) :
    oneDateFiniteSiteProjection B S (oneDateTaggedOccupationBasis B a) =
      if a.support ⊆ S then oneDateTaggedOccupationBasis B a else 0 := by
  unfold oneDateFiniteSiteProjection
  rw [basisDiagonal _ _ _ (measurableSet_singleton (0 : ℝ))]
  by_cases h : a.support ⊆ S <;> simp [siteProjectionValue, h]

theorem oneDateFiniteSiteProjection_coefficient (S : Finset (OneDateSiteLabel ι))
    (v : C.fock.E) (a : OneDateSiteLabel ι →₀ ℕ) :
    oneDateTaggedOccupationChart B (oneDateFiniteSiteProjection B S v) a =
      if a.support ⊆ S then oneDateTaggedOccupationChart B v a else 0 := by
  change (oneDateTaggedOccupationBasis B).repr (oneDateFiniteSiteProjection B S v) a = _
  unfold oneDateFiniteSiteProjection
  rw [HilbertBasis.repr_apply_apply, ← boundedInd _ (measurableSet_singleton (0 : ℝ)),
    (basisDiagonal _ _).boundedCoeff (indBB (measurableSet_singleton (0 : ℝ)))]
  change ind {0} (siteProjectionValue S a) * ⟪oneDateTaggedOccupationBasis B a, v⟫_ℂ = _
  rw [← HilbertBasis.repr_apply_apply]
  by_cases h : a.support ⊆ S <;> simp [ind, siteProjectionValue, h, oneDateTaggedOccupationBasis]

theorem oneDateFiniteSiteProjection_isStarProjection (S : Finset (OneDateSiteLabel ι)) :
    IsStarProjection (oneDateFiniteSiteProjection B S) := by
  let A := basisSpectrum (oneDateTaggedOccupationBasis B) (siteProjectionValue S)
  refine ⟨?_, A.symm {0} (measurableSet_singleton (0 : ℝ))⟩
  change A.P {0} * A.P {0} = A.P {0}
  simpa using (A.inter {0} {0} (measurableSet_singleton (0 : ℝ))
    (measurableSet_singleton (0 : ℝ))).symm

private theorem finiteSiteProjection_nested :
    Monotone (fun S : Finset (OneDateSiteLabel ι) => (oneDateFiniteSiteProjection B S).range) := by
  intro S T hST
  have hm : oneDateFiniteSiteProjection B T * oneDateFiniteSiteProjection B S =
      oneDateFiniteSiteProjection B S := by
    apply onTotal (basisTotal (oneDateTaggedOccupationBasis B))
    intro a
    rw [mul_apply_eq_comp, oneDateFiniteSiteProjection_basis B S]
    by_cases ha : a.support ⊆ S
    · rw [ite_eq_left ha, oneDateFiniteSiteProjection_basis B T, ite_eq_left (ha.trans hST)]
    · rw [ite_eq_right ha, map_zero]
  rintro v ⟨w, rfl⟩
  exact ⟨oneDateFiniteSiteProjection B S w, DFunLike.congr_fun hm w⟩

/-- The finite-site projections tend strongly to the identity in the inclusion net. -/
theorem oneDateFiniteSiteProjection_strong (v : C.fock.E) :
    Tendsto (fun S => oneDateFiniteSiteProjection B S v) atTop (𝓝 v) := by
  let U (S : Finset (OneDateSiteLabel ι)) := (oneDateFiniteSiteProjection B S).range
  let hRange (S : Finset (OneDateSiteLabel ι)) :=
    isStarProjection_iff_eq_starProjection_range.mp (oneDateFiniteSiteProjection_isStarProjection B S)
  let : ∀ S, (U S).HasOrthogonalProjection := fun S => (hRange S).choose
  have hEq (S : Finset (OneDateSiteLabel ι)) :
      oneDateFiniteSiteProjection B S = (U S).starProjection := (hRange S).choose_spec
  have hd : ⊤ ≤ (⨆ S, U S).topologicalClosure := by
    rw [← (oneDateTaggedOccupationBasis B).dense_span]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply (le_iSup U a.support)
    exact ⟨oneDateTaggedOccupationBasis B a, by
      change oneDateFiniteSiteProjection B a.support (oneDateTaggedOccupationBasis B a) = _
      rw [oneDateFiniteSiteProjection_basis, ite_eq_left (Finset.Subset.refl _)]⟩
  exact (Submodule.starProjection_tendsto_self U (finiteSiteProjection_nested B) v hd).congr
    (fun S => DFunLike.congr_fun (hEq S).symm v)

/-- The same limit holds along any family eventually containing each site. -/
theorem oneDateFiniteSiteProjection_strong_of_eventually_mem {K : Type} {l : Filter K}
    (S : K → Finset (OneDateSiteLabel ι)) (hS : ∀ i, ∀ᶠ k in l, i ∈ S k)
    (v : C.fock.E) : Tendsto (fun k => oneDateFiniteSiteProjection B (S k) v) l (𝓝 v) := by
  apply (oneDateFiniteSiteProjection_strong B v).comp
  apply tendsto_atTop.mpr
  intro T
  exact (T.eventually_all.mpr fun i _ => hS i)

variable {α : Type} {s : Finset α} (labels : s ↪ OneDateSiteLabel ι)

/-- The finite-site projection is the test for vacuum on the complementary Fock factor. -/
theorem oneDateFiniteSiteProjection_eq_vacuum :
    oneDateFiniteSiteProjection B (Finset.univ.map labels) =
      (oneDateTaggedOccupationSplit B labels).right.pull
        (outer (H := RemainingOccupationHilbert labels) (K := RemainingOccupationHilbert labels)
          (lp.single 2 0 1) (lp.single 2 0 1)) := by
  apply onTotal (basisTotal (oneDateTaggedOccupationBasis B))
  intro a
  let v := (occupationPartition labels a).2
  have he : a.support ⊆ Finset.univ.map labels ↔ v = 0 := by
    constructor
    · intro h
      ext j
      change a j.val = 0
      apply Finsupp.notMem_support_iff.mp
      intro hj
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (h hj)
      exact j.property ⟨i, hi⟩
    · intro h j hj
      by_contra hn
      have hk : j ∉ range labels := by
        rintro ⟨i, rfl⟩
        exact hn (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hz := DFunLike.congr_fun h (⟨j, hk⟩ : RemainingSites labels)
      change a j = 0 at hz
      exact (Finsupp.mem_support_iff.mp hj) hz
  rw [oneDateFiniteSiteProjection_basis, ← oneDateTaggedOccupationSplit_basis B labels a,
    (oneDateTaggedOccupationSplit B labels).second]
  change (if a.support ⊆ Finset.univ.map labels then _ else 0) = _
  by_cases hv : v = 0
  · rw [ite_eq_left (he.mpr hv)]
    congr 1
    change lp.single 2 v 1 = outer (H := RemainingOccupationHilbert labels)
      (K := RemainingOccupationHilbert labels) (lp.single 2 0 1) (lp.single 2 0 1) (lp.single 2 v 1)
    rw [hv]
    simp [outer, InnerProductSpace.rankOne_apply]
  · rw [ite_eq_right (mt he.mp hv)]
    have hz : outer (H := RemainingOccupationHilbert labels) (K := RemainingOccupationHilbert labels)
        (lp.single 2 0 1) (lp.single 2 0 1) (lp.single 2 v 1) = 0 := by
      simp [outer, InnerProductSpace.rankOne_apply, lp.inner_single_left, lp.single_apply, hv]
    rw [show (occupationPartition labels a).2 = v from rfl, hz]
    change 0 = pairWith (swapLegs (oneDateTaggedOccupationSplit B labels)) _ 0
    rw [map_zero]

end QG.Scalar.Laboratory
