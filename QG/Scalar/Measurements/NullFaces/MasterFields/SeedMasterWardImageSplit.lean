import QG.Canonical.Faces

/-! Splitting a complete source over disjoint open carriers. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null

set_option autoImplicit false

private theorem indicator_tsupport_subset {A : Type*} [Zero A] {f : Four → A}
    {U : Set Four} : tsupport (U.indicator f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  apply subset_closure
  by_cases h : p ∈ U
  · simpa only [Function.mem_support, indicator_of_mem h] using hp
  · exact (hp (indicator_of_notMem h f)).elim

private theorem indicator_germ_of_mem {A : Type*} [Zero A] {f : Four → A}
    {p : Four} {U : Set Four} (hU : IsOpen U) (hp : p ∈ U) :
    U.indicator f =ᶠ[𝓝 p] f := by
  filter_upwards [hU.mem_nhds hp] with q hq using indicator_of_mem hq f

private theorem indicator_zero_germ {A : Type*} [Zero A] {f : Four → A}
    {p : Four} {U V : Set Four} (hV : IsOpen V) (hUV : Disjoint U V)
    (hcover : tsupport f ⊆ U ∪ V) (hp : p ∉ U) :
    U.indicator f =ᶠ[𝓝 p] 0 := by
  by_cases hpV : p ∈ V
  · filter_upwards [hV.mem_nhds hpV] with q hq
    exact indicator_of_notMem (fun h => Set.disjoint_left.mp hUV h hq) f
  · have hzero : f =ᶠ[𝓝 p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => (hcover h).elim hp hpV)
    filter_upwards [hzero] with q hq
    by_cases h : q ∈ U
    · simpa only [indicator_of_mem h] using hq
    · exact indicator_of_notMem h f

private theorem indicator_contDiff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Four → A} {U V : Set Four} {n : ℕ} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : tsupport f ⊆ U ∪ V) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (U.indicator f) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ U
  · exact hf.contDiffAt.congr_of_eventuallyEq (indicator_germ_of_mem hU hp)
  · exact contDiffAt_const.congr_of_eventuallyEq (indicator_zero_germ hV hUV hcover hp)

private def restrictSource (U : Set Four) (J : Source) : Source :=
  (U.indicator J.1, U.indicator J.2)

private theorem restrictSource_locus_subset {U : Set Four} {J : Source} :
    locus (restrictSource U J) ⊆ locus J :=
  union_subset_union indicator_tsupport_subset indicator_tsupport_subset

private theorem restrictSource_locus_in {U V : Set Four} {J : Source} (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : locus J ⊆ U ∪ V) :
    locus (restrictSource U J) ⊆ U := by
  intro p hp
  by_contra h
  rcases hp with hp | hp
  · exact (notMem_tsupport_iff_eventuallyEq.mpr
      (indicator_zero_germ hV hUV (fun q hq => hcover (Or.inl hq)) h)) hp
  · exact (notMem_tsupport_iff_eventuallyEq.mpr
      (indicator_zero_germ hV hUV (fun q hq => hcover (Or.inr hq)) h)) hp

private theorem restrictSource_complete {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} {D : Diamond e b z}
    {U V : Set Four} {J : Source} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hcover : locus J ⊆ U ∪ V) (hJ : completeIn D J) :
    completeIn D (restrictSource U J) := by
  obtain ⟨⟨⟨hmC, hmS, hmSymm⟩, hfC, hfS, htime, hward⟩, hD⟩ := hJ
  have hmetric : tsupport J.1 ⊆ U ∪ V := fun _ h => hcover (Or.inl h)
  have hscalar : tsupport J.2 ⊆ U ∪ V := fun _ h => hcover (Or.inr h)
  refine ⟨⟨⟨?_, fun n => indicator_contDiff hU hV hUV hmetric (hmS n), ?_⟩,
    ?_, fun n => indicator_contDiff hU hV hUV hscalar (hfS n),
    (image_mono restrictSource_locus_subset).trans htime, ?_⟩,
    restrictSource_locus_subset.trans hD⟩
  · exact hmC.of_isClosed_subset isClosed_closure indicator_tsupport_subset
  · intro p
    change (U.indicator J.1 p).IsSymm
    by_cases hp : p ∈ U
    · simpa only [indicator_of_mem hp] using hmSymm p
    · rw [indicator_of_notMem hp]
      exact Matrix.isSymm_zero
  · exact hfC.of_isClosed_subset isClosed_closure indicator_tsupport_subset
  · intro p hp j
    change 2 * (∑ i, (d4 (fun q => U.indicator J.1 q i j) i p + ∑ r,
      (connection D.g p i i r * U.indicator J.1 p r j +
        connection D.g p j i r * U.indicator J.1 p i r))) =
      U.indicator J.2 p * ∑ i, (D.g p)⁻¹ j i * d4 D.field i p
    by_cases h : p ∈ U
    · have hd (i : Index) : d4 (fun q => U.indicator J.1 q i j) i p =
          d4 (fun q => J.1 q i j) i p := by
        have he : (fun q => U.indicator J.1 q i j) =ᶠ[𝓝 p] (fun q => J.1 q i j) :=
          (indicator_germ_of_mem (f := J.1) hU h).mono
          (fun _ hq => congrArg (fun M : Tensor => M i j) hq)
        unfold d4
        rw [he.fderiv_eq]
      simpa only [hd, indicator_of_mem h] using hward p hp j
    · have hm := indicator_zero_germ hV hUV hmetric h
      have hd (i : Index) : d4 (fun q => U.indicator J.1 q i j) i p = 0 := by
        have he : (fun q => U.indicator J.1 q i j) =ᶠ[𝓝 p] (0 : Four → ℝ) :=
          hm.mono (fun _ hq => congrArg (fun M : Tensor => M i j) hq)
        unfold d4
        rw [he.fderiv_eq]
        simp
      simp only [hd, indicator_of_notMem h, Matrix.zero_apply, mul_zero, add_zero,
        Finset.sum_const_zero, zero_mul]

private theorem indicator_add_of_cover {A : Type*} [AddZeroClass A] {f : Four → A}
    {U V : Set Four} (hUV : Disjoint U V) (hcover : tsupport f ⊆ U ∪ V) :
    f = U.indicator f + V.indicator f := by
  funext p
  change f p = U.indicator f p + V.indicator f p
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp, indicator_of_notMem (fun hv => Set.disjoint_left.mp hUV hp hv),
      add_zero]
  · by_cases hv : p ∈ V
    · rw [indicator_of_notMem hp, indicator_of_mem hv, zero_add]
    · have hz : f p = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (fun h => (hcover h).elim hp hv)).eq_of_nhds
      rw [indicator_of_notMem hp, indicator_of_notMem hv, hz, add_zero]

/-- Each summand retains the full Ward identity and is carried by its prescribed open set. -/
theorem seedMaster_completeIn_disjoint_open_split {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} {D : Diamond e b z}
    {U V : Set Four} {J : Source} (hJ : completeIn D J) (hcover : locus J ⊆ U ∪ V)
    (hUV : Disjoint U V) (hU : IsOpen U) (hV : IsOpen V) :
    ∃ J₁ J₂ : Source, J = J₁ + J₂ ∧ completeIn D J₁ ∧ completeIn D J₂ ∧
      locus J₁ ⊆ U ∧ locus J₂ ⊆ V := by
  have hcover' : locus J ⊆ V ∪ U := by simpa only [union_comm V U] using hcover
  refine ⟨restrictSource U J, restrictSource V J, ?_,
    restrictSource_complete hU hV hUV hcover hJ,
    restrictSource_complete hV hU hUV.symm hcover' hJ,
    restrictSource_locus_in hV hUV hcover, restrictSource_locus_in hU hUV.symm hcover'⟩
  exact Prod.ext (indicator_add_of_cover hUV (fun _ h => hcover (Or.inl h)))
    (indicator_add_of_cover hUV (fun _ h => hcover (Or.inr h)))

end QG.Scalar.Measurements.Stations
