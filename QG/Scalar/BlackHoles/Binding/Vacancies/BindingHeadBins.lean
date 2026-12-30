import QG.Scalar.BlackHoles.Binding.Vacancies.BindingMeshGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

/-! The orthogonal decomposition of the actual fixed space by row, assigned strip,
and logarithmic bin, and assembly of isometries on those components. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges (stripWindow)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Binding.BindingHeadBins

/-- The price strip and its refined bin. -/
abbrev PriceBin := Σ i : ℕ, Fin (BindingMesh.count i)

/-- A fixed row and one refined price bin. -/
abbrev Index := ℕ × PriceBin

/-- The refined price event, independent of the row. -/
abbrev window (a : PriceBin) : Set ℝ := BindingMesh.bin a.1 a.2

private theorem measurable_window (a : PriceBin) : MeasurableSet (window a) := measurableSet_Ico

private theorem bin_disjoint : Pairwise (fun a b : PriceBin => Disjoint (window a) (window b)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  by_cases hij : i = j
  · subst j
    exact BindingMesh.bin_disjoint i (fun hkl => h (by cases hkl; rfl))
  · apply (stripWindow_pairwise_disjoint hij).mono
    · rw [← BindingMesh.bin_cover i]
      exact subset_iUnion (BindingMesh.bin i) k
    · rw [← BindingMesh.bin_cover j]
      exact subset_iUnion (BindingMesh.bin j) l

private theorem cut_mul (A : Spectrum H) (a b : PriceBin) :
    A.P (window a) * A.P (window b) = if a = b then A.P (window b) else 0 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ← A.inter _ _ (measurable_window a) (measurable_window a), inter_self]
  · rw [ite_eq_right hab, ← A.inter _ _ (measurable_window a) (measurable_window b),
      disjoint_iff_inter_eq_empty.mp (bin_disjoint hab)]
    ext v
    exact (lawZero A MeasurableSet.empty v).mp measure_empty

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c} {j : ℕ}
  (G : FixedCompression.Inputs p x j)

private abbrev compressed := FixedCompression.spectrum G

include G in
private theorem rowsApart : RowProjections.PairwiseRows x p (floor j) :=
  GlobalTableSpectrum.pairwiseRows p x G.enclosure

private theorem fixedProjection : IsStarProjection G.fixed := by
  have h := FixedRowProjections.aggregateFixedProjection p x (floor j) G.moving G.project
    (rowsApart G) G.below
  exact ⟨h.2, h.1⟩

/-- The actual intersection of a fixed row and a refined compressed-price event. -/
def projection (a : Index) : Op x.H := (compressed G).P (window a.2) * G.fixedRow a.1

/-- Each refined bin inherits reality from the moving reserve. -/
theorem component_mate (hmoving : Function.Commute G.moving x.θ.boundary.symmetry.mate)
    (a : Index) :
    Function.Commute (projection G a) x.θ.boundary.symmetry.mate := by
  intro v
  change (compressed G).P (window a.2) (G.fixedRow a.1 (x.θ.boundary.symmetry.mate v)) =
    x.θ.boundary.symmetry.mate ((compressed G).P (window a.2) (G.fixedRow a.1 v))
  rw [RowMate.fixedRow_commutes p x (GlobalTableSpectrum.floor j) a.1 G.moving hmoving v]
  exact FixedCompression.cut_mate G hmoving measurableSet_Ico (G.fixedRow a.1 v)

theorem isStarProjection (a : Index) : IsStarProjection (projection G a) := by
  let A := compressed G
  have hcut : IsStarProjection (A.P (window a.2)) := by
    refine ⟨?_, A.symm _ measurableSet_Ico⟩
    show A.P (window a.2) * A.P (window a.2) = A.P (window a.2)
    rw [cut_mul, ite_eq_left rfl]
  have hrow := FixedRowProjections.fixedProjection p x (floor j) G.moving G.project
    (rowsApart G) G.scaleCommutes a.1
  exact hcut.mul ⟨hrow.2, hrow.1⟩ (FixedCompression.blockSpectral G a.1 measurableSet_Ico).symm

theorem apart : Pairwise (fun a d : Index => projection G a * projection G d = 0) := by
  intro a d h
  let A := compressed G
  let R := G.fixedRow
  have hreorder : projection G a * projection G d =
      (A.P (window a.2) * A.P (window d.2)) * (R a.1 * R d.1) := by
    unfold projection
    change (A.P (window a.2) * R a.1) * (A.P (window d.2) * R d.1) = _
    have hcomm : Commute (R a.1) (A.P (window d.2)) :=
      FixedCompression.blockSpectral G a.1 (measurable_window d.2)
    rw [mul_assoc, ← mul_assoc (R a.1), hcomm.eq,
      mul_assoc, ← mul_assoc (A.P (window a.2))]
  rw [hreorder]
  by_cases hrow : a.1 = d.1
  · have hbin : a.2 ≠ d.2 := fun hb => h (Prod.ext hrow hb)
    rw [cut_mul, ite_eq_right hbin, zero_mul]
  · rw [FixedRowProjections.fixedApart p x (floor j) G.moving G.project (rowsApart G)
      G.scaleCommutes hrow, mul_zero]

theorem projection_fixed (a : Index) : projection G a * G.fixed = projection G a := by
  rw [projection, mul_assoc, FixedRowProjections.fixedBelow p x (floor j) G.moving G.project
    (rowsApart G) G.scaleCommutes G.below]

/-- The exact action of an arbitrary refined price cut on a fixed component. -/
theorem bin_cut_projection (a : PriceBin) (d : Index) :
    (compressed G).P (window a) * projection G d = if a = d.2 then projection G d else 0 := by
  rw [projection, ← mul_assoc, cut_mul]
  split_ifs <;> simp

/-- The finite bin projections reconstruct a whole assigned strip within a fixed row. -/
theorem sum_bins (m i : ℕ) (v : x.H.E) :
    (∑ k : Fin (BindingMesh.count i), projection G (m, ⟨i, k⟩) v) =
      (compressed G).P (stripWindow i) (G.fixedRow m v) :=
  BindingMesh.sum_bin_projections (compressed G) i (G.fixedRow m v)

/-- The strips sum to the actual fixed row even before the binding completion exists. -/
theorem sum_strips (m : ℕ) (v : x.H.E) :
    HasSum (fun i => (compressed G).P (stripWindow i) (G.fixedRow m v)) (G.fixedRow m v) := by
  let A := compressed G
  let U := ⋃ i : ℕ, stripWindow i
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_Ico)
  have hs := A.add stripWindow (fun _ => measurableSet_Ico) stripWindow_pairwise_disjoint (G.fixedRow m v)
  have hW := FixedCompression.blockSpectrum G m
  by_cases hm : floor j ≤ m
  · have h8 : 8 ≤ m := (by decide : 8 ≤ 1024).trans ((le_max_left 1024 j).trans hm)
    have hsub : RowTableBlocks.window m ⊆ U := fixedBlock_window_subset_assignedStrips h8
    have hmul := A.inter U (RowTableBlocks.window m) hU (RowTableBlocks.measurableSet_window m)
    rw [inter_eq_right.mpr hsub] at hmul
    have hfix : A.P U * G.fixedRow m = G.fixedRow m := by
      calc
        _ = A.P U * (A.P (RowTableBlocks.window m) * G.fixedRow m) := by rw [hW]
        _ = G.fixedRow m := by rw [← mul_assoc, ← hmul, hW]
    change HasSum _ ((A.P U * G.fixedRow m) v) at hs
    rwa [hfix] at hs
  · have hz := FixedRowProjections.fixedBeforeStart p x (floor j) G.moving m (lt_of_not_ge hm)
    change G.fixedRow m = 0 at hz
    rw [hz, zero_apply]
    simp only [map_zero]
    exact hasSum_zero

/-- The Hilbert subspace of a single actual binding component. -/
abbrev component (a : Index) : Submodule ℂ x.H.E := (projection G a).range

private instance componentComplete (a : Index) : CompleteSpace (component G a) :=
  (RowTableSpectrum.closedSubmoduleHilbert _
    (isStarProjection G a).isIdempotentElem.isClosed_range).complete

private theorem sourceOrthogonal : OrthogonalFamily ℂ (fun a => component G a)
    (fun a => (component G a).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro a d h
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change ⟪projection G a u, projection G d v⟫_ℂ = 0
  rw [← (projection G a).adjoint_inner_right,
    show (projection G a).adjoint = projection G a from (isStarProjection G a).isSelfAdjoint.star_eq]
  change ⟪u, (projection G a * projection G d) v⟫_ℂ = 0
  rw [apart G h, zero_apply, inner_zero_right]

private abbrev reconstruct := (sourceOrthogonal G).linearIsometry

private theorem reconstruct_range : (reconstruct G).toLinearMap.range = G.fixed.range := by
  rw [OrthogonalFamily.range_linearIsometry]
  simp only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype]
  let T := (⨆ a, component G a).topologicalClosure
  have hT := Submodule.isClosed_topologicalClosure (⨆ a, component G a)
  have hmem (a : Index) (v : x.H.E) : projection G a v ∈ T :=
    ((le_iSup (component G) a).trans (Submodule.le_topologicalClosure _)) ⟨v, rfl⟩
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun a => ?_)
      (fixedProjection G).isIdempotentElem.isClosed_range
    rintro _ ⟨v, rfl⟩
    have he : G.fixed * projection G a = projection G a := by
      simpa only [star_mul, (fixedProjection G).isSelfAdjoint.star_eq,
        (isStarProjection G a).isSelfAdjoint.star_eq] using congrArg star (projection_fixed G a)
    exact ⟨projection G a v, congrArg (fun P : Op x.H => P v) he⟩
  · rintro _ ⟨v, rfl⟩
    have hstrip (m i : ℕ) : (compressed G).P (stripWindow i) (G.fixedRow m v) ∈ T := by
      rw [← sum_bins G m i v]
      exact T.sum_mem fun k _ => hmem (m, ⟨i, k⟩) v
    have hrow (m : ℕ) : G.fixedRow m v ∈ T := by
      apply hT.mem_of_tendsto (sum_strips G m v)
      exact Eventually.of_forall fun s => T.sum_mem fun i _ => hstrip m i
    apply hT.mem_of_tendsto
      (FixedRowProjections.fixedSum p x (floor j) G.moving (rowsApart G) G.below v)
    exact Eventually.of_forall fun s => T.sum_mem fun m _ => hrow m

/-- The component coordinates of the fixed projection of an ambient vector. -/
def coordinates : x.H.E →L[ℂ] lp (fun a => component G a) 2 :=
  (reconstruct G).toContinuousLinearMap.adjoint.comp G.fixed

private theorem reconstruct_coordinates (v : x.H.E) : reconstruct G (coordinates G v) = G.fixed v := by
  have hv : G.fixed v ∈ (reconstruct G).toLinearMap.range := by
    rw [reconstruct_range]
    exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  change reconstruct G u = G.fixed v at hu
  change reconstruct G ((reconstruct G).toContinuousLinearMap.adjoint (G.fixed v)) = G.fixed v
  rw [← hu]
  have he := DFunLike.congr_fun (reconstruct G).adjoint_comp_self u
  change (reconstruct G).toContinuousLinearMap.adjoint (reconstruct G u) = u at he
  rw [he]

theorem coordinates_apply (v : x.H.E) (a : Index) :
    (coordinates G v a).val = projection G a v := by
  have hs := ((sourceOrthogonal G).hasSum_linearIsometry (coordinates G v)).mapL (projection G a)
  change HasSum (fun d => projection G a (coordinates G v d).val)
    (projection G a (reconstruct G (coordinates G v))) at hs
  rw [reconstruct_coordinates, ← mul_apply_eq_comp, projection_fixed] at hs
  refine HasSum.unique ?_ hs
  have hf : projection G a (coordinates G v a).val = (coordinates G v a).val := by
    obtain ⟨u, hu⟩ := (coordinates G v a).property
    rw [← hu]
    exact congrArg (fun P : Op x.H => P u) (isStarProjection G a).isIdempotentElem
  rw [← hf]
  apply hasSum_single a
  intro d hd
  obtain ⟨u, hu⟩ := (coordinates G v d).property
  rw [← hu]
  exact congrArg (fun P : Op x.H => P u) (apart G hd.symm)

/-- The unordered norm sum over all row, strip and bin indices equals the fixed projection. -/
theorem sum_components (v : x.H.E) : HasSum (fun a => projection G a v) (G.fixed v) := by
  have h := (sourceOrthogonal G).hasSum_linearIsometry (coordinates G v)
  change HasSum (fun a => (coordinates G v a).val) (reconstruct G (coordinates G v)) at h
  simpa only [coordinates_apply, reconstruct_coordinates] using h

variable {K : Hilbert} {V : ∀ a : Index, component G a →ₗᵢ[ℂ] K.E}
  (orthogonal : OrthogonalFamily ℂ (fun a => component G a) V)

/-- Assemble the specified component isometries on the fixed space, extended by zero
on its complement. The orthogonality premise includes separate rows in a common bin. -/
def assemble : Between x.H K :=
  orthogonal.linearIsometry.toContinuousLinearMap.comp (coordinates G)

theorem sum_assemble (v : x.H.E) :
    HasSum (fun a => V a (coordinates G v a)) (assemble G orthogonal v) :=
  orthogonal.hasSum_linearIsometry (coordinates G v)

theorem norm_assemble (v : x.H.E) : ‖assemble G orthogonal v‖ = ‖G.fixed v‖ := by
  change ‖orthogonal.linearIsometry (coordinates G v)‖ = _
  rw [orthogonal.linearIsometry.norm_map, ← reconstruct_coordinates G v, (reconstruct G).norm_map]

/-- The assembled map restricts to the specified isometry on each component. -/
theorem assemble_component (a : Index) (u : component G a) :
    assemble G orthogonal u.val = V a u := by
  have ha : coordinates G u.val a = u := by
    apply Subtype.ext
    rw [coordinates_apply]
    obtain ⟨w, hw⟩ := u.property
    rw [← hw]
    exact congrArg (fun P : Op x.H => P w) (isStarProjection G a).isIdempotentElem
  refine (sum_assemble G orthogonal u.val).unique ?_
  rw [show V a u = V a (coordinates G u.val a) from congrArg (V a) ha.symm]
  apply hasSum_single a
  intro d hd
  have hz : coordinates G u.val d = 0 := by
    apply Subtype.ext
    change (coordinates G u.val d).val = 0
    rw [coordinates_apply]
    obtain ⟨w, hw⟩ := u.property
    rw [← hw]
    change (projection G d * projection G a) w = 0
    rw [apart G hd, zero_apply]
  rw [hz, map_zero]

/-- A global extension agreeing with the isometries on their components agrees with
the assembly on the entire fixed space. -/
theorem assemble_eq_extension (U : Between x.H K)
    (agrees : ∀ a : Index, ∀ u : component G a, U u.val = V a u) (v : x.H.E) :
    assemble G orthogonal v = U (G.fixed v) := by
  have hs := (sum_components G v).mapL U
  refine (sum_assemble G orthogonal v).unique (hs.congr_fun fun a => ?_)
  change V a (coordinates G v a) = U (projection G a v)
  rw [← coordinates_apply G v a, agrees]

/-- The assembled map intertwines every refined compressed-price cut with its
matching destination kinetic cut if each component has the specified destination support. -/
theorem assemble_intertwines_bin (A : Spectrum K)
    (support : ∀ a : Index, ∀ u : component G a, A.P (window a.2) (V a u) = V a u)
    (a : PriceBin) (v : x.H.E) :
    A.P (window a) (assemble G orthogonal v) =
      assemble G orthogonal ((compressed G).P (window a) v) := by
  have hsource (d : Index) : projection G d * (compressed G).P (window a) =
      if a = d.2 then projection G d else 0 := by
    have h := congrArg star (bin_cut_projection G a d)
    have hstar (e : PriceBin) : star ((compressed G).P (window e)) =
        (compressed G).P (window e) := ((compressed G).symm _ (measurable_window e)).star_eq
    by_cases ha : a = d.2 <;>
      simpa only [ha, ite_true, ite_false, star_mul, hstar,
        (isStarProjection G d).isSelfAdjoint.star_eq, star_zero] using h
  refine ((sum_assemble G orthogonal v).mapL (A.P (window a))).unique
    ((sum_assemble G orthogonal ((compressed G).P (window a) v)).congr_fun fun d => ?_)
  change A.P (window a) (V d (coordinates G v d)) =
    V d (coordinates G ((compressed G).P (window a) v) d)
  have hdest : A.P (window a) (V d (coordinates G v d)) =
      (A.P (window a) * A.P (window d.2)) (V d (coordinates G v d)) := by
    rw [mul_apply_eq_comp, support]
  rw [hdest, cut_mul]
  by_cases ha : a = d.2
  · have he : coordinates G ((compressed G).P (window a) v) d = coordinates G v d := by
      apply Subtype.ext
      rw [coordinates_apply, coordinates_apply, ← mul_apply_eq_comp, hsource, ite_eq_left ha]
    rw [he, ite_eq_left ha, support]
  · have hz : coordinates G ((compressed G).P (window a) v) d = 0 := by
      apply Subtype.ext
      change (coordinates G ((compressed G).P (window a) v) d).val = 0
      rw [coordinates_apply, ← mul_apply_eq_comp, hsource, ite_eq_right ha, zero_apply]
    rw [ite_eq_right ha, hz, map_zero, zero_apply]

include orthogonal in
/-- A global extension of the component maps matches refined kinetic bins on the
fixed space, as required by the binding graph transfer. -/
theorem extension_preserves_bin (A : Spectrum K) (U : Between x.H K)
    (agrees : ∀ a : Index, ∀ u : component G a, U u.val = V a u)
    (support : ∀ a : Index, ∀ u : component G a, A.P (window a.2) (V a u) = V a u)
    (a : PriceBin) {v : x.H.E} (hv : G.fixed v = v)
    (hcut : (compressed G).P (window a) v = v) : A.P (window a) (U v) = U v := by
  have h := assemble_intertwines_bin G orthogonal A support a v
  rw [hcut, assemble_eq_extension G orthogonal U agrees v, hv] at h
  exact h

end QG.Scalar.Binding.BindingHeadBins
