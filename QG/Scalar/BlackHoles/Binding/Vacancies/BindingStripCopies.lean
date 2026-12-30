import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

/-! Finite assembly of the physical copies of one assigned strip. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Binding.BindingStripCopies

open private strip_project from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private sourceOrthogonal from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (m i : ℕ)

/-- The actual compressed-price strip within one fixed row. -/
abbrev strip : Submodule ℂ x.H.E := (BindingChainAssembly.stripProjection G m i).range

private abbrev index (k : Fin (BindingMesh.count i)) : BindingHeadBins.Index := (m, ⟨i, k⟩)

/-- The actual refined component of this strip. -/
abbrev bin (k : Fin (BindingMesh.count i)) : Submodule ℂ x.H.E :=
  BindingHeadBins.component G (index m i k)

private abbrev binProjection (k : Fin (BindingMesh.count i)) : Op x.H :=
  BindingHeadBins.projection G (index m i k)

/-- Project an ambient vector into its actual refined component. -/
def binVector (k : Fin (BindingMesh.count i)) : x.H.E →ₗ[ℂ] bin G m i k :=
  LinearMap.codRestrict _ (binProjection G m i k).toLinearMap (fun v => ⟨v, rfl⟩)

@[simp] theorem binVector_val (k : Fin (BindingMesh.count i)) (v : x.H.E) :
    (binVector G m i k v).val = BindingHeadBins.projection G (m, ⟨i, k⟩) v := rfl

private theorem index_injective : Function.Injective (index m i) := by
  intro k l h
  exact Fin.ext (congrArg (fun a : BindingHeadBins.Index => a.2.2.val) h)

private theorem sum_projection (v : x.H.E) :
    (∑ k, binProjection G m i k v) = BindingChainAssembly.stripProjection G m i v :=
  BindingHeadBins.sum_bins G m i v

private theorem binVector_self (k : Fin (BindingMesh.count i)) (u : bin G m i k) :
    binVector G m i k u.val = u := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := u.property
  change binProjection G m i k u.val = u.val
  rw [← hv]
  exact congrArg (fun P : Op x.H => P v) (BindingHeadBins.isStarProjection G (index m i k)).isIdempotentElem

private theorem binVector_zero {k l : Fin (BindingMesh.count i)} (h : l ≠ k) (u : bin G m i k) :
    binVector G m i l u.val = 0 := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := u.property
  change binProjection G m i l u.val = 0
  rw [← hv]
  exact congrArg (fun P : Op x.H => P v) (BindingHeadBins.apart G ((index_injective m i).ne h))

private theorem bin_le_strip (k : Fin (BindingMesh.count i)) : bin G m i k ≤ strip G m i := by
  intro v hv
  let u : bin G m i k := ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change BindingChainAssembly.stripProjection G m i u.val = u.val
  rw [← sum_projection, Finset.sum_eq_single k]
  · exact congrArg Subtype.val (binVector_self G m i k u)
  · intro l _ h
    exact congrArg Subtype.val (binVector_zero G m i h u)
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Include a refined component into the actual strip without changing its ambient vector. -/
def includeBin (k : Fin (BindingMesh.count i)) : bin G m i k →ₗᵢ[ℂ] strip G m i where
  toLinearMap := Submodule.inclusion (bin_le_strip G m i k)
  norm_map' _ := rfl

@[simp] theorem includeBin_val (k : Fin (BindingMesh.count i)) (u : bin G m i k) :
    (includeBin G m i k u).val = u.val := rfl

/-- The ambient projections onto the refined components reconstruct every strip vector. -/
theorem sum_binVector (u : strip G m i) : (∑ k, (binVector G m i k u.val).val) = u.val := by
  change (∑ k, binProjection G m i k u.val) = u.val
  rw [sum_projection]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact congrArg (fun P : Op x.H => P v) (strip_project (G := G) m i).isIdempotentElem

variable {K : Hilbert} {V : ∀ k, bin G m i k →ₗᵢ[ℂ] K.E}
  (orthogonal : OrthogonalFamily ℂ (fun k => bin G m i k) V)

/-- The physical strip copy is the finite sum of its orthogonal bin copies. -/
def assemble : strip G m i →ₗᵢ[ℂ] K.E where
  toLinearMap := ∑ k, (V k).toLinearMap.comp ((binVector G m i k).domRestrict (strip G m i))
  norm_map' u := by
    change ‖(∑ k, (V k).toLinearMap.comp ((binVector G m i k).domRestrict (strip G m i))) u‖ = ‖u‖
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearMap.domRestrict_apply]
    rw [← abs_norm (∑ k, V k (binVector G m i k u.val)), ← abs_norm u,
      ← sq_eq_sq_iff_abs_eq_abs]
    have h := (sourceOrthogonal G).comp (index_injective m i)
    calc
      _ = ∑ k, ‖binVector G m i k u.val‖ ^ 2 := orthogonal.norm_sum _ _
      _ = ‖(∑ k, (binVector G m i k u.val).val)‖ ^ 2 := (h.norm_sum _ _).symm
      _ = ‖u‖ ^ 2 := by rw [sum_binVector]; rfl

/-- The strip copy evaluated on a source vector is a finite sum over its refined bins. -/
theorem assemble_apply (u : strip G m i) :
    assemble G m i orthogonal u = ∑ k, V k (binVector G m i k u.val) := by
  exact LinearMap.sum_apply _ _ _

/-- The strip copy restricts to the specified physical copy on each refined component. -/
theorem assemble_includeBin (k : Fin (BindingMesh.count i)) (u : bin G m i k) :
    assemble G m i orthogonal (includeBin G m i k u) = V k u := by
  rw [assemble_apply, includeBin_val, Finset.sum_eq_single k]
  · rw [binVector_self]
  · intro l _ h
    rw [binVector_zero G m i h u, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Covariance of each bin copy gives covariance of the whole strip. The destination
map is additive, which also permits a conjugate-linear mate. -/
theorem assemble_intertwines (R : strip G m i → strip G m i)
    (Rbin : ∀ k, bin G m i k → bin G m i k) (T : K.E →+ K.E)
    (source : ∀ k u, binVector G m i k (R u).val = Rbin k (binVector G m i k u.val))
    (intertwines : ∀ k u, T (V k u) = V k (Rbin k u)) (u : strip G m i) :
    T (assemble G m i orthogonal u) = assemble G m i orthogonal (R u) := by
  rw [assemble_apply, assemble_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [source, intertwines]

private theorem strip_commutes (R : x.H.E →+ x.H.E)
    (commutes : ∀ k, Function.Commute (BindingHeadBins.projection G (m, ⟨i, k⟩)) R) :
    Function.Commute (BindingChainAssembly.stripProjection G m i) R := by
  intro v
  rw [← sum_projection, ← sum_projection, map_sum]
  exact Finset.sum_congr rfl fun k _ => commutes k v

/-- An ambient additive action commuting with all the bin projections restricts to
an additive action on the actual assigned strip. -/
def restrictAction (R : x.H.E →+ x.H.E)
    (commutes : ∀ k, Function.Commute (BindingHeadBins.projection G (m, ⟨i, k⟩)) R) :
    strip G m i →+ strip G m i where
  toFun u := ⟨R u.val, by
    obtain ⟨v, hv⟩ := u.property
    exact ⟨R v, (strip_commutes G m i R commutes v).trans (congrArg R hv)⟩⟩
  map_zero' := Subtype.ext (map_zero R)
  map_add' u v := Subtype.ext (map_add R u.val v.val)

@[simp] theorem restrictAction_val (R : x.H.E →+ x.H.E)
    (commutes : ∀ k, Function.Commute (BindingHeadBins.projection G (m, ⟨i, k⟩)) R)
    (u : strip G m i) : (restrictAction G m i R commutes u).val = R u.val := rfl

/-- When the source action comes from the ambient space, bin projection commutation
supplies the required covariance of the component coordinates. -/
theorem assemble_intertwines_ambient (R : x.H.E →+ x.H.E) (T : K.E →+ K.E)
    (commutes : ∀ k, Function.Commute (BindingHeadBins.projection G (m, ⟨i, k⟩)) R)
    (intertwines : ∀ k (u : bin G m i k), T (V k u) = V k (binVector G m i k (R u.val)))
    (u : strip G m i) :
    T (assemble G m i orthogonal u) = assemble G m i orthogonal (restrictAction G m i R commutes u) := by
  refine assemble_intertwines G m i orthogonal _ _ T ?_ intertwines u
  intro k v
  apply Subtype.ext
  change binProjection G m i k (R v.val) = binProjection G m i k (R (binProjection G m i k v.val))
  rw [← commutes k v.val]
  exact congrArg (fun P : Op x.H => P (R v.val))
    (BindingHeadBins.isStarProjection G (index m i k)).isIdempotentElem.symm

end QG.Scalar.Binding.BindingStripCopies
