import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Finite ordered admission for the full occupied list in Volume V. The physical
application requires the ordered old sections at exhaustion in the common offset chart, the
shifted occupied sections and joint spectral cut, and the top-level axes with a uniform
capacity margin. The rapid projection loss on the actual incoming sections and the capacity
bounds for both pulses at all contributing labels are analytic inputs. -/

noncomputable section
open scoped Classical InnerProductSpace
open InnerProductSpace Module QG.ScalarModel Set Submodule

namespace QG.Scalar.Binding.OrderedEntrance

variable {H : Hilbert} {n : ℕ}
variable (S : Submodule ℂ H.E) [S.HasOrthogonalProjection] (raw : Fin n → H.E)

/-- The common spectral cut is applied to every raw column. -/
def projected (i : Fin n) : H.E := S.starProjection (raw i)

/-- The remainder after orthogonal projection off all earlier columns. -/
def residual (i : Fin n) : H.E := gramSchmidt ℂ (projected S raw) i

/-- Positive real normalization, with zero remainders left at zero. -/
def normalized (i : Fin n) : H.E := gramSchmidtNormed ℂ (projected S raw) i

/-- Retained indices inherit the order of the original list. -/
abbrev Retained := {i : Fin n // normalized S raw i ≠ 0}

def column (i : Retained S raw) : H.E := normalized S raw i

def count : ℕ := Fintype.card (Retained S raw)

/-- The projected span of the first `k` raw columns, also at the empty and full prefixes. -/
def prefixSpan (k : ℕ) : Submodule ℂ H.E :=
  span ℂ (projected S raw '' {i : Fin n | i.val < k})

def projectedSpan : Submodule ℂ H.E := span ℂ (range (projected S raw))

theorem prefixSpan_all : prefixSpan S raw n = projectedSpan S raw := by
  simp [prefixSpan, projectedSpan]

theorem orthonormal : Orthonormal ℂ (column S raw) :=
  gramSchmidtNormed_orthonormal' (projected S raw)

theorem count_le : count S raw ≤ n := by
  simpa only [count, Fintype.card_fin] using
    Fintype.card_le_of_injective ((↑) : Retained S raw → Fin n) Subtype.val_injective

/-- The increasing enumeration of surviving original indices. -/
def order : Fin (count S raw) ≃o Retained S raw :=
  Fintype.orderIsoFinOfCardEq _ rfl

private theorem mem_orthogonal_span_of {s : Set H.E} {z : H.E}
    (h : ∀ u ∈ s, ⟪u, z⟫_ℂ = 0) : z ∈ (span ℂ s)ᗮ := by
  have hs : span ℂ s ≤ (ℂ ∙ z)ᗮ :=
    span_le.mpr fun u hu => mem_orthogonal_singleton_iff_inner_left.mpr (h u hu)
  exact (Submodule.mem_orthogonal _ _).mpr fun u hu =>
    mem_orthogonal_singleton_iff_inner_left.mp (hs hu)

theorem residual_orthogonal (i : Fin n) :
    residual S raw i ∈ (prefixSpan S raw i.val)ᗮ := by
  change residual S raw i ∈ (span ℂ (projected S raw '' Iio i))ᗮ
  rw [← span_gramSchmidt_Iio]
  apply mem_orthogonal_span_of
  rintro _ ⟨j, hj, rfl⟩
  exact gramSchmidt_orthogonal ℂ (projected S raw) (ne_of_lt hj)

theorem correction_mem (i : Fin n) :
    projected S raw i - residual S raw i ∈ prefixSpan S raw i.val := by
  change projected S raw i - gramSchmidt ℂ (projected S raw) i ∈
    span ℂ (projected S raw '' Iio i)
  rw [← span_gramSchmidt_Iio, gramSchmidt_def, sub_sub_cancel]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [starProjection_singleton]
  exact Submodule.smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)

/-- A raw column is skipped exactly when its projection is already in the earlier span. -/
theorem skipped_iff (i : Fin n) :
    normalized S raw i = 0 ↔ projected S raw i ∈ prefixSpan S raw i.val := by
  have hzero : normalized S raw i = 0 ↔ residual S raw i = 0 := by
    simp [normalized, residual, gramSchmidtNormed, smul_eq_zero]
  rw [hzero]
  constructor
  · intro hi
    simpa only [hi, sub_zero] using correction_mem S raw i
  · intro hi
    have hm : residual S raw i ∈ prefixSpan S raw i.val := by
      simpa only [sub_sub_cancel] using
        Submodule.sub_mem _ hi (correction_mem S raw i)
    exact inner_self_eq_zero.mp
      (inner_right_of_mem_orthogonal hm (residual_orthogonal S raw i))

/-- Every original prefix and its retained orthonormal columns span the same subspace. -/
theorem span_prefix (k : ℕ) :
    span ℂ (column S raw '' {i : Retained S raw | i.val.val < k}) =
      prefixSpan S raw k := by
  let A := {i : Fin n | i.val < k}
  have hnorm : span ℂ (normalized S raw '' A) = prefixSpan S raw k := by
    change span ℂ (gramSchmidtNormed ℂ (projected S raw) '' A) =
      span ℂ (projected S raw '' A)
    rw [span_gramSchmidtNormed]
    refine span_eq_span (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_)
    · intro i hi
      exact (span_mono <| image_mono <| show Iic i ⊆ A from fun j hj =>
        lt_of_le_of_lt (Fin.le_def.mp hj) hi)
        (gramSchmidt_mem_span ℂ (projected S raw) le_rfl)
    · intro i hi
      exact (span_mono <| image_mono <| show Iic i ⊆ A from fun j hj =>
        lt_of_le_of_lt (Fin.le_def.mp hj) hi)
        (mem_span_gramSchmidt ℂ (projected S raw) le_rfl)
  rw [← hnorm]
  apply span_eq_span
  · rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i.val, hi, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    by_cases hz : normalized S raw i = 0
    · rw [hz]
      exact Submodule.zero_mem _
    · exact subset_span ⟨⟨i, hz⟩, hi, rfl⟩

def prefixCount (k : ℕ) : ℕ := Fintype.card {i : Retained S raw // i.val.val < k}

theorem prefixCount_le (k : ℕ) : prefixCount S raw k ≤ k := by
  let e : {i : Retained S raw // i.val.val < k} → Fin k := fun i => ⟨i.val.val.val, i.prop⟩
  have he : Function.Injective e := by
    intro i j hij
    have hval := congrArg (fun a : Fin k => a.val) hij
    exact Subtype.ext (Subtype.ext (Fin.ext hval))
  simpa only [prefixCount, Fintype.card_fin] using Fintype.card_le_of_injective e he

theorem finrank_prefixSpan (k : ℕ) : finrank ℂ (prefixSpan S raw k) = prefixCount S raw k := by
  let e : {i : Retained S raw // i.val.val < k} → Retained S raw := Subtype.val
  have hr : range (column S raw ∘ e) = column S raw '' {i : Retained S raw | i.val.val < k} := by
    simp [Set.range_comp, e]
  rw [← span_prefix, ← hr]
  exact finrank_span_eq_card ((orthonormal S raw).comp e Subtype.val_injective).linearIndependent

theorem span_columns : span ℂ (range (column S raw)) = projectedSpan S raw := by
  simpa only [show {i : Retained S raw | i.val.val < n} = univ from
    Set.eq_univ_of_forall fun i => i.val.isLt, image_univ, prefixSpan_all] using span_prefix S raw n

theorem finrank_projectedSpan : finrank ℂ (projectedSpan S raw) = count S raw := by
  rw [← span_columns]
  exact finrank_span_eq_card (orthonormal S raw).linearIndependent

/-- Orthogonal projection commutes with taking the span of the entire raw family. -/
theorem map_rawSpan :
    (span ℂ (range raw)).map S.starProjection.toLinearMap = projectedSpan S raw := by
  rw [Submodule.map_span]
  exact congrArg (span ℂ) (Set.range_comp S.starProjection raw).symm

/-- The retained columns as vectors of the projected span. -/
def spanColumn (i : Retained S raw) : projectedSpan S raw :=
  ⟨column S raw i, by
    rw [← span_columns]
    exact subset_span (mem_range_self i)⟩

private theorem spanColumn_spans :
    span ℂ (range (spanColumn S raw)) = ⊤ := by
  let P := projectedSpan S raw
  apply Submodule.map_injective_of_injective P.subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  exact span_columns S raw

/-- The projected span has an orthonormal basis in the prescribed original order. -/
def basis : OrthonormalBasis (Fin (count S raw)) ℂ (projectedSpan S raw) :=
  let P := projectedSpan S raw
  have hon : Orthonormal ℂ (spanColumn S raw) :=
    (P.subtypeₗᵢ.orthonormal_comp_iff (v := spanColumn S raw)).mp (orthonormal S raw)
  let all := OrthonormalBasis.mk hon (spanColumn_spans S raw).ge
  all.reindex (order S raw).symm.toEquiv

theorem basis_apply (j : Fin (count S raw)) :
    basis S raw j = spanColumn S raw (order S raw j) := by
  simp [basis, OrthonormalBasis.reindex_apply]

/-- A common isometry onto the first available ordered axes of a supplied target basis. -/
def encode {K : Hilbert} {d : ℕ} (axes : OrthonormalBasis (Fin d) ℂ K.E)
    (h : count S raw ≤ d) : projectedSpan S raw →ₗᵢ[ℂ] K.E :=
  let b := basis S raw
  let f := b.toBasis.constr ℂ (fun j => axes (Fin.castLE h j))
  f.isometryOfOrthonormal b.orthonormal (by
    have hf : f ∘ b.toBasis = fun j => axes (Fin.castLE h j) := by
      funext j
      exact b.toBasis.constr_basis ℂ _ j
    rw [hf]
    exact axes.orthonormal.comp _ (Fin.castLE_injective h))

theorem encode_basis {K : Hilbert} {d : ℕ} (axes : OrthonormalBasis (Fin d) ℂ K.E)
    (h : count S raw ≤ d) (j : Fin (count S raw)) :
    encode S raw axes h (basis S raw j) = axes (Fin.castLE h j) := by
  exact (basis S raw).toBasis.constr_basis ℂ _ j

/-- The level complement has exactly the dimension left after occupied entrance. -/
theorem encode_spare_dimension {K : Hilbert} {d : ℕ} (axes : OrthonormalBasis (Fin d) ℂ K.E)
    (h : count S raw ≤ d) :
    count S raw + finrank ℂ (encode S raw axes h).rangeᗮ = d := by
  let _ : FiniteDimensional ℂ K.E := Module.Finite.of_basis axes.toBasis
  let f := encode S raw axes h
  have hr : finrank ℂ f.range = count S raw :=
    (LinearEquiv.ofInjective f.toLinearMap f.injective).finrank_eq.symm.trans
      (finrank_projectedSpan S raw)
  have ht : finrank ℂ K.E = d := by rw [Module.finrank_eq_card_basis axes.toBasis, Fintype.card_fin]
  change count S raw + finrank ℂ f.rangeᗮ = d
  rw [← hr, f.range.finrank_add_finrank_orthogonal, ht]

/-- A supplied capacity margin gives that many orthogonal spare axes. -/
theorem encode_spare_at_least {K : Hilbert} {d m : ℕ} (axes : OrthonormalBasis (Fin d) ℂ K.E)
    (h : count S raw + m ≤ d) :
    m ≤ finrank ℂ (encode S raw axes (Nat.le_trans (Nat.le_add_right _ _) h)).rangeᗮ := by
  let capacity := Nat.le_trans (Nat.le_add_right (count S raw) m) h
  exact Nat.le_of_add_le_add_left (h.trans_eq (encode_spare_dimension S raw axes capacity).symm)

theorem projectedSpan_le : projectedSpan S raw ≤ S := by
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact (S.orthogonalProjectionOnto (raw i)).property

/-- Inclusion is isometric on the entire projected occupied span. -/
def inclusion : projectedSpan S raw →ₗᵢ[ℂ] S where
  toLinearMap := Submodule.inclusion (projectedSpan_le S raw)
  norm_map' _ := rfl

theorem inclusion_apply (v : projectedSpan S raw) :
    (inclusion S raw v : H.E) = v := rfl

/-- The isometry leaves this many orthogonal dimensions free in a finite spectral range. -/
theorem spare_dimension [FiniteDimensional ℂ S] :
    count S raw + finrank ℂ (S ⊓ (projectedSpan S raw)ᗮ : Submodule ℂ H.E) =
      finrank ℂ S := by
  rw [← finrank_projectedSpan]
  rw [inf_comm S]
  exact Submodule.finrank_add_inf_finrank_orthogonal (projectedSpan_le S raw)

theorem spare_at_least [FiniteDimensional ℂ S] {m : ℕ}
    (h : count S raw + m ≤ finrank ℂ S) :
    m ≤ finrank ℂ (S ⊓ (projectedSpan S raw)ᗮ : Submodule ℂ H.E) := by
  rw [← spare_dimension S raw] at h
  exact Nat.le_of_add_le_add_left h

/-- An old orthogonal prefix fixed by the spectral cut has its remainders unchanged. -/
theorem residual_eq_old {k : ℕ} {i : Fin n} (hi : i.val < k)
    (hfix : ∀ j : Fin n, j.val < k → raw j ∈ S)
    (horth : ∀ j l : Fin n, j.val < k → l.val < k → j ≠ l → ⟪raw j, raw l⟫_ℂ = 0) :
    residual S raw i = raw i := by
  have hproj : projected S raw i = raw i := S.starProjection_eq_self_iff.mpr (hfix i hi)
  have hperp : projected S raw i ∈ (prefixSpan S raw i.val)ᗮ := by
    unfold prefixSpan
    apply mem_orthogonal_span_of
    rintro _ ⟨j, hj, rfl⟩
    change j.val < i.val at hj
    have hj' := hj.trans hi
    have hjproj : projected S raw j = raw j := S.starProjection_eq_self_iff.mpr (hfix j hj')
    rw [hproj, hjproj]
    exact horth j i hj' hi (fun h => (ne_of_lt hj) (congrArg Fin.val h))
  have hc := (prefixSpan S raw i.val)ᗮ |>.sub_mem hperp (residual_orthogonal S raw i)
  have heq := inner_self_eq_zero.mp
    (inner_right_of_mem_orthogonal (correction_mem S raw i) hc)
  exact (sub_eq_zero.mp heq).symm.trans hproj

/-- An old orthogonal unit column retains its prescribed phase exactly. -/
theorem normalized_eq_old {k : ℕ} {i : Fin n} (hi : i.val < k)
    (hfix : ∀ j : Fin n, j.val < k → raw j ∈ S)
    (horth : ∀ j l : Fin n, j.val < k → l.val < k → j ≠ l → ⟪raw j, raw l⟫_ℂ = 0)
    (hunit : ‖raw i‖ = 1) :
    normalized S raw i = raw i := by
  change (‖residual S raw i‖ : ℂ)⁻¹ • residual S raw i = raw i
  rw [residual_eq_old S raw hi hfix horth, hunit]
  simp

end QG.Scalar.Binding.OrderedEntrance
