import QG.Scalar.Measurements.Stations.Writing.StationWriterRows

/-! Finite writer polynomials with a row and a generator label for each term. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open private stationWriterEntry_sum from QG.Scalar.Measurements.Stations.Writing.StationWriterRows

set_option autoImplicit false

variable {H : Hilbert}

/-- Insert each labelled generator into its chosen idle coordinate and
sum with the given complex coefficients. -/
def stationWriterPolynomial {ι : Type} [Fintype ι] (W : Amp → Op H)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) : Between H (joint H ℕ) :=
  ∑ i, a i • (idleAxis H (r i)).comp (W (f i))

/-- A finite writer with entries in the span of the labelled generators
has a single polynomial expression using labels in `Z`. -/
theorem stationWriterPolynomial_exists (W : Amp → Op H) (Z : Set Amp)
    (T : Between H (joint H ℕ)) (s : Finset ℕ)
    (hT : ∀ i, faceWriterEntry T i ∈ Submodule.span ℂ (W '' Z))
    (hz : ∀ i ∉ s, faceWriterEntry T i = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ),
      (∀ i, f i ∈ Z) ∧ T = stationWriterPolynomial W r f a := by
  let V (p : ℕ × Amp) : Between H (joint H ℕ) := (idleAxis H p.1).comp (W p.2)
  let P : Set (ℕ × Amp) := {p | p.1 ∈ s ∧ p.2 ∈ Z}
  let E := Submodule.span ℂ (V '' P)
  have hRow (i : ℕ) (hi : i ∈ s) : (idleAxis H i).comp (faceWriterEntry T i) ∈ E := by
    let L := (ContinuousLinearMap.compL ℂ H.E H.E (Idle H ℕ) (idleAxis H i)).toLinearMap
    have hL : L '' Submodule.span ℂ (W '' Z) ⊆ E := by
      apply (Submodule.image_span_subset L (W '' Z) E).mpr
      rintro _ ⟨g, hg, rfl⟩
      exact Submodule.subset_span ⟨(i, g), ⟨hi, hg⟩, rfl⟩
    exact hL ⟨faceWriterEntry T i, hT i, rfl⟩
  have hSpan : T ∈ E := by
    rw [stationWriterRows_eq_sum T s hz]
    exact E.sum_mem hRow
  obtain ⟨t, ht, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun (R := ℂ)).mp hSpan
  exact ⟨t, inferInstance, fun i => i.val.1, fun i => i.val.2, a,
    fun i => (ht i.property).2, ha.symm⟩

/-- Every row of a writer polynomial uses only the span of the permitted
generators, including rows outside its finite list of coordinates. -/
theorem stationWriterPolynomial_entry_mem {ι : Type} [Fintype ι] (W : Amp → Op H)
    (Z : Set Amp) (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, f i ∈ Z) (j : ℕ) :
    faceWriterEntry (stationWriterPolynomial W r f a) j ∈ Submodule.span ℂ (W '' Z) := by
  let entry := ContinuousLinearMap.compL ℂ H.E (Idle H ℕ) H.E
    (lp.evalCLM ℂ (fun _ : ℕ => H.E) 2 j)
  change entry (∑ i, a i • (idleAxis H (r i)).comp (W (f i))) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  change faceWriterEntry ((idleAxis H (r i)).comp (W (f i))) j ∈ _
  have hj : faceWriterEntry ((idleAxis H (r i)).comp (W (f i))) j =
      if j = r i then W (f i) else 0 := by
    simpa only [Finset.sum_singleton, Finset.mem_singleton] using
      stationWriterEntry_sum ({r i} : Finset ℕ) (fun _ => W (f i)) j
  rw [hj]
  split_ifs
  · exact Submodule.subset_span ⟨f i, hf i, rfl⟩
  · exact Submodule.zero_mem _

end QG.Scalar.Measurements.Stations
