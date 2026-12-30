import QG.Scalar.Geometry.Normalization.AdaptedBasis
import QG.Boson.Basis

/-! An adapted white basis for the finite span of the reset translation directions. -/

noncomputable section
open Set Submodule
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private concatenate prunePrefixes from QG.Scalar.Geometry.Normalization.AdaptedBasis

private theorem resetSpan_exact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (basis : HilbertBasis ℕ ℝ E) (K : Submodule ℝ E)
    [FiniteDimensional ℝ K] : ∃ (b : HilbertBasis ℕ ℝ E) (m : ℕ), span ℝ (b '' Iio m) = K := by
  let V (n : ℕ) := K ⊔ span ℝ (basis '' Iio n)
  have hmon : Monotone V := fun _ _ hij =>
    sup_le_sup_left (span_mono (image_mono (Iio_subset_Iio hij))) K
  have hfin (n : ℕ) : FiniteDimensional ℝ (V n) := by
    let : FiniteDimensional ℝ (span ℝ (basis '' Iio n)) :=
      FiniteDimensional.span_of_finite _ ((finite_Iio n).image _)
    exact Submodule.finiteDimensional_sup _ _
  obtain ⟨f, k, _, hf⟩ := concatenate V hmon hfin
  have hd : Dense (span ℝ (range f) : Set E) := by
    apply dense_iff_topologicalClosure_eq_top.mpr
    rw [topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    apply basis.repr.injective
    ext i
    rw [basis.repr_apply_apply, map_zero]
    apply (Submodule.mem_orthogonal _ _).mp hv
    have hi : basis i ∈ V (i + 1) :=
      (show span ℝ (basis '' Iio (i + 1)) ≤ V (i + 1) from le_sup_right)
        (subset_span ⟨i, Nat.lt_succ_self i, rfl⟩)
    rw [← hf] at hi
    exact span_mono (image_subset_range _ _) hi
  obtain ⟨b, _, _, h⟩ := prunePrefixes basis basis.orthonormal.linearIndependent f hd
  obtain ⟨m, _, hm⟩ := h (k 0)
  refine ⟨b, m, hm.trans ((hf 0).trans ?_)⟩
  simp [V]

/-- The initial white modes span exactly the requested finite subspace. -/
theorem resetWhiteSpan_exact (K : Submodule ℝ realFrameSpace) (hK : FiniteDimensional ℝ K) :
    ∃ (b : WhiteBasis) (m : ℕ), span ℝ (b '' Iio m) = K :=
  @resetSpan_exact realFrameSpace _ _ _ whiteBasis K hK

/-- A single initial segment contains any given finite set of white
directions, including dependent or zero directions. -/
theorem resetWhiteSpan_exists {ι : Type*} [Finite ι] (u : ι → realFrameSpace) :
    ∃ (b : WhiteBasis) (m : ℕ), ∀ i, u i ∈ span ℝ (b '' Iio m) := by
  let S := span ℝ (range u)
  have hS : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite _ (finite_range u)
  obtain ⟨b, m, hm⟩ := resetWhiteSpan_exact S hS
  exact ⟨b, m, fun i => hm.symm ▸ subset_span (mem_range_self i)⟩

private theorem readout_on_basis (b : WhiteBasis) (n j : ℕ) (i : Fin n) :
    readout b n (b j) i = if i.val = j then 1 else 0 :=
  (orthonormal_iff_ite.mp b.orthonormal) i.val j

private theorem project_on_basis (b : WhiteBasis) {n j : ℕ} (hj : j < n) :
    project b n (b j) = b j := by
  rw [project, assemble]
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
  · rw [readout_on_basis, ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [readout_on_basis, ite_eq_right (fun he => hi (Fin.ext he)), zero_smul]
  · simp

/-- Larger Gaussian cylinders recover a direction exactly and have no
coordinates beyond the selected prefix. -/
theorem resetWhiteSpan_project (b : WhiteBasis) {m n : ℕ} (hmn : m ≤ n)
    {d : realFrameSpace} (hd : d ∈ span ℝ (b '' Iio m)) :
    project b n d = d ∧ ∀ i : Fin n, m ≤ i.val → readout b n d i = 0 := by
  let E := span ℝ (b '' Iio m)
  have hadd (a d : realFrameSpace) : readout b n (a+d) = readout b n a + readout b n d := by
    funext i
    exact inner_add_right _ _ _
  have hsmul (t : ℝ) (d : realFrameSpace) :
      readout b n (t • d) = t • readout b n d := by
    funext i
    change ⟪b i.val,t • d⟫_ℝ = t * ⟪b i.val,d⟫_ℝ
    exact real_inner_smul_right (b i.val) d t
  have hpAdd (a d : realFrameSpace) : project b n (a+d) = project b n a + project b n d := by
    unfold project
    rw [hadd, assemble_add]
  have hpSmul (t : ℝ) (d : realFrameSpace) : project b n (t • d) = t • project b n d := by
    unfold project
    rw [hsmul]
    simp only [assemble, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨j,hj,rfl⟩ := hd
    exact ⟨project_on_basis b (hj.trans_le hmn), fun i hi => by
      rw [readout_on_basis, ite_eq_right (ne_of_gt (hj.trans_le hi))]⟩
  | zero =>
    exact ⟨by simp [project, readout, assemble], fun _ _ => by simp [readout]⟩
  | add a d _ _ ha hd =>
    refine ⟨by rw [hpAdd, ha.1, hd.1], fun i hi => ?_⟩
    rw [hadd, Pi.add_apply, ha.2 i hi, hd.2 i hi, add_zero]
  | smul t d _ hd =>
    refine ⟨by rw [hpSmul, hd.1], fun i hi => ?_⟩
    rw [hsmul, Pi.smul_apply, hd.2 i hi, smul_zero]

end QG.Scalar.Laboratory
