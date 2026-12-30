import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberLowering

/-! Weighted copied annihilators on their actual finite energy cut. Their
collective bound depends on the energy cutoff, with no factor for the number
of copied modes or their minimum energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition

variable {K : Hilbert} {ι : Type} [Fintype ι]

def faceAuxiliaryStep (i : ι) : ι → ℕ := fun j => if j = i then 1 else 0

def faceAuxiliaryLabel (w : ι → ℝ) (a : ι → ℕ) : ℝ :=
  ∑ j, w j * (a j : ℝ)

private theorem faceAuxiliaryLabel_step (w : ι → ℝ) (a : ι → ℕ) (i : ι) :
    faceAuxiliaryLabel w (a + faceAuxiliaryStep i) = faceAuxiliaryLabel w a + w i := by
  classical
  simp only [faceAuxiliaryLabel, faceAuxiliaryStep, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def faceAuxiliaryLowerWeight (x : ℝ) : ℝ := (1 + (Real.sqrt x)⁻¹)⁻¹

private theorem faceAuxiliaryLowerWeight_sq (x : ℝ) (hx : 0 < x) :
    (faceAuxiliaryLowerWeight x) ^ 2 ≤ x := by
  have hs := Real.sqrt_pos.2 hx
  have hscale : faceAuxiliaryLowerWeight x ≤ Real.sqrt x := by
    unfold faceAuxiliaryLowerWeight
    apply (inv_le_iff_one_le_mul₀ (by positivity)).2
    rw [mul_add, mul_one, mul_inv_cancel₀ hs.ne']
    exact le_add_of_nonneg_left hs.le
  have hWeight : 0 ≤ faceAuxiliaryLowerWeight x := by
    unfold faceAuxiliaryLowerWeight
    positivity
  exact (pow_le_pow_left₀ hWeight hscale 2).trans_eq (Real.sq_sqrt hx.le)

private theorem faceAuxiliaryCut_finite (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) :
    {a : ι → ℕ | faceAuxiliaryLabel w a ≤ D}.Finite := by
  classical
  have h (i : ι) : ∃ n : ℕ, D / w i ≤ n := exists_nat_ge _
  choose L hL using h
  let f (i : ι) := Finset.range (L i + 1)
  have hFin : {a : ι → ℕ | ∀ i, a i ∈ f i}.Finite :=
    Set.Finite.pi' (fun i => (f i).finite_toSet)
  apply hFin.subset
  intro a ha i
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans ?_ (hL i)
  refine (le_div_iff₀ (hw i)).mpr ?_
  rw [mul_comm]
  exact (Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _))
    (Finset.mem_univ i)).trans ha

private def faceAuxiliaryLowerIndex (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (i : ι) :
    Finset (ι → ℕ) :=
  (faceAuxiliaryCut_finite w hw D).toFinset.filter
    (fun a => faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D)

private theorem faceAuxiliaryLowerIndex_mem (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ) (i : ι) (a : ι → ℕ) :
    a ∈ faceAuxiliaryLowerIndex w hw D i ↔ faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D := by
  rw [faceAuxiliaryLowerIndex, Finset.mem_filter, Set.Finite.mem_toFinset]
  change faceAuxiliaryLabel w a ≤ D ∧ _ ↔ _
  exact and_iff_right_of_imp (fun h =>
    (le_add_of_nonneg_right (hw i).le).trans (faceAuxiliaryLabel_step w a i ▸ h))

def faceAuxiliaryLowerCoeff (w : ι → ℝ) (i : ι) (a : ι → ℕ) : ℂ :=
  ((faceAuxiliaryLowerWeight (w i) * Real.sqrt (a i + 1 : ℝ) : ℝ) : ℂ)

/-- The ordinary weighted lowering operator with an input energy cut.
The cut is inclusive and the formula uses the physical occupation energy. -/
def faceAuxiliaryLower (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (i : ι) : Op K :=
  ∑ a ∈ faceAuxiliaryLowerIndex w hw D i, faceAuxiliaryLowerCoeff w i a •
    InnerProductSpace.rankOne ℂ (b a) (b (a + faceAuxiliaryStep i))

theorem faceAuxiliaryLower_coeff (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (i : ι) (v : K.E) (a : ι → ℕ) :
    b.repr (faceAuxiliaryLower b w hw D i v) a =
      if faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D then
        faceAuxiliaryLowerCoeff w i a * b.repr v (a + faceAuxiliaryStep i) else 0 := by
  classical
  rw [b.repr_apply_apply]
  simp only [faceAuxiliaryLower, sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_sum, inner_smul_right]
  by_cases ha : faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D
  · rw [ite_eq_left ha, Finset.sum_eq_single_of_mem a ((faceAuxiliaryLowerIndex_mem w hw D i a).mpr ha)]
    · rw [← b.repr_apply_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 a]
      simp
    · intro j _ hj
      simp [b.orthonormal.2 (Ne.symm hj)]
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : a ≠ j := fun he => ha ((faceAuxiliaryLowerIndex_mem w hw D i a).mp (he ▸ hj))
    simp [b.orthonormal.2 hne]

omit [Fintype ι] in
private theorem faceAuxiliaryBasis_norm_sq (b : HilbertBasis (ι → ℕ) ℂ K.E) (v : K.E) :
    ‖v‖ ^ 2 = ∑' a, ‖b.repr v a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr v)
  simpa only [LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] using h

private theorem faceAuxiliaryLower_norm_sq (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (i : ι) (v : K.E) :
    ‖faceAuxiliaryLower b w hw D i v‖ ^ 2 ≤
      ∑ a ∈ (faceAuxiliaryCut_finite w hw D).toFinset,
        (faceAuxiliaryLowerWeight (w i)) ^ 2 * (a i : ℝ) * ‖b.repr v a‖ ^ 2 := by
  rw [faceAuxiliaryBasis_norm_sq b]
  let s := faceAuxiliaryLowerIndex w hw D i
  let r := (faceAuxiliaryCut_finite w hw D).toFinset
  let g (a : ι → ℕ) := (faceAuxiliaryLowerWeight (w i)) ^ 2 * (a i : ℝ) * ‖b.repr v a‖ ^ 2
  have hSum : ∑' a, ‖b.repr (faceAuxiliaryLower b w hw D i v) a‖ ^ 2 =
      ∑ a ∈ s, ‖b.repr (faceAuxiliaryLower b w hw D i v) a‖ ^ 2 := by
    apply tsum_eq_sum
    intro a ha
    rw [faceAuxiliaryLower_coeff, ite_eq_right (fun h => ha ((faceAuxiliaryLowerIndex_mem w hw D i a).mpr h))]
    simp
  rw [hSum]
  calc
    _ = ∑ a ∈ s, g (a + faceAuxiliaryStep i) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [faceAuxiliaryLower_coeff, ite_eq_left ((faceAuxiliaryLowerIndex_mem w hw D i a).mp ha)]
      simp only [faceAuxiliaryLowerCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (a i : ℝ) + 1), g, Pi.add_apply,
        faceAuxiliaryStep, ite_true, Nat.cast_add, Nat.cast_one]
    _ = ∑ a ∈ s.image (fun a => a + faceAuxiliaryStep i), g a := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact (faceAuxiliaryCut_finite w hw D).mem_toFinset.mpr
          ((faceAuxiliaryLowerIndex_mem w hw D i j).mp hj)
      · intro a _ _
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem faceAuxiliaryLower_column_bound (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {D : ℝ} (hD : 0 ≤ D) (v : K.E) :
    ∑ i, ‖faceAuxiliaryLower b w hw D i v‖ ^ 2 ≤ D * ‖v‖ ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ a ∈ (faceAuxiliaryCut_finite w hw D).toFinset,
        (faceAuxiliaryLowerWeight (w i)) ^ 2 * (a i : ℝ) * ‖b.repr v a‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => faceAuxiliaryLower_norm_sq b w hw D i v
    _ = ∑ a ∈ (faceAuxiliaryCut_finite w hw D).toFinset,
        (∑ i, (faceAuxiliaryLowerWeight (w i)) ^ 2 * (a i : ℝ)) * ‖b.repr v a‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ a ∈ (faceAuxiliaryCut_finite w hw D).toFinset, D * ‖b.repr v a‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply le_trans _ ((faceAuxiliaryCut_finite w hw D).mem_toFinset.mp ha)
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (faceAuxiliaryLowerWeight_sq (w i) (hw i)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, faceAuxiliaryBasis_norm_sq b v]
      apply mul_le_mul_of_nonneg_left _ hD
      have hsum := lp.memℓp (b.repr v)
      exact (by
        have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hsum
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h :
        Summable fun a => ‖b.repr v a‖ ^ 2).sum_le_tsum _ (fun _ _ => sq_nonneg _)


private theorem faceAuxiliaryLower_adjoint_eq (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (E : ℝ) (i : ι) :
    (faceAuxiliaryLower b w hw E i).adjoint =
      ∑ a ∈ faceAuxiliaryLowerIndex w hw E i, faceAuxiliaryLowerCoeff w i a •
        InnerProductSpace.rankOne ℂ (b (a + faceAuxiliaryStep i)) (b a) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, faceAuxiliaryLower, star_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [star_smul, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  simp only [faceAuxiliaryLowerCoeff, Complex.star_def, Complex.conj_ofReal]

theorem faceAuxiliaryLower_adjoint_coeff (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (E : ℝ) (i : ι) (v : K.E) (a : ι → ℕ) :
    b.repr ((faceAuxiliaryLower b w hw E i).adjoint v) (a + faceAuxiliaryStep i) =
      if faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ E then
        faceAuxiliaryLowerCoeff w i a * b.repr v a else 0 := by
  classical
  rw [faceAuxiliaryLower_adjoint_eq, b.repr_apply_apply]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
  by_cases ha : faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ E
  · rw [ite_eq_left ha, Finset.sum_eq_single_of_mem a ((faceAuxiliaryLowerIndex_mem w hw E i a).mpr ha)]
    · rw [← b.repr_apply_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simp
    · intro j _ hj
      have hne : a + faceAuxiliaryStep i ≠ j + faceAuxiliaryStep i :=
        fun he => hj (add_right_cancel he).symm
      simp [b.orthonormal.2 hne]
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : a + faceAuxiliaryStep i ≠ j + faceAuxiliaryStep i :=
      fun he => ha ((faceAuxiliaryLowerIndex_mem w hw E i a).mp ((add_right_cancel he).symm ▸ hj))
    simp [b.orthonormal.2 hne]

theorem faceAuxiliaryLower_adjoint_coeff_zero (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (E : ℝ) (i : ι) (v : K.E) (a : ι → ℕ)
    (ha : a i = 0) : b.repr ((faceAuxiliaryLower b w hw E i).adjoint v) a = 0 := by
  rw [faceAuxiliaryLower_adjoint_eq, b.repr_apply_apply]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
  apply Finset.sum_eq_zero
  intro j _
  have hne : a ≠ j + faceAuxiliaryStep i := by
    intro h
    have hi := congrFun h i
    simp only [ha, faceAuxiliaryStep, Pi.add_apply, ite_true] at hi
    omega
  simp [b.orthonormal.2 hne]

/-- The enlarged lowering cut yields the creation coefficient on every
input in the original auxiliary cut. The zero coordinate is covered by
`faceAuxiliaryLower_adjoint_coeff_zero`. -/
theorem faceAuxiliaryCreation_cut_coeff (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (D R : ℝ) (i : ι) (hi : w i ≤ R)
    (v : K.E) (hv : ∀ a, D < faceAuxiliaryLabel w a → b.repr v a = 0) (a : ι → ℕ) :
    b.repr ((faceAuxiliaryLower b w hw (D + R) i).adjoint v) (a + faceAuxiliaryStep i) =
      faceAuxiliaryLowerCoeff w i a * b.repr v a := by
  rw [faceAuxiliaryLower_adjoint_coeff]
  by_cases ha : faceAuxiliaryLabel w (a + faceAuxiliaryStep i) ≤ D + R
  · rw [ite_eq_left ha]
  · have hh : D < faceAuxiliaryLabel w a := by
      by_contra! hf
      exact ha ((faceAuxiliaryLabel_step w a i).trans_le (add_le_add hf hi))
    simp [ha, hv a hh]

end QG.Scalar.Laboratory
