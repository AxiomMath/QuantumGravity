import QG.Oscillator.BandFloor
import QG.Spectral.PowerComparison

/-! Real scalar translations of the occupation matrix and its operator graph. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Oscillator
open ScalarModel Spectral Recognition

variable {n w : ℕ} {T V : Entries n} {i j : Occupation n}

def translateEntries (T : Entries n) (t : ℝ) : Entries n :=
  T + diagEntry (fun _ => t)

theorem translateEntries_ne (T : Entries n) (t : ℝ) (hij : i ≠ j) :
    translateEntries T t i j = T i j := by
  simp [translateEntries, diagEntry_ne _ hij]

@[simp] theorem translateEntries_self (T : Entries n) (t : ℝ) (j : Occupation n) :
    translateEntries T t j j = T j j + (t : ℂ) := by
  simp [translateEntries]

@[simp] theorem translateEntries_cancel (T : Entries n) (t : ℝ) :
    translateEntries (translateEntries T t) (-t) = T := by
  funext i j
  by_cases hij : i = j
  · subst i
    simp [add_assoc]
  · rw [translateEntries_ne _ _ hij, translateEntries_ne _ _ hij]

theorem translateEntries_sub (T V : Entries n) (t : ℝ) (i j : Occupation n) :
    translateEntries T t i j - translateEntries V t i j = T i j - V i j := by
  by_cases hij : i = j
  · subst i
    simp
  · rw [translateEntries_ne _ _ hij, translateEntries_ne _ _ hij]

theorem translateEntries_hermitian (t : ℝ) (hT : ∀ i j, conj (T i j) = T j i) :
    ∀ i j, conj (translateEntries T t i j) = translateEntries T t j i := by
  intro i j
  by_cases hij : i = j
  · subst i
    rw [translateEntries_self, map_add, hT, Complex.conj_ofReal]
  · rw [translateEntries_ne _ _ hij, translateEntries_ne _ _ (Ne.symm hij), hT]

theorem translateEntries_shift (t : ℝ) (hT : ∀ i j, T i j ≠ 0 → Shift w i j) :
    ∀ i j, translateEntries T t i j ≠ 0 → Shift w i j := by
  intro i j h
  by_cases hij : i = j
  · subst i
    exact Shift.refl j w
  · exact hT i j (by rwa [translateEntries_ne _ _ hij] at h)

theorem translateEntries_bound (t : ℝ) {C : ℝ} {d : Occupation n → ℝ}
    (hT : ∀ i j, ‖T i j‖ ≤ C * d j) (hd : ∀ j, 1 ≤ d j) :
    ∀ i j, ‖translateEntries T t i j‖ ≤ (C + |t|) * d j := by
  intro i j
  have hdiag : ‖diagEntry (fun _ : Occupation n => t) i j‖ ≤ |t| := by
    by_cases hij : i = j
    · subst i
      rw [diagEntry_self, Complex.norm_real, Real.norm_eq_abs]
    · rw [diagEntry_ne _ hij, norm_zero]
      exact abs_nonneg _
  unfold translateEntries
  simp only [Pi.add_apply]
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hT i j)
    (hdiag.trans (le_mul_of_one_le_right (abs_nonneg _) (hd j))))

theorem finiteMatrixForm_translateEntries_re (s : Finset (Occupation n)) (T : Entries n)
    (t : ℝ) (u : Occupation n → ℂ) :
    (finiteMatrixForm s (translateEntries T t) u u).re =
      (finiteMatrixForm s T u u).re + t * ∑ j ∈ s, ‖u j‖ ^ 2 := by
  have h : finiteMatrixForm s (translateEntries T t) u u =
      finiteMatrixForm s T u u + finiteMatrixForm s (diagEntry fun _ => t) u u := by
    simp only [translateEntries, finiteMatrixForm, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  rw [h, Complex.add_re, finiteMatrixForm_diagEntry_re, Finset.mul_sum]

variable {H : Hilbert} {A : Spectrum H} {b : HilbertBasis (Occupation n) ℂ H.E}

theorem translateEntries_columns (t : ℝ) (h : MatrixColumns A.operator b T) :
    MatrixColumns (addSpectrum A t).operator b (translateEntries T t) := by
  intro j
  obtain ⟨y, hy, hcoord⟩ := h j
  refine ⟨y + t • b j, (addSpectrumGraph A t _ _).mpr hy, fun i => ?_⟩
  rw [← Complex.coe_smul, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord, b.repr_self, lp.single_apply]
  by_cases hij : i = j
  · subst i
    rw [translateEntries_self]
    simp
  · rw [translateEntries_ne _ _ hij]
    simp [hij]

/-- A real scalar shift preserves the original operator graph core. -/
theorem addSpectrum_core (t : ℝ) {D : Set H.E} (h : IsGraphCore A.operator D) :
    IsGraphCore (addSpectrum A t).operator D := by
  intro x y
  constructor
  · intro hxy
    have hxy' : Graph A.operator x (y - t • x) :=
      (addSpectrumGraph A t x _).mp (by rwa [sub_add_cancel])
    obtain ⟨a, c, hac, ha, hc⟩ := h.approximate hxy'
    have hl := ha.prodMk_nhds (hc.add (ha.const_smul t))
    rw [sub_add_cancel] at hl
    exact mem_closure_of_tendsto hl (Eventually.of_forall fun k =>
      ⟨(hac k).1, (addSpectrumGraph A t _ _).mpr (hac k).2⟩)
  · exact fun hxy => graphMem.mpr (closure_minimal
      (t := ((addSpectrum A t).operator.graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (multClosed (addSpectrum A t) freqMeas) hxy)

end QG.Oscillator
