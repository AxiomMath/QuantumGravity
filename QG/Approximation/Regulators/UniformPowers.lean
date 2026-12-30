import QG.Approximation.Regulators.WeightRange
import QG.Approximation.Regulators.ControlledModel

/-! Uniform graph powers are obtained before choosing μ or the divided errors. The lower comparison uses the varying coercive weight. The upper one spends a fixed polynomial number order. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n g s w u : ℕ} {c C G L hbar : ℝ}
    {b : HilbertBasis (Occupation n) ℂ H.E} {A : Spectrum H} {T : Entries n}
    {O : ScalarModel.Oscillator H hbar g s}

theorem number_variation {i j : Occupation n} (h : Shift w i j) :
    |shiftLevel i - shiftLevel j| ≤ (w:ℝ) := by
  rw [abs_le]
  constructor <;> linarith only [h.shiftLevel_le,h.symm.shiftLevel_le]

theorem uniform_powers (b : HilbertBasis (Occupation n) ℂ H.E) (w u : ℕ)
    (hc : 0 < c) (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    ∃ D : ℕ → ℝ, ∀ {T d S}, WeightRange w u G L d → WeightedOrder w c C d T →
      MatrixRealization S b T → (operatorScale S).nonnegative →
      EnergyPowers b u D (operatorScale S) := by
  let N := (2*w+1)^n
  choose R hr using fun k => totalWeightEstimate (J := (w:ℝ)) N k hc hC (Nat.cast_nonneg _)
  let M (p : ℕ) := G * (max 1 (R p))^u
  let D (p : ℕ) := max (max 1 (lowerPowerConstant N c C L (M p) p))
    (upperPowerConstant N (C*G) (1+(w:ℝ)) u p)
  refine ⟨D,?_⟩
  intro T d S hd ht hs hp
  have hl (p : ℕ) : 1 ≤ D p := (le_max_left _ _).trans (le_max_left _ _)
  have he := ht.coercive hd hc hC hL
    (hs.columns.hermitian (Recognition.realSymmetric S measurable_id))
  have hj (i j) (hij : T i j ≠ 0) := number_variation (ht.width i j hij)
  refine ⟨hp,fun p => zero_le_one.trans (hl p),fun p x y hy => ?_,fun p x y hy => ?_⟩
  · have hb (i) (hi : shiftLevel i < R p) : d i ≤ M p :=
      (hd.upper i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (shiftLevel_pos _).le (hi.le.trans (le_max_right _ _)) _) hG)
    obtain ⟨z,hz,hb'⟩ := hr p he hs hp shiftLevel_one hd.lower shiftLevel_cofinite hj hb
      p (Nat.cast_nonneg _) le_rfl x y hy
    exact ⟨z,hz,hb'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have he' (i j) : ‖T i j‖ ≤ (C*G) * shiftLevel j ^ (u:ℝ) := by
    rw [Real.rpow_natCast]
    exact (ht.polynomial hd hC hG).bound i j
  rw [Nat.cast_mul] at hy
  obtain ⟨z,hz,hb'⟩ := he.sparse.polynomial hs.columns hp shiftLevel_one (mul_nonneg hC hG)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) he' hj p x y hy
  exact ⟨z,hz,hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem lift_matrix (hcol : MatrixColumns O.raw b T)
    (hcore : IsGraphCore O.raw (Submodule.span ℂ (Set.range b) : Set H.E))
    (hpos : 0 ≤ O.bottom) :
    ∃ S, MatrixRealization S b (translateEntries T 1) ∧ (operatorScale S).nonnegative ∧
      (operatorScale S).operator = O.raw := by
  let A := addSpectrum O.dyn.energy O.bottom
  have he : A.operator = O.raw := rawSpectrum O
  have hn : A.nonnegative := by
    rw [nonnegative_iff,he]
    rintro v _ ⟨hv,rfl⟩
    exact (mul_nonneg hpos (sq_nonneg ‖v‖)).trans (O.lower ⟨v,hv⟩)
  have hS : (addSpectrum A 1).nonnegative := by
    have hl : (addSpectrum A (-(-1))).nonnegative := (subtractNonnegative A (-1)).mpr
      fun _ _ hx => (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans
        (spectrum_positive_form hn hx)
    rwa [neg_neg] at hl
  rw [← he] at hcol hcore
  have ha : (operatorScale (addSpectrum A 1)).operator = O.raw := by
    apply Recognition.graphExt
    intro v y
    rw [← he]
    have hi := addSpectrumGraph (addSpectrum A 1) (-1) v (y + (1:ℝ) • v)
    rw [neg_smul,add_neg_cancel_right] at hi
    exact hi.trans (addSpectrumGraph A 1 v y)
  refine ⟨_,MatrixRealization.ofOperatorCore hS (translateEntries_columns 1 hcol)
    (addSpectrum_core 1 hcore),?_,ha⟩
  rw [nonnegative_iff,ha,← he]
  exact (nonnegative_iff A).mp hn

end QG.Approximation
