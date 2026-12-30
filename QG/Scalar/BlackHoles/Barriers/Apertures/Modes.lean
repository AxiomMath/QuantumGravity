import QG.ScalarModel.BlackHoles.Barriers

/-! Multiplets for the real angular basis. Component indices are zero based,
including the five odd quadrupoles. Luminosities use the full solid measure. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open scoped ENNReal

theorem valid_iff_start (s : Species) (l : ℕ) : validMode s l ↔ start s ≤ l := by
  cases s <;> simp [validMode, start]

/-- At each species, count from its first allowed degree. -/
def multiplet (s : Species) (n : ℕ) (j : Fin (2 * (n + start s) + 1)) : ModeIndex :=
  ⟨s, n + start s, j, (valid_iff_start _ _).mpr (Nat.le_add_left _ _)⟩

private theorem cast_mode {s : Species} {l k : ℕ} (h : l = k) (j : Fin (2 * l + 1))
    (hl : validMode s l) (hk : validMode s k) :
    (⟨s, k, Fin.cast (by rw [h]) j, hk⟩ : ModeIndex) = ⟨s, l, j, hl⟩ := by
  subst k
  rfl

def modeEquiv : (Σ s : Species, Σ n : ℕ, Fin (2 * (n + start s) + 1)) ≃ ModeIndex where
  toFun p := multiplet p.1 p.2.1 p.2.2
  invFun i := ⟨i.type, i.degree - start i.type, Fin.cast (by
    rw [Nat.sub_add_cancel ((valid_iff_start _ _).mp i.high)]) i.component⟩
  left_inv := by
    rintro ⟨s, n, j⟩
    simp [multiplet]
    exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv := by
    rintro ⟨s, l, j, h⟩
    have hle := (valid_iff_start _ _).mp h
    exact cast_mode (Nat.sub_add_cancel hle).symm j h _

theorem tsum_modes (f : ModeIndex → ℝ≥0∞) :
    ∑' i, f i = ∑' s : Species, ∑' n : ℕ,
      ∑ j : Fin (2 * (n + start s) + 1), f (multiplet s n j) := by
  rw [← modeEquiv.tsum_eq f, ENNReal.tsum_sigma']
  refine tsum_congr fun s => ?_
  rw [ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_fintype _

theorem tsum_multiplicities (f : Species → ℕ → ℝ≥0∞) :
    ∑' i : ModeIndex, f i.type i.degree =
      ∑' s : Species, ∑' n : ℕ, (↑(2 * (n + start s) + 1) : ℝ≥0∞) * f s (n + start s) := by
  rw [tsum_modes]
  refine tsum_congr fun s => tsum_congr fun n => ?_
  simp [multiplet, nsmul_eq_mul]

theorem tsum_species (f : Species → ℝ≥0∞) :
    ∑' s : Species, f s = f .scalar + f .odd + f .polar := by
  let e : Fin 3 ≃ Species :=
    { toFun := ![Species.scalar, Species.odd, Species.polar]
      invFun := fun s => match s with
        | .scalar => 0
        | .odd => 1
        | .polar => 2
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro s; cases s <;> rfl }
  rw [← e.tsum_eq f, tsum_fintype, Fin.sum_univ_three]
  rfl

theorem readScalar_mode (H : Harmonics) (i j : ModeIndex) :
    readScalar H i (H.atMode j) =
      if j.degree = i.degree ∧ j.component.val = i.component.val then 1 else 0 :=
  H.orthogonal j.degree i.degree j.component i.component

theorem tensor_normalization (i : ModeIndex) (hi : i.type ≠ .scalar) :
    Real.sqrt (2 / (angular i * (angular i - 2))) ^ 2 * (angular i * (angular i - 2) / 2) = 1 := by
  have hl : (2 : ℝ) ≤ i.degree := by exact_mod_cast i.high hi
  have h : 2 < angular i := by unfold angular; nlinarith
  have ha : 0 < angular i := by linarith
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  exact div_self (sub_pos.mpr h).ne'

end QG.Scalar.Barriers
