import QG.Scalar.Scattering.Reserves.FourReserveInternalMate
import QG.Scalar.Scattering.Reserves.FourReserveCellSplice

/-! A complex cell splice on one representative of each momentum pair has
an exact real extension by returning conjugation. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open BindingSourceBundle (InternalFibre)

private theorem internalFibreMate_negI (v : InternalFibre) :
    internalFibreMate (-Complex.I • v) = Complex.I • internalFibreMate v := by
  rw [map_smulₛₗ]
  congr 1
  exact (map_neg _ Complex.I).trans (by rw [Complex.conj_I, neg_neg])

private theorem internalFibreMate_inner (v w : InternalFibre) :
    ⟪internalFibreMate v, internalFibreMate w⟫_ℂ = conj ⟪v, w⟫_ℂ := by
  apply Complex.ext
  · rw [Complex.conj_re]
    change RCLike.re ⟪internalFibreMate v, internalFibreMate w⟫_ℂ =
      RCLike.re ⟪v, w⟫_ℂ
    rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← map_add, ← map_sub, norm_internalFibreMate, norm_internalFibreMate]
  · rw [Complex.conj_im]
    change RCLike.im ⟪internalFibreMate v, internalFibreMate w⟫_ℂ =
      -RCLike.im ⟪v, w⟫_ℂ
    rw [im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    change (‖internalFibreMate v - Complex.I • internalFibreMate w‖ *
        ‖internalFibreMate v - Complex.I • internalFibreMate w‖ -
      ‖internalFibreMate v + Complex.I • internalFibreMate w‖ *
        ‖internalFibreMate v + Complex.I • internalFibreMate w‖) / 4 =
      -((‖v - Complex.I • w‖ * ‖v - Complex.I • w‖ -
        ‖v + Complex.I • w‖ * ‖v + Complex.I • w‖) / 4)
    rw [← internalFibreMate_negI, ← map_sub, ← map_add, norm_internalFibreMate,
      norm_internalFibreMate, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring

/-- Conjugation by the returning antiunitary gives a complex-linear
operator with the exact action on reflected input. -/
def conjugateInternal (T : Op internalFibreHilbert) : Op internalFibreHilbert where
  toFun v := internalFibreMate (T (internalFibreMate v))
  map_add' _ _ := by simp only [map_add]
  map_smul' z v := by
    simp only [RingHom.id_apply, map_smulₛₗ, starRingEnd_apply, star_star]
  cont := internalFibreMate.continuous.comp (T.continuous.comp internalFibreMate.continuous)

@[simp] theorem conjugateInternal_apply (T : Op internalFibreHilbert) (v : InternalFibre) :
    conjugateInternal T v = internalFibreMate (T (internalFibreMate v)) := rfl

theorem conjugateInternal_mul (T U : Op internalFibreHilbert) :
    conjugateInternal (T * U) = conjugateInternal T * conjugateInternal U := by
  apply ContinuousLinearMap.ext
  intro v
  change internalFibreMate (T (U (internalFibreMate v))) =
    internalFibreMate (T (internalFibreMate (internalFibreMate (U (internalFibreMate v)))))
  rw [internalFibreMate_involutive (U (internalFibreMate v))]

theorem conjugateInternal_adjoint (T : Op internalFibreHilbert) :
    (conjugateInternal T).adjoint = conjugateInternal T.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [(conjugateInternal T).adjoint_inner_right]
  change ⟪internalFibreMate (T (internalFibreMate w)), v⟫_ℂ =
    ⟪w, internalFibreMate (T.adjoint (internalFibreMate v))⟫_ℂ
  calc
    _ = conj ⟪T (internalFibreMate w), internalFibreMate v⟫_ℂ := by
      rw [← internalFibreMate_inner, internalFibreMate_involutive v]
    _ = conj ⟪internalFibreMate w, T.adjoint (internalFibreMate v)⟫_ℂ := by
      rw [T.adjoint_inner_right]
    _ = _ := by rw [← internalFibreMate_inner, internalFibreMate_involutive w]

/-- Select one side of each nonzero momentum pair by its first nonzero
Cartesian coordinate. -/
def upperReturnHalf : Set Space3 :=
  {P | 0 < P 0 ∨ P 0 = 0 ∧ (0 < P 1 ∨ P 1 = 0 ∧ 0 < P 2)}

theorem measurableSet_upperReturnHalf : MeasurableSet upperReturnHalf := by
  let h (i : Fin 3) : Measurable (fun P : Space3 => P i) := (PiLp.continuous_apply 2 _ i).measurable
  exact (measurableSet_lt measurable_const (h 0)).union
    ((measurableSet_eq_fun (h 0) measurable_const).inter
      ((measurableSet_lt measurable_const (h 1)).union
        ((measurableSet_eq_fun (h 1) measurable_const).inter
          (measurableSet_lt measurable_const (h 2)))))

theorem neg_mem_upperReturnHalf {P : Space3} (hP : P ≠ 0) : -P ∈ upperReturnHalf ↔ P ∉ upperReturnHalf := by
  change (0 < -P 0 ∨ -P 0 = 0 ∧ (0 < -P 1 ∨ -P 1 = 0 ∧ 0 < -P 2)) ↔
    ¬(0 < P 0 ∨ P 0 = 0 ∧ (0 < P 1 ∨ P 1 = 0 ∧ 0 < P 2))
  have hnone (h0 : P 0 = 0) (h1 : P 1 = 0) : P 2 ≠ 0 := by
    intro h2
    apply hP
    ext i
    fin_cases i <;> assumption
  rcases lt_trichotomy (P 0) 0 with h0 | h0 | h0
  · simp [h0, h0.ne, not_lt_of_ge h0.le]
  · rcases lt_trichotomy (P 1) 0 with h1 | h1 | h1
    · simp [h0, h1, h1.ne, not_lt_of_ge h1.le]
    · simp [h0, h1, lt_iff_le_and_ne, (hnone h0 h1).symm]
    · simp [h0, h1, h1.ne', not_lt_of_ge h1.le]
  · simp [h0, h0.ne', not_lt_of_ge h0.le]

/-- Extend the chosen operator to its returning mate. At the null fibre the
definition uses the same formula, while the covariance is needed off zero. -/
def returnedCellSplice (L : Space3 → Op internalFibreHilbert) (P : Space3) : Op internalFibreHilbert :=
  if P ∈ upperReturnHalf then L P else conjugateInternal (L (-P))

theorem returnedCellSplice_mate (L : Space3 → Op internalFibreHilbert) {P : Space3}
    (hP : P ≠ 0) (v : InternalFibre) :
    returnedCellSplice L (-P) (internalFibreMate v) =
      internalFibreMate (returnedCellSplice L P v) := by
  have hn := neg_mem_upperReturnHalf hP
  by_cases h : P ∈ upperReturnHalf
  · rw [returnedCellSplice, ite_eq_right (hn.not.mpr (not_not.mpr h)),
      returnedCellSplice, ite_eq_left h, neg_neg]
    change internalFibreMate (L P (internalFibreMate (internalFibreMate v))) =
      internalFibreMate (L P v)
    rw [internalFibreMate_involutive v]
  · rw [returnedCellSplice, ite_eq_left (hn.mpr h), returnedCellSplice, ite_eq_right h]
    exact (internalFibreMate_involutive (L (-P) (internalFibreMate v))).symm

theorem measurable_returnedCellSplice [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    (L : Space3 → Op internalFibreHilbert)
    (hL : ∀ v, Measurable (fun P => L P v)) (v : InternalFibre) :
    Measurable (fun P => returnedCellSplice L P v) := by
  have hg : Measurable (fun P : Space3 => internalFibreMate (L (-P) (internalFibreMate v))) :=
    internalFibreMate.continuous.measurable.comp ((hL (internalFibreMate v)).comp measurable_neg)
  have he (P : Space3) : returnedCellSplice L P v =
      if P ∈ upperReturnHalf then L P v else internalFibreMate (L (-P) (internalFibreMate v)) := by
    by_cases h : P ∈ upperReturnHalf
    · rw [returnedCellSplice, ite_eq_left h, ite_eq_left h]
    · rw [returnedCellSplice, ite_eq_right h, ite_eq_right h]
      rfl
  simp_rw [he]
  exact Measurable.ite measurableSet_upperReturnHalf (hL v) hg

/-- The reflected choice transports both initial and final cell projections. -/
theorem returnedCellSplice_projections (L X Z : Space3 → Op internalFibreHilbert)
    (hL : ∀ P ∈ upperReturnHalf, (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P)
    (hX : ∀ P, conjugateInternal (X (-P)) = X P)
    (hZ : ∀ P, conjugateInternal (Z (-P)) = Z P)
    {P : Space3} (hP : P ≠ 0) :
    (returnedCellSplice L P).adjoint * returnedCellSplice L P = X P ∧
      returnedCellSplice L P * (returnedCellSplice L P).adjoint = Z P := by
  by_cases h : P ∈ upperReturnHalf
  · simpa only [returnedCellSplice, ite_eq_left h] using hL P h
  · obtain ⟨h₁, h₂⟩ := hL (-P) ((neg_mem_upperReturnHalf hP).mpr h)
    rw [returnedCellSplice, ite_eq_right h, conjugateInternal_adjoint, ← conjugateInternal_mul,
      ← conjugateInternal_mul, h₁, h₂, hX, hZ]
    exact ⟨rfl, rfl⟩

theorem returnedCellSplice_retained (L Q F : Space3 → Op internalFibreHilbert)
    (hL : ∀ P ∈ upperReturnHalf, L P * Q P = F P)
    (hQ : ∀ P, conjugateInternal (Q (-P)) = Q P)
    (hF : ∀ P, conjugateInternal (F (-P)) = F P)
    {P : Space3} (hP : P ≠ 0) :
    returnedCellSplice L P * Q P = F P := by
  by_cases h : P ∈ upperReturnHalf
  · rw [returnedCellSplice, ite_eq_left h, hL P h]
  · rw [returnedCellSplice, ite_eq_right h, ← hQ P, ← conjugateInternal_mul,
      hL (-P) ((neg_mem_upperReturnHalf hP).mpr h), hF]

end QG.Scalar.Scattering
