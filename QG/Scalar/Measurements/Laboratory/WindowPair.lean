import QG.Scalar.Measurements.Laboratory.ElementaryCut

/-! A disjoint or enclosing spectral cutoff for a paired laboratory window. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Set

set_option autoImplicit false

/-- Below the window, neither the source nor the involuted source can fire. -/
theorem window_pair_zero {H : Hilbert} (S : Spectrum H) (P : Op H) (U : Unitary H H)
    (hP : IsSelfAdjoint P) (hU : ∀ v, U (U v) = v) {l h : ℝ}
    (hw : ∀ v, S.P (Icc l h) (P v) = P v ∧ S.P (Icc l h) (U (P v)) = U (P v))
    {t : ℝ} (ht : t < l) {v : H.E} (hv : S.P (Iic t) v = v) :
    P v = 0 ∧ P (U v) = 0 := by
  have hDisjoint : Icc l h ∩ Iic t = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ha => (not_le_of_gt ht) (ha.1.1.trans ha.2)
  have hCut := DFunLike.congr_fun (S.inter (Icc l h) (Iic t)
    measurableSet_Icc measurableSet_Iic).symm v
  rw [mul_apply_eq_comp, hv, hDisjoint] at hCut
  have hZero : S.P (Icc l h) v = 0 :=
    hCut.trans ((Recognition.lawZero S MeasurableSet.empty v).mp measure_empty)
  have hOrth (w : H.E) (hw' : S.P (Icc l h) w = w) : ⟪w, v⟫_ℂ = 0 := by
    calc
      _ = ⟪S.P (Icc l h) w, v⟫_ℂ := by rw [hw']
      _ = ⟪w, S.P (Icc l h) v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (S.symm _ measurableSet_Icc).adjoint_eq]
      _ = 0 := by rw [hZero, inner_zero_right]
  constructor
  · apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hP.adjoint_eq]
    exact hOrth (P u) (hw u).1
  · apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hP.adjoint_eq]
    calc
      _ = ⟪U (P u), U (U v)⟫_ℂ := (U.inner_map_map (P u) (U v)).symm
      _ = 0 := by
        rw [hU v]
        exact hOrth (U (P u)) (hw u).2

/-- At or above the upper endpoint, the enclosing cutoff fixes both columns. -/
theorem window_pair_le {H : Hilbert} (S : Spectrum H) (P : Op H) (U : Unitary H H)
    {l h : ℝ}
    (hw : ∀ v, S.P (Icc l h) (P v) = P v ∧ S.P (Icc l h) (U (P v)) = U (P v))
    {t : ℝ} (ht : h ≤ t) (v : H.E) :
    S.P (Iic t) (P v) = P v ∧ S.P (Iic t) (U (P v)) = U (P v) := by
  have hInter : Iic t ∩ Icc l h = Icc l h :=
    inter_eq_right.mpr fun _ hx => hx.2.trans ht
  have hFix (w : H.E) (hw' : S.P (Icc l h) w = w) : S.P (Iic t) w = w := by
    have hCut := DFunLike.congr_fun (S.inter (Iic t) (Icc l h)
      measurableSet_Iic measurableSet_Icc).symm w
    rwa [mul_apply_eq_comp, hInter, hw'] at hCut
  exact ⟨hFix (P v) (hw v).1, hFix (U (P v)) (hw v).2⟩

end QG.Scalar.Measurements.Laboratory
