import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

/-! The change of middle profile vanishes below its active-band count threshold. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator

open private countMiddleEmbedding countMiddleOccupations
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

/-- If the occupation-`a` column is supported above its active-band count,
two profiles that agree on low local counts have the same middle creator
on low band counts. The difference also has no low-count output. -/
theorem relativeEntry_countMiddle_sub_lowBand {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) {d : ℕ} (T : Columns H (Occupation d))
    (hT : ∀ (a : Occupation d) w, ((relativeEntry_countBandNumber ann ha).spectral S).P
      (Set.Ici (Oscillator.level a : ℝ)) (T.V a w) = T.V a w)
    (cap : ℕ) (j : Fin d) {F G : ℕ → ℝ} {threshold : ℝ}
    (hFG : ∀ k : ℕ, (k : ℝ) < threshold → F k = G k) :
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Set.Iio threshold)
    let D := relativeEntry_countMiddle T cap j F - relativeEntry_countMiddle T cap j G
    D.comp Q = 0 ∧ Q.comp D = 0 := by
  intro Q D
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  have hQadj : Q.adjoint = Q := (N.symm _ measurableSet_Iio).adjoint_eq
  have hproj (a : Occupation d) (w : T.rem.E) (h : threshold ≤ Oscillator.level a) :
      Q (T.V a w) = 0 := by
    rw [← hT a w]
    change (N.P (Set.Iio threshold) * N.P (Set.Ici (Oscillator.level a : ℝ))) (T.V a w) = 0
    rw [← N.inter _ _ measurableSet_Iio measurableSet_Ici,
      Set.disjoint_iff_inter_eq_empty.mp (Set.Iio_disjoint_Ici h)]
    exact (lawZero N MeasurableSet.empty (T.V a w)).mp measure_empty
  have hright (a : Occupation d) (v : H.E) (h : threshold ≤ Oscillator.level a) :
      (countMiddleEmbedding T a).adjoint (Q v) = 0 := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right,
      ← ContinuousLinearMap.adjoint_inner_left, hQadj]
    change ⟪Q (T.V a w), v⟫_ℂ = 0
    rw [hproj a w h, inner_zero_left]
  have hleft (a : Occupation d) (v : H.E) (h : threshold ≤ Oscillator.level a) :
      Q (T.V (a + step j) ((countMiddleEmbedding T a).adjoint v)) = 0 :=
    hproj _ _ (h.trans (by rw [level_add_step]; exact_mod_cast Nat.le_succ (Oscillator.level a)))
  constructor
  · ext v
    change D (Q v) = 0
    simp only [D, relativeEntry_countMiddle, ContinuousLinearMap.comp_apply, sub_apply,
      sum_apply, smul_apply]
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hl : (Oscillator.level a : ℝ) < threshold
    · rw [hFG _ hl]
    · rw [hright a v (le_of_not_gt hl), map_zero, smul_zero, smul_zero]
  · ext v
    change Q (D v) = 0
    simp only [D, relativeEntry_countMiddle, ContinuousLinearMap.comp_apply, sub_apply,
      sum_apply, smul_apply, map_sub, map_sum, map_smul]
    rw [sub_eq_zero]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hl : (Oscillator.level a : ℝ) < threshold
    · rw [hFG _ hl]
    · rw [show Q (countMiddleEmbedding T (a + step j)
          ((countMiddleEmbedding T a).adjoint v)) = 0 from hleft a v (le_of_not_gt hl),
        smul_zero, smul_zero]

end QG.Scalar.Fields
