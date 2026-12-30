import QG.Spectral.Continuous

/-! A uniform norm estimate on disjoint spectral pieces. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

/-- If the image of each piece stays in that piece, summing the pieces
preserves the uniform norm constant. -/
theorem broad_spectral_parts {H : Hilbert} (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (R : Op H) (v : H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hPiece : ∀ j, let w := E.P (J j) v; E.P (J j) (R w) = R w ∧ ‖R w‖ ≤ ε * ‖w‖)
    (hOff : R (E.P (⋃ j, J j)ᶜ v) = 0) : ‖R v‖ ≤ ε * ‖v‖ := by
  let D := ⋃ j, J j
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  have hDecomp : E.P D v + E.P Dᶜ v = v := by
    have h : ind D + ind Dᶜ = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e ∈ D <;> simp [ind, he]
    rw [← boundedInd E hD, ← boundedInd E hD.compl,
      ← boundedAdd _ (indBB hD) (indBB hD.compl), h, boundedOne]
  have hTotal := congrArg R hDecomp
  rw [map_add, hOff, add_zero] at hTotal
  have hSum : HasSum (fun j => R (E.P (J j) v)) (R v) :=
    hTotal ▸ (E.add J hJ hDisjoint v).mapL R
  have hOn : E.P D (R v) = R v := by
    refine ((hSum.mapL (E.P D)).congr_fun fun j => ?_).unique hSum
    calc
      R (E.P (J j) v) = E.P (J j) (R (E.P (J j) v)) := (hPiece j).1.symm
      _ = (E.P D * E.P (J j)) (R (E.P (J j) v)) := by
        rw [← E.inter _ _ hD (hJ j), inter_eq_right.mpr (subset_iUnion J j)]
      _ = E.P D (R (E.P (J j) v)) := congrArg (E.P D) (hPiece j).1
  have hRead (i : ℕ) : E.P (J i) (R v) = R (E.P (J i) v) := by
    refine (hSum.mapL (E.P (J i))).unique ((hasSum_ite_eq i _).congr_fun fun j => ?_)
    change E.P (J i) (R (E.P (J j) v)) = if j = i then R (E.P (J i) v) else 0
    by_cases hji : j = i
    · subst j
      simpa only [ite_true] using (hPiece i).1
    · rw [ite_eq_right hji, ← (hPiece j).1]
      change (E.P (J i) * E.P (J j)) (R (E.P (J j) v)) = 0
      rw [← E.inter _ _ (hJ i) (hJ j), disjoint_iff_inter_eq_empty.mp (hDisjoint (Ne.symm hji))]
      exact (lawZero E MeasurableSet.empty _).mp measure_empty
  have hMass (u : H.E) (A : Set ℝ) (hA : MeasurableSet A) :
      E.law u A = ENNReal.ofReal (‖E.P A u‖^2) := by
    let := E.finite u
    rw [← E.mass u A hA, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  calc
    ENNReal.ofReal (‖R v‖^2) = E.law (R v) D := by rw [hMass _ D hD, hOn]
    _ = ∑' j, E.law (R v) (J j) := measure_iUnion hDisjoint hJ
    _ ≤ ∑' j, ENNReal.ofReal (ε^2) * E.law v (J j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [hMass (R v) _ (hJ j), hRead, hMass v _ (hJ j), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPiece j).2 2)
    _ = ENNReal.ofReal (ε^2) * E.law v D := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hDisjoint hJ]
    _ ≤ ENNReal.ofReal (ε^2) * E.law v univ := mul_le_mul_of_nonneg_left (measure_mono (subset_univ D)) zero_le
    _ = ENNReal.ofReal ((ε*‖v‖)^2) := by
      rw [hMass v univ MeasurableSet.univ, E.unit, one_apply_eq_self, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

end QG.Scalar.Dynamics.Radiation
