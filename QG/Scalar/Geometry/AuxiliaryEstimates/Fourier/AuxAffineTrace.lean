import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseBudget

/-! Linear evaluation of the finite value and rate insertions. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private theorem evalMode_affineMark {ι : Type*} [Fintype ι] {s : ℕ}
    (Q t : ℝ) (x : Space3) (a : ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (hFn : ∀ i, modeSourceNorm s 1 (f i) < ∞)
    {g : ModeDensity} (hg : ∀ l, Measurable (g l)) (hGn : modeSourceNorm s 1 g < ∞) :
    evalMode Q (g + ∑ i, fun l k => (a i : ℂ) * f i l k) t x =
      evalMode Q g t x + ∑ i, (a i : ℂ) * evalMode Q (f i) t x := by
  let F (i : ι) : ModeDensity := fun l k => (a i : ℂ) * f i l k
  have hF (i : ι) (l : ℤ) : Measurable (F i l) := measurable_const.mul (hf i l)
  have hF' (i : ι) : modeSourceNorm s 1 (F i) < ∞ := by
    dsimp only [F]
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top (by simp) (hFn i)
  let A : ModeDensity := ∑ i, F i
  have hA (l : ℤ) : Measurable (A l) := by
    have he : A l = fun k => ∑ i, F i l k := by funext k; simp only [A, Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun i _ => hF i l
  have hA' : modeSourceNorm s 1 A < ∞ :=
    (modeSourceNorm_sum_le Finset.univ s le_rfl _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => hF' i)
  let u : Fin 2 → ModeDensity := ![g, A]
  have hu (j : Fin 2) (l : ℤ) : Measurable (u j l) := by
    fin_cases j
    · exact hg l
    · exact hA l
  have hu' (j : Fin 2) : modeSourceNorm s 1 (u j) < ∞ := by
    fin_cases j
    · exact hGn
    · exact hA'
  have hPlus : evalMode Q (g + A) t x = evalMode Q g t x + evalMode Q A t x := by
    simpa only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      evalMode_sum u Q t x (fun j l => (hu j l).aestronglyMeasurable) hu'
  change evalMode Q (g + A) t x = _
  rw [hPlus, show A = ∑ i, F i from rfl,
    evalMode_sum F Q t x (fun i l => (hF i l).aestronglyMeasurable) hF']
  exact congrArg (evalMode Q g t x + ·) (Finset.sum_congr rfl fun i _ => evalMode_const_mul Q t x _ _)

theorem evalMode_affineCarrierValues_add {s : ℕ} {Q : ℝ} (z : AuxiliaryModeGraph Q)
    {H : ValueIndex → ModeDensity} (i : ValueIndex) (t : ℝ) (x : Space3)
    (hH : ∀ l, Measurable (H i l)) (hHn : modeSourceNorm s 1 (H i) < ∞) :
    evalMode Q (affineCarrierValues s H z i) t x = evalMode Q (H i) t x +
      ∑ j : AuxiliarySlot, (auxiliaryValueEntry i j : ℂ) *
        evalMode Q (affineAuxJetMode s z (.inl j)) t x :=
  evalMode_affineMark Q t x (auxiliaryValueEntry i)
    (fun j => affineAuxJetMode_measurable s z (.inl j))
    (fun j => (affineAuxJetMode_norm_le s z (.inl j)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) enorm_lt_top))
    hH hHn

theorem evalMode_affineCarrierRates_add {s : ℕ} {Q : ℝ} (z : AuxiliaryModeGraph Q)
    {W : RateIndex → ModeDensity} (i : RateIndex) (t : ℝ) (x : Space3)
    (hW : ∀ l, Measurable (W i l)) (hWn : modeSourceNorm s 1 (W i) < ∞) :
    evalMode Q (affineCarrierRates s W z i) t x = evalMode Q (W i) t x +
      ∑ j : AuxiliarySlot × Axis, (auxiliaryRateEntry i j : ℂ) *
        evalMode Q (affineAuxJetMode s z (.inr j)) t x :=
  evalMode_affineMark Q t x (auxiliaryRateEntry i)
    (fun j => affineAuxJetMode_measurable s z (.inr j))
    (fun j => (affineAuxJetMode_norm_le s z (.inr j)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) enorm_lt_top))
    hW hWn

end QG.Scalar.Geometry.AuxiliaryPrice
